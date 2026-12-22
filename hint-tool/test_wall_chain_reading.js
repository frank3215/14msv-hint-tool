'use strict';
const assert = require('node:assert/strict'), vm = require('node:vm'), fs = require('node:fs'), path = require('node:path');
const P = require('./prover'), Core = require('./proof_core');
const pagesJs = fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8');
const seven = ['....4..2','...FFFF.','..k.d...','...a....','....b.F.','.....b..','.....a11','1....10?'];
const clues7 = [[18,112],[20,14],[27,11],[36,12],[45,12],[53,11],[61,1]];
const samples = [
  [seven,clues7,10,0], [seven,clues7,19,1],
  [['.....','a..F.','...F3','b...b','F.a.F'],[[5,11],[15,12],[19,12],[22,11]],17,0],
  [['.101FF','.???gF','.b?FFa','..Fbb?','.Fcj3F','..FaFF'],[[1,1],[13,12],[26,13]],18,0,14],
];
const ring = (n,id) => [[-1,-1],[-1,0],[-1,1],[0,1],[1,1],[1,0],[1,-1],[0,-1]].map(([dr,dc]) => {
  const r=Math.floor(id/n)+dr, c=id%n+dc; return r>=0 && c>=0 && r<n && c<n ? r*n+c : -1;
});
function inspectPages(q) {
  assert.ok(P.verifyProof(JSON.parse(JSON.stringify(q))).ok);
  const worker = { HintProver:{ renderProofHtml:P.renderProofHtml, proveHint:() => ({ok:true,proof:q,alternatives:[]}) } };
  vm.runInNewContext(pagesJs,worker);
  const {methods} = JSON.parse(worker.makeSidebarProof(JSON.stringify({cell:q.target.cell})));
  const pages = methods[0].pages.slice(0,-1), ops = q.root.steps[0].rule.ops;
  assert.equal(pages.length,ops.length);
  return pages.map(({figure,text},i) => {
    const cells=figure.cells, body=text.map(t => t.text).join(''), byBadge=new Map();
    for (const [c,tile] of cells.entries()) if (tile.badge) {
      assert(!byBadge.has(tile.badge)); byBadge.set(tile.badge,c);
    }
    byBadge.set('绿框',q.target.cell);
    const id = s => { const k=byBadge.get(s.replace('旗','')); assert.notEqual(k,undefined,s); return k; };
    const label = c => c===q.target.cell ? '绿框' : (assert(cells[c].badge),cells[c].badge);
    assert(cells[q.target.cell].marks.includes('target'));
    assert.deepEqual(cells.flatMap((t,c) => t.marks.includes('new') ? [c] : []), i===ops.length-1 ? [q.target.cell] : []);
    for (const match of body.matchAll(/[A-Z]\d*/g)) id(match[0]);
    for (const match of body.matchAll(/旗([A-Z]\d*)/g)) assert.equal(q.rows.join('')[id(match[1])],'F');
    let rr;
    for (const line of body.split('\n')) {
      const badge=line.match(/^线索([①-⑳])/);
      if (badge) {
        const clue=cells.findIndex(t => t.clue===badge[1]); assert(ops[i].clues.includes(clue)); rr=ring(q.N,clue);
      }
      for (const [arc] of line.matchAll(/(?:旗?(?:[A-Z]\d*|绿框)–)+(?:旗?(?:[A-Z]\d*|绿框))/g)) {
        const sites=arc.split('–').map(id), start=rr.indexOf(sites[0]);
        assert(start>=0 && [-1,1].some(d => sites.every((c,j) => c===rr[(start+d*j+8)&7])),arc);
      }
    }
    assert.doesNotMatch(body,/种放法|种排法|结合结论|合用这两个限制/);
    return { body, expect(s) { const text=s.replace(/\{(\d+)\}/g,(_,c) => label(Number(c)));
      assert.ok(body.includes(text),text+'\n'+body); } };
  });
}
// Reorient the same, independently verified certificate; re-sort interfaces
// and permute the excluded mask along with its cells.
function transform(q, flip) {
  q=structuredClone(q); const n=q.N;
  const map=c => flip ? n*Math.floor(c/n)+n-1-c%n : n*(c%n)+n-1-Math.floor(c/n);
  const board=[]; [...q.rows.join('')].forEach((ch,c) => { board[map(c)]=ch; });
  q.rows=board.join('').match(new RegExp('.{'+n+'}','g')); q.facts=[...Core.parseRows(n,q.rows,true)];
  q.clues.forEach(e => { e.cell=map(e.cell); }); q.target.cell=map(q.target.cell);
  const step=q.root.steps[0]; step.conclusions.forEach(a => { a.cell=map(a.cell); });
  for (const op of step.rule.ops) {
    op.clues=op.clues.map(map);
    const f=op.fact, cs=f.cells.map(map); f.cells=cs.slice().sort((a,b) => a-b);
    if (f.kind==='exclude') f.mask=cs.reduce((m,c,i) => m|(((f.mask>>i)&1)<<f.cells.indexOf(c)),0);
  }
  return q;
}
for (const [rows,clues,cell,value,total] of samples) {
  const evidence=clues.map(([cell,value]) => ({kind:'clue',cell,value}));
  if (total) evidence.push({kind:'total',value:total});
  const result=P.proveHint({N:rows.length,rows,wall:true,evidence,target:{cell,value}},{alternatives:true});
  assert.ok(result.ok,result.error);
  // Exercise the relay presentation even when a short case proof is preferred.
  const relay=[result,...result.alternatives].find(m=>m.proof.root.steps[0]?.rule?.type==='wall-chain');
  assert.ok(relay); const q=relay.proof, cards=inspectPages(q);
  assert.deepEqual(P.proofComplexity(q),{steps:rows===seven ? 4 : 2,branches:0});
  if (rows===seven) {
    cards[0].expect('未定邻格只剩{52}、{60}，合计 1 雷');
    cards[1].expect('{37}–旗{38}–{46}就会连成 3 雷');
    cards[1].expect('3−1=2 雷，组外只有{44}');
    cards[1].expect('{44}有雷 → {46}为空；{44}有雷 → {52}为空');
    cards[1].expect('当{44}有雷时，{37}有雷');
    const late=cell===10 ? cards[3] : cards[2];
    late.expect('5 格弧；4 颗雷分成 3 段，段间至少留 2 空，至少需 6 格');
    cards[3].expect('旗{11}–旗{12}–旗{13} 已经连成 3 雷，不能作单雷');
    if (cell===10) {
      cards[2].expect('{26}+{28}+{35} ≤ 2 ≤ {29}+{37}+{44}+{28}+{35}');
      cards[2].expect('{26} ≤ {29}+{37}+{44}'); cards[2].expect('{37}、{44}同值，两格合计只能是 0 或 2');
      cards[2].expect('{28}+{35} 至多 2−2=0');cards[2].expect('少的一颗必须由{19}补上');
      assert.doesNotMatch(cards[2].body,/结论已经成立|设.{1,6}有雷。若/);
      cards[3].expect('若{29}有雷，再向{21}延就会连成 5 雷');
      const ops=q.root.steps[0].rule.ops, last=ops[2], prev=last.from.map(j => ops[j].fact);
      const premises=Core.WallChain.reasons(q,q.facts,last,prev).flat().concat(prev);
      const cells=[...new Set(premises.flatMap(f => f.cells))], bad=[];
      for (let m=0; m<2**cells.length; m++) {
        const bits=f => f.cells.map(c => (m>>cells.indexOf(c))&1);
        const holds=f => { const bs=bits(f), n=bs.reduce((a,b) => a+b,0);
          return f.kind==='count' ? n>=f.lo && n<=f.hi : f.kind==='same' ? bs[0]===bs[1] :
            bs.reduce((v,b,i) => v|(b<<i),0)!==f.mask; };
        if (!holds(last.fact)) bad.push(premises.map(holds));
      }
      assert.equal(premises.length,5);
      assert(!bad.some(row => row.every(Boolean)));
      for (let j=0;j<5;j++) assert(bad.some(row => row.every((ok,k) => ok || j===k)));
    } else {
      cards[3].expect('长段必须向{21}延，紧接它的{29}必空；剩下的单雷只能在{28}');
      cards[3].expect('{28}–{29}–{37} 和 {44}–{43}–{35}');
      cards[3].expect('必经过{44}、{35}中的至少一格');
      cards[3].expect('{44}有雷 → {37}有雷 → {28}为空 → 绿框有雷');
    }
  } else if (cell===17) {
    cards[0].expect('{16}–{21}–旗{20}会连成 3 雷'); cards[0].expect('上下界都是 1');
    cards[0].expect('2 − 1 = 1'); cards[1].expect('2 − 1 − 1 = 0');
  } else {
    cards[0].expect('剩余 4 格（{12}、绿框、{24}、{30}）');
    cards[1].expect('绿框–{19}–旗{20}会三连'); cards[1].expect('旗{20}另一侧(3,3)已空，已占了唯一的单雷段');
    cards[1].expect('另一侧的{12}必有雷'); cards[1].expect('上限只有一颗，放不下');
  }
  for (const flip of [true,false]) {
    const mirrored=inspectPages(transform(q,flip));
    assert.match(mirrored.map(c => c.body).join('\n'),cell===10 ? /只能是 0 或 2/ : cell===19 ? /每弧各占一段/ :
      cell===17 ? /会连成 3 雷/ : /已占了唯一的单雷段/);
  }
}
console.log('PASS: 四个真实目标的十二张接力卡、同值代入的五个必要前提、几何路径、图中字母和对称重放');
