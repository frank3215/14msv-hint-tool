'use strict';
const assert=require('node:assert/strict'), fs=require('node:fs'), path=require('node:path'), vm=require('node:vm');
const P=require('./prover'), Core=require('./proof_core'), Cert=require('./proof_certificate'), Rules=require('./proof_rules');
const clue=(cell,value)=>({kind:'clue',cell,value}), fixtures=[];
const bind=(q,steps)=>({...q,mode:'direct',root:{direct:true,steps}});
const bridge=fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8');
const body=p=>p.text.map(t=>t.text).join('');
const sites=(p,tag)=>p.figure.cells.flatMap((c,i)=>c.marks.includes(tag)?[i]:[]);
const textInFigure=(p,prefix)=>p.figure.cells.filter(c=>c.text.startsWith(prefix)).map(c=>c.text);
function audit(q,start,branches,stAfter,logicalSteps,label) {
  assert(P.verifyProof(JSON.parse(JSON.stringify(q))).ok);
  const {steps}=P.proofComplexity(q);assert.equal(P.proofComplexity(q).branches,branches);
  assert.equal(Cert.nodeComplexity({...q,adj:Core.buildAdj(q.N)},Int8Array.from(q.facts),q.root).steps,logicalSteps);
  const box={HintProver:{renderProofHtml:P.renderProofHtml,proveHint:()=>({ok:true,method:label,proof:q,alternatives:[]})}};
  vm.runInNewContext(bridge,box);
  const pages=JSON.parse(box.makeSidebarProof(JSON.stringify({cell:q.target.cell}))).methods[0].pages;
  fixtures.push({q,pages,label});
  assert.equal(pages.length,steps+1);assert.equal(pages.at(-1).title,'结论');
  const html=P.renderProofHtml(q).replace(/<details class="wr-details">[\s\S]*?<\/details>/g,'');
  assert.equal((html.match(/class="pstep-fig"/g)||[]).length,steps+1); // includes initial board
  const section=pages.slice(start-1,start+branches+1);
  assert.equal(section.length,branches+2);
  assert.equal(new Set(section.map(p=>JSON.stringify(p.figure))).size,branches+2);
  const debug=P.renderProofText(q);
  for(let j=0;j<=branches;j++) {
    const p=section[j];assert(p.title.startsWith('第 '+(start+j)+' 步 · '));assert(debug.includes('第 '+(start+j)+' 步 · '));
    assert.deepEqual(sites(p,'new'),[]);
    for(const [c,t] of p.figure.cells.entries()) if(q.facts[c]===-1) assert(!['雷','空'].includes(t.text));
  }
  const end=start+branches+1,merge=section.at(-1);
  assert(body(merge).startsWith('结论 '+end+'：'));assert(debug.includes(end+'. 结论 '+end+'：'));
  assert.deepEqual(sites(merge,'new'),stAfter);
  return {section,pages,debug};
}
const splitInput={N:8,rows:['........','3...3.FF','....3.42','....3.?0','......?1','......F2','.....4F?','........'],
  evidence:[clue(12,3),clue(28,3),{kind:'conn'}],target:{cell:19,value:0}};
const split=P.proveHint(splitInput).proof;
const a=audit(split,1,2,[19],1,'path-split');
const splitRule=split.root.steps[0].rule;
a.section.slice(1,-1).forEach((p,i)=>{
  assert.deepEqual(sites(p,'use'),[splitRule.clues[i].cell]);
  assert.deepEqual(sites(p,'pbound'),splitRule.clues[i].outside.slice().sort((a,b)=>a-b));
});
const quotaInput={N:8,rows:['.F33FF?0','.F..F6?1','..4.FFF?','13F.5...','03F.....','13FFF...','?F?6F...','..F?F...'],
  evidence:[clue(2,3),clue(18,4),{kind:'conn'}],target:{cell:27,value:0}};
const base=P.proveHint(quotaInput).proof, st=Int8Array.from(base.facts), ctx={...base,n:64,adj:Core.buildAdj(8),facts:st};
const quota=Rules.createLocalRules(ctx).findPathQuota(st,27,Core.knownMinesArr(st),{left:Core.PATH_SPLIT_BUDGET});
const b=audit(bind(base,[{kind:'derive',rule:quota,conclusions:[{cell:27,val:0}]}]),1,2,[27],1,'path-quota');
assert.deepEqual(textInFigure(b.section[1],'路'),['路<1']);assert.deepEqual(textInFigure(b.section[2],'路'),['路≥1']);

const liarInput={N:8,liar:true,rows:['....3F1?','4...34F1','...3..F4','...5.FF?','...45F30','.....F4?','...643?F','0.2...?.'],
  evidence:[clue(51,6),clue(52,4),clue(53,3)],target:{cell:42,value:1}};
const choices=P.proveHint(liarInput,{alternatives:true});assert.equal(choices.method,'计数作差');
const liarPair=choices.alternatives.find(m=>m.method==='分类讨论').proof;
const c=audit(liarPair,1,2,[42,50],4,'liar-pair-quota');
assert.deepEqual(textInFigure(c.section[1],'Σ'),['Σ=1']);assert.deepEqual(textInFigure(c.section[2],'Σ'),['Σ=3']);
assert.equal(sites(c.section[1],'pbound').length,3);
const regional=P.proveHint({N:5,liar:true,rows:['1?1..','.13.2','...0.','...2.','..?F.'],
  evidence:[clue(2,1),clue(7,3),clue(9,2),clue(13,0)],target:{cell:4,value:1}}).proof;
const ops=[{kind:'project-count',from:[{clue:2},{clue:9}],cells:[4,14]},
  {kind:'project-count',from:[{clue:7},{clue:2}],cells:[8,12]},
  {kind:'project-count',from:[{step:2},{clue:13}],cells:[14,17,19]},
  {kind:'combine-bounds',from:[{step:1,sign:1},{step:3,sign:-1}],keep:[4]}];
const d=audit(bind(regional,[{kind:'derive',rule:{type:'liar-count-chain',cell:4,ops},conclusions:[{cell:4,val:1}]}]),2,2,[],4,'project-count');
assert.deepEqual(textInFigure(d.section[1],'Σ'),['Σ=0']);assert.deepEqual(textInFigure(d.section[2],'Σ'),['Σ=2']);
assert.deepEqual(sites(d.section[1],'pbound'),[3,8]);assert.match(body(d.pages[5]),/结论 5/);
assert.match(body(d.pages[6]),/结论 1 为 1，结论 6 为 0/);assert.deepEqual(sites(d.pages[6],'new'),[4]);

// Three adjacent columns have windows (6,7,8) and (7,8,9), each needing
// one mine: 6 implies 9; 7 and 8 are direct hits. A subsequent fact reads
// this resolve's group, so it must cite the merge (7), not the setup (3).
const rows=['?1111?','......','??????','??????','?????0','????.?'];
const mine=P.proveHint({N:6,rows,evidence:[clue(1,1),clue(2,1),clue(29,0)],target:{cell:34,value:0}}).proof;
const fact=(id,fact,rule)=>({kind:'mine-fact',id,fact,rule});
const mf=[fact(1,{type:'implication',cells:[6],target:9},{type:'clue-comparison',small:clue(1,1),large:clue(2,1)}),
  fact(2,{type:'group',cells:[6,7,8]},{type:'group-source',from:clue(1,1)}),
  fact(3,{type:'group',cells:[7,8,9]},{type:'resolve',group:2,via:[1]}),
  fact(4,{type:'group',cells:[7,8,9]},{type:'group-source',from:{kind:'fact',id:3}}),
  {kind:'derive',rule:{type:'clue-unit',clue:{cell:29,value:0},mode:'all-safe',m:0,u:1},conclusions:[{cell:34,val:0}]}];
const e=audit(bind(mine,mf),3,3,[],5,'mine-resolve');
e.section.slice(1,-1).forEach((p,i)=>{
  assert.deepEqual(textInFigure(p,'假'),['假雷']);assert.equal(p.figure.cells[6+i].text,'假雷');
  assert.deepEqual(p.figure.cells.flatMap((c,k)=>c.routes.length?[k]:[]),i===0?[6,9]:[6+i]);
});
assert.match(body(e.pages[7]),/结论 8：[\s\S]*结论 7/);assert.match(e.debug,/8\. 结论 8：[\s\S]*由结论 7/);
assert.deepEqual(sites(e.pages[8],'new'),[34]);

// With a different main goal, the same one-edge/direct-hit resolve is
// noncompact. It now publishes a singleton; don't paint it on either branch.
const cov=P.proveHint({N:8,rows:['....2...','..34....','...F....',...Array(5).fill('........')],
  evidence:[clue(10,3),clue(11,4),{kind:'quad'}],target:{cell:12,value:1}}).proof;
const later={...cov,rows:[...cov.rows.slice(0,-1),'......0.'],clues:[...cov.clues,{cell:62,value:0}],target:{cell:63,value:0}};
later.facts=[...Core.parseRows(8,later.rows)];
const clear=Core.buildAdj(8)[62].filter(k=>later.facts[k]===-1).map(cell=>({cell,val:0}));
const f=audit(bind(later,[...cov.root.steps,{kind:'derive',rule:{type:'clue-unit',clue:{cell:62,value:0},
  m:0,u:clear.length,mode:'all-safe'},conclusions:clear}]),3,2,[12],4,'mine-resolve-singleton');
assert.equal(f.section.at(-1).figure.cells[12].text,'雷');

// Optional real JavaScriptCore worker; use the official bundle for normal
// search and a separate temporary copy with verified certificate injection
// to exercise non-default/constructed proofs through the same page bridge.
if(process.argv[2]){
  const exec=require('node:child_process').execFileSync, worker=path.resolve(process.argv[2]);
  const read=(bin,x)=>JSON.parse(exec(bin,[],{input:JSON.stringify(x),encoding:'utf8',maxBuffer:4*1024*1024}));
  for(const [input,sample,method] of [[splitInput,fixtures[0],'分类讨论'],[liarInput,fixtures[2],'分类讨论']]){
    const result=read(worker,{...input,cell:input.target.cell});
    assert.deepEqual(result.methods.find(m=>m.name===method).pages,sample.pages);
  }
  const dir=fs.mkdtempSync('/tmp/14msv-case-replay.'), dst=path.join(dir,'ProofWorker');
  try {
    fs.copyFileSync(worker,dst); fs.copyFileSync(path.join(path.dirname(worker),'proof.js'),path.join(dir,'proof.js'));
    fs.appendFileSync(path.join(dir,'proof.js'),`\nHintProver.proveHint=(x)=>HintProver.verifyProof(x.cert).ok
      ? {ok:true,method:'replay',proof:x.cert,alternatives:[]} : {error:'证书无效'};`);
    for(const {q,pages} of fixtures)assert.deepEqual(read(dst,{cert:q,cell:q.target.cell}).methods[0].pages,pages);
  } finally {fs.rmSync(dir,{recursive:true});}
  console.log('PASS: 实际 Swift worker 双入口；六份已验签证书的页序、正文和逐格图与网页输出相同');
}
// Optional DOM check with the production stylesheet and the same bundled JS.
async function browserCheck(worker) {
  const {chromium}=require('playwright'), browser=await chromium.launch({
    executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',headless:true});
  try {
    const page=await browser.newPage();
    const css=fs.readFileSync(path.join(__dirname,'index.html'),'utf8').match(/<style>[\s\S]*?<\/style>/)[0];
    await page.setContent(css+'<main id="sample"></main>');
    await page.addScriptTag({path:path.join(path.dirname(worker),'proof.js')});
    for(const {q,pages} of fixtures) {
      const grids=await page.evaluate(q=>{
        document.getElementById('sample').innerHTML=HintProver.renderProofHtml(q);
        return Array.from(document.querySelectorAll('.pstep:not(.poverview) > .pstep-fig > .pfig'),g=>{
          if(!g.getBoundingClientRect().width)throw Error('空白配图');
          return Array.from(g.querySelectorAll(':scope > .pc'),c=>Array.from(c.childNodes)
            .filter(n=>n.nodeType===Node.TEXT_NODE).map(n=>n.textContent).join(''));
        });
      },q);
      assert.deepEqual(grids,pages.slice(0,-1).map(p=>p.figure.cells.map(c=>c.text)));
    }
    console.log('PASS: Chrome 逐卡 DOM 及每格可见文字与六份侧栏页一致');
  } finally {await browser.close();}
}
if(process.argv[3]==='--browser')browserCheck(path.resolve(process.argv[2])).catch(e=>{console.error(e);process.exitCode=1;});
console.log('PASS: 两种连通路径、公共区配额、分区投影、多路线雷组；仅合并发布、真实卡数与后续引用');
