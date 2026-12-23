'use strict';
// node test_wall_general_transfer.js [--baseline /path/to/prover.js] [--report /path/to/results.json]
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),vm=require('node:vm');
const C=require('./proof_core'),P=require('./prover'),oldFixtures=require('./test_wall_run_transfer');
// Independent physical ring: east first, anticlockwise; domains read cyclic
// binary words, not engine masks or certificate witnesses.
const {ring,domain,codes,values}=require('./test_wall_flag_case_generality');
const type='wall-run-transfer',method='雷段定位',sorted=cs=>[...cs].sort((a,b)=>a-b);
const spanKeys=ws=>ws.map(a=>sorted(a).join(',')).sort();
const examples=[
  ['四格交接留端空',['.....','.....','..mc.','.....','.....'],12,13,14,0,'四格至少三雷，单雷至多承担一格，长三段必须占至少两格。上下两窗的共同端外是 14。'],
  ['四格上界取窗芯',['.....','.....','..13.','.....','.....'],12,13,14,1,'四格至多一雷；去掉占两格的上、下窗口，剩下三个长三窗都经过 14。'],
  ['两个未完段分摊',['.....','.....','...l.','..d..','...?.'],13,17,22,0,'空格 17 两边的 12、18 均为雷。单雷至多承担一格，长四段必须接另一格；22 紧邻保留窗的端点。'],
  ['上界不等于下界',['.....','.....','....?','?j.3.','.....'],16,18,23,1,'单雷不能相邻，12、17 至多一雷；三个保留窗都经过 23。'],
  ['下界推出端外空',['.....','.22?.','.?...','.....','.....'],7,6,0,0,'2、12 至少一雷；长二窗只能占 1、2，0 紧邻段端，而非随意取窗外格。'],
  ['两界分别不可少',['.....','.....','.....','...?.','.2.a.'],23,21,16,1,'17、22 恰一雷；单用下界有两雷反例，单用上界有零雷反例。保留下来的长二窗经过 16。'],
  ['边界两侧筛端点',['.....','....2','....a','.....','.....'],14,9,4,0,'8、13 恰一雷；排除占零格和两格的窗，4 是中间窗的端外。'],
  ['双界与另一未完段',['.....','..c?.','.....','. ?kF.'.replace(' ',''),'.?.?.'],17,7,6,1,'三格恰两雷；长一段可分担至多一雷，长三段须占一至两格，不能全避开或吞下三格。'],
].map(([name,rows,source,receiver,cell,value,note])=>({name,note,input:{N:rows.length,rows,wall:true,target:{cell,value},
  evidence:[source,receiver].map(c=>({kind:'clue',cell:c,value:values[codes.indexOf(rows.join('')[c])] }))}}));

function setup(input){
  const {N,rows,target,evidence:clues}=input,board=rows.join('');
  const facts=[...board].map(c=>c==='.'?-1:c==='F'?1:0);
  return {N,rows,target,clues,facts,wall:true};
}
function truth(q,s,r){
  const local=id=>domain(q.rows,id).filter(w=>w.value===q.clues.find(c=>c.cell===id).value);
  const left=local(s),right=local(r),rs=ring(q.N,s),rd=ring(q.N,r);
  const shared=rs.filter(c=>c>=0&&rd.includes(c)),project=m=>shared.map(c=>+m.mines.has(c)).join('');
  const lk=new Set(left.map(project)),joint=right.filter(m=>lk.has(project(m)));
  const count=(m,cs)=>cs.filter(c=>m.mines.has(c)).length;
  return {left,right,joint,rd,shared,count};
}
const cert=(q,step)=>({...q,version:1,mode:'direct',root:{direct:true,steps:[step]}});
const ways=(layouts,c)=>sorted(new Set(layouts.map(w=>+w.mines.has(c))));
const covers=(o,cs,lo,hi)=>o.right.filter(m=>o.count(m,cs)>=lo&&o.count(m,cs)<=hi);

// Independent relaxation: build single-run words on a blank receiver ring.
// Restore the physical barriers, but do NOT use the other clue, its exact
// shared shapes, or joint models to decide any candidate's position.
function readWindows(q,o,rule){
  const {rd}=o,at=c=>c<0?0:q.facts[c],digits=[...String(q.clues.find(c=>c.cell===rule.receiver).value)].map(Number);
  const ends=a=>{if(a.length===8)return [];const i=rd.indexOf(a[0]);return [rd[(i+7)%8],rd[(i+a.length)%8]];};
  const sealed=digits.length<2?[]:o.right[0].segments.filter(a=>a.every(c=>at(c)===1)&&ends(a).every(c=>at(c)===0));
  for(const a of sealed)digits.splice(digits.indexOf(a.length),1);
  const open=c=>at(c)!==0&&!sealed.some(a=>a.includes(c)), flags=rd.filter(c=>open(c)&&at(c)===1);
  const blank=Array(q.N).fill('.'.repeat(q.N));
  const byLength=Map.groupBy(domain(blank,rule.receiver).filter(w=>w.segments.length===1),w=>w.value);
  const candidates=k=>(byLength.get(k)||[]).map(w=>w.segments[0]).filter(a=>a.every(open)&&
    ends(a).every(c=>at(c)!==1)&&(digits.length!==1||flags.every(c=>a.includes(c))));
  assert.equal(digits.filter(k=>k===rule.length).length,1);
  const others=digits.filter(k=>k!==rule.length),hits=a=>rule.cells.filter(c=>a.includes(c)).length;
  const extrema=others.map(k=>candidates(k).map(hits)),lo=rule.lo-extrema.reduce((s,x)=>s+Math.max(...x),0),
    hi=rule.hi-extrema.reduce((s,x)=>s+Math.min(...x),0);
  const all=candidates(rule.length),kept=all.filter(a=>hits(a)>=lo&&hits(a)<=hi);
  return {sealed,all,kept,ends};
}
function check(q,step,o=truth(q,step.rule.source,step.rule.receiver)){
  const {rule:r}=step,w=C.inspectWallRunTransfer(q,q.facts,r);
  assert(w);assert(o.left.length&&o.joint.length);
  assert.deepEqual(r.cells,sorted(new Set(r.cells)));assert(r.cells.every(c=>q.facts[c]===-1&&o.shared.includes(c)));
  if(!('bound' in r)){
    assert.deepEqual(r.goal,q.target);assert.deepEqual(step.conclusions,[{cell:r.goal.cell,val:r.goal.value}]);
    assert(o.left.every(m=>r.lo<=o.count(m,r.cells)&&o.count(m,r.cells)<=r.hi));
    const {all,kept,ends,sealed}=readWindows(q,o,r);
    assert(kept.length&&kept.length<all.length);
    assert.deepEqual(spanKeys(w.completed),spanKeys(sealed));
    assert.deepEqual(spanKeys(w.windows),spanKeys(all));assert.deepEqual(spanKeys(w.eligible),spanKeys(kept));
    assert(kept.every(a=>(r.goal.value?a:ends(a)).includes(r.goal.cell)));
    const cond=covers(o,r.cells,r.lo,r.hi);assert(cond.length);
    for(const m of cond){
      assert.equal(+m.mines.has(r.goal.cell),r.goal.value);
      const live=m.segments.filter(a=>a.length===r.length&&!spanKeys(sealed).includes(sorted(a).join(',')));
      assert.equal(live.length,1);assert(spanKeys(kept).includes(sorted(live[0]).join(',')));
    }
  }
  for(const {cell,val} of step.conclusions){
    assert.deepEqual(ways(o.joint,cell),[val]);assert(P.verifyProof({...cert(q,step),target:{cell,value:val}}).ok);
  }
  return w;
}
const bridge=fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8');
const sidebar={HintProver:P};vm.runInNewContext(bridge,sidebar);
const badgeMarks=(tiles,mark)=>tiles.flatMap((t,c)=>t.marks.includes(mark)?[c]:[]);
function cards(example,proof,w,ix){
  const {input}=example,q=setup(input),rule=proof.root.steps[0].rule;
  const result=JSON.parse(sidebar.makeSidebarProof(JSON.stringify({...input,cell:q.target.cell})));
  assert.equal(result.methods[ix].name,method);const pages=result.methods[ix].pages;
  assert.equal(pages.length,3);const early=rule.lo===rule.cells.length||!rule.hi?rule.cells:[];
  const text=P.renderProofText(proof);assert(!/undefined|NaN|Infinity/.test(text));
  const notes=[];
  for(let i=0;i<2;i++){
    const p=pages[i],body=p.text.map(s=>s.text).join(''),tiles=p.figure.cells,id=i?rule.receiver:rule.source;
    assert(body.startsWith('结论 '+(i+1)+'：'));assert(body.includes('线索'+(i?'②':'①')));
    assert.deepEqual(badgeMarks(tiles,'use'),[id]);assert.deepEqual(badgeMarks(tiles,'assumed'),[]);
    const goal=rule.goal.cell,newCells=i?[goal]:early;
    assert.deepEqual(badgeMarks(tiles,'new'),newCells);
    assert.deepEqual(badgeMarks(tiles,'wr-blue'),i?[goal]:[]);
    assert.deepEqual(badgeMarks(tiles,'wr-shared'),rule.cells.filter(c=>!i||c!==goal));
    const tint=i?sorted(new Set(w.eligible.flat().filter(c=>!rule.cells.includes(c)&&c!==goal))):[];
    assert.deepEqual(badgeMarks(tiles,'wr-mint'),tint);
    for(const [c,t] of tiles.entries())if(q.facts[c]===-1){
      if(i&&c===goal)assert.equal(t.text,rule.goal.value?'雷':'空');
      else if(early.includes(c))assert.equal(t.text,rule.hi?'雷':'空');
      else assert(!t.marks.includes('mine')&&!t.marks.includes('safe'));
    }
    for(const m of body.matchAll(/[A-Z]\d*/g))assert.equal(tiles.filter(t=>t.badge===m[0]).length,1);
    if(i){
      assert(body.includes('据结论 1')&&body.includes('只保留'));
      assert(body.includes(rule.goal.value?'在段内':'紧邻段端') || rule.goal.value&&body.includes('每个保留窗内'));
    }else assert(!body.includes('线索②')&&!body.includes('保留窗'));
    notes.push(body);
  }
  return notes;
}
function publicMethods(lib,input){
  const d=lib.proveHint(input),a=lib.proveHint(input,{alternatives:true});assert(d.ok,d.error);assert(a.ok,a.error);
  const choices=[a,...a.alternatives];
  for(const o of [d,...choices])assert(lib.verifyProof(o.proof).ok);
  const summarize=o=>({type:o.proof.root.steps[0]?.rule?.type,cost:lib.proofComplexity(o.proof)});
  return {choices,report:{default:summarize(d),choices:choices.map(o=>({method:o.method,...summarize(o)}))}};
}
function tamper(q,step,o){
  const fail=fn=>{const bad=structuredClone(step);fn(bad);assert(!P.verifyProof(cert(q,bad)).ok);};
  for(const patch of [{bound:1},{source:step.rule.receiver},{lo:-1},{hi:99},{length:8},{goal:null},{cells:[]},
    {cells:[...step.rule.cells,step.rule.cells[0]]},{goal:{cell:q.target.cell,value:1-q.target.value}}])
    fail(s=>Object.assign(s.rule,patch));
  fail(s=>s.conclusions=[]);fail(s=>s.conclusions[0].val=1-q.target.value);
  fail(s=>s.conclusions.push(s.conclusions[0]));
  const rhs=o.rd.find(c=>c!==q.target.cell&&q.facts[c]===-1&&ways(o.joint,c).length===1);
  if(rhs!==undefined)fail(s=>s.conclusions.push({cell:rhs,val:ways(o.joint,rhs)[0]}));
  for(const clues of [[],q.clues.slice(0,1),q.clues.slice(1)]){
    const partial={...q,clues};assert.equal(C.inspectWallRunTransfer(partial,q.facts,step.rule),null);
    assert(!P.verifyProof(cert(partial,step)).ok);
    for(const value of [0,1])assert.match(P.proveHint({N:q.N,rows:q.rows,wall:true,evidence:clues,
      target:{cell:q.target.cell,value}}).error,/存在反例/);
  }
}
function fixture(example,baseline){
  const {input}=example,q=setup(input),{choices,report}=publicMethods(P,input);
  const ix=choices.findIndex(z=>z.method===method);assert(ix>=0,example.name);
  const step=choices[ix].proof.root.steps[0];assert.equal(step.rule.type,type);assert(!('bound' in step.rule));
  assert.deepEqual(C.wallRunTransferStep({...q,clues:q.clues.slice().reverse()},q.facts,q.target),step);
  const o=truth(q,step.rule.source,step.rule.receiver),w=check(q,step,o);
  assert.deepEqual(ways(o.right,input.target.cell),[0,1]);assert.deepEqual(P.proofComplexity(choices[ix].proof),{steps:2,branches:0});
  const notes=cards(example,choices[ix].proof,w,ix);tamper(q,step,o);
  const before=baseline&&publicMethods(baseline,input).report;
  if(before)assert(!before.choices.some(o=>o.method===method));
  const drops=[];
  if(example.name.startsWith('四格')){
    assert.deepEqual(step.rule.cells,[7,8,17,18]);
    // Stronger negative than dropping a site from a drawing: give the
    // receiver its FULL local clue and every attainable projected count.
    const group=step.rule.cells;
    for(let m=1;m<15;m++){
      const cs=group.filter((_,j)=>m&(1<<j)),counts=new Set(o.left.map(x=>o.count(x,cs)));
      const models=o.right.filter(x=>counts.has(o.count(x,cs)));assert.deepEqual(ways(models,q.target.cell),[0,1]);
      if(cs.length===3)drops.push({omit:group.find(c=>!cs.includes(c)),counts:sorted(counts),
        counterMines:sorted(models.find(x=>+x.mines.has(q.target.cell)!==q.target.value).mines)});
    }
  }
  if(['两界分别不可少','双界与另一未完段'].includes(example.name)){
    assert(step.rule.lo>0&&step.rule.hi<step.rule.cells.length);
    for(const [l,h] of [[0,step.rule.hi],[step.rule.lo,step.rule.cells.length]]){
      assert.deepEqual(ways(covers(o,step.rule.cells,l,h),q.target.cell),[0,1]);
      assert(!C.inspectWallRunTransfer(q,q.facts,{...step.rule,lo:l,hi:h}));
    }
  }
  return {name:example.name,sourceModels:o.left.length,receiverModels:o.right.length,compatibleReceiverModels:o.joint.length,
    rule:step.rule,windows:w.windows,eligible:w.eligible,...(drops.length?{drops}:{}),before,after:report,notes};
}
function sample(oldCore){
  let seed=159623,negative=0,v1=0,v2=0,legacyMatches=0;
  const rand=n=>Math.floor(n*((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296));
  for(let i=0;i<2200;i++){
    const n=3+rand(4),s=rand(n*n),r=rand(n*n),rs=ring(n,s),rd=ring(n,r);
    if(s===r||!rs.some(c=>c>=0&&rd.includes(c)))continue;
    const b=Array(n*n).fill('.');b[s]=b[r]='?';
    for(const c of new Set([...rs,...rd]))if(b[c]==='.'){const v=rand(12);if(v<3)b[c]=v===0?'F':'?';}
    const rows=()=>Array.from({length:n},(_,j)=>b.slice(j*n,j*n+n).join(''));
    for(const id of [s,r]){const vs=[...new Set(domain(rows(),id).map(m=>m.value))];b[id]=codes[values.indexOf(vs[rand(vs.length)])];}
    const input={N:n,rows:rows(),wall:true,evidence:[s,r].map(cell=>({kind:'clue',cell,value:values[codes.indexOf(b[cell])]}))};
    const q=setup(input),o=truth(q,s,r),rev=truth(q,r,s);
    for(const cell of rd.filter(c=>b[c]==='.'))for(const value of [0,1]){
      q.target={cell,value};const z=C.wallRunTransferStep(q,q.facts,q.target);
      if(oldCore){const old=oldCore.wallRunTransferStep(q,q.facts,q.target);if(old){assert.deepEqual(z,old);legacyMatches++;}}
      if(!o.joint.length||o.joint.some(w=>+w.mines.has(cell)!==value)){assert(!z);negative++;}
      if(z){check(q,z,z.rule.source===s?o:rev);if('bound' in z.rule)v1++;else v2++;}
    }
  }
  assert(v1&&v2&&negative);return {v1,v2,negative,legacyMatches};
}
function replayOld(oldCore){
  let n=0;
  for(const x of oldFixtures.fixtures){
    const q=oldFixtures.ctx(x),s=oldCore.wallRunTransferStep(q,q.facts,q.target);
    assert.deepEqual(C.wallRunTransferStep(q,q.facts,q.target),s);
    for(const g of s.conclusions){assert(P.verifyProof({...cert(q,s),target:{cell:g.cell,value:g.val}}).ok);n++;}
  }
  let runs=0;
  for(let code=0;code<3**8;code++){
    const st=Array.from({length:8},(_,k)=>Math.floor(code/3**k)%3-1),rr=[0,1,2,3,4,5,6,7];
    // The legacy helper only reads whether the domain is empty. Cover both
    // allowUnique modes, all visible ternary states, including impossible ones.
    for(const value of values)for(const flag of [false,true]){
      const l={clue:{value},ring:rr,masks:[0]};
      assert.deepEqual(C.remainingWallRun(l,st,flag),oldCore.remainingWallRun(l,st,flag));runs++;
    }
  }
  return {oldActions:n,remainingRunComparisons:runs};
}
function main(){
  const arg=name=>process.argv.includes(name)?path.resolve(process.argv[process.argv.indexOf(name)+1]):null;
  const base=arg('--baseline'),baseline=base&&require(base),oldCore=base&&require(path.join(path.dirname(base),'proof_core'));
  const cases=examples.map(x=>fixture(x,baseline)),random=sample(oldCore);
  const legacy=oldCore?replayOld(oldCore):null;
  const results={examples,findings:{baseline:base,contract:'旧 cells/bound 仍成组；新增 cells/length/lo/hi/goal，只签发 goal。双环合并只检查相容，不能贡献落子。',
    scope:'任意非空共有未知子集；标准八邻环的不同线索物理上最多共有四格。所选长度在扣除封闭段后只出现一次，其余长度按份数分别计界。',
    cases,random,legacy}};
  if(arg('--report'))fs.writeFileSync(arg('--report'),JSON.stringify(results,null,2)+'\n');
  for(const c of cases)console.log(c.name,'=>',c.after.default.type,c.after.default.cost,'；定位窗数',c.windows.length,'->',c.eligible.length);
  console.log('PASS: 两卡文本/图格、签发操作、单环与交接反例、四格所有真子集、旧证书。',random,legacy);
}
if(require.main===module)main();
