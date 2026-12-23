'use strict';
// One representative board, the production finder and the production verifier.
// Checking fixtures never needs a browser or a second search on the negative.
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),{performance}=require('node:perf_hooks');
const E=require('./engine');
const K=require('./proof_core'),O=require('./proof_operators'),S=require('./proof_state'),Cert=require('./proof_certificate');
const nameOf=s=>s.op||s.rule?.type;
function context(board){
  const {rows,clues=[],target,wall=false,multi=false,liar=false}=board,N=rows.length;
  const cross=board.cross===true || (board.evidence||[]).some(e=>e&&e.kind==='cross');
  const reach=(board.evidence||[]).find(e=>e&&e.kind==='cross')?.reach || board.reach || 2;
  assert(K.validRows(N,rows,wall)&&K.validTarget(target,N*N),'样例的盘面或目标无效');
  const facts=Array.from(K.parseRows(N,rows,wall));
  assert.equal(facts[target.cell],-1,'样例的目标格必须未定');
  assert.equal(K.clueEvidenceError(N,rows,facts,clues,multi,liar,wall,false,cross),null);
  return {...board,cross,reach,version:2,N,n:N*N,clues,adj:K.buildAdj(N),facts};
}
// Follow actual checked writes, reads and scoped references from the target.
// Merely including an unused step with the advertised name is not a pass.
const goalSteps=Cert.directGoalSteps;
function checkPattern({board,find,uses,maxSteps,reject}){
  const t=performance.now(),ctx=context(board);
  assert(typeof find==='function'||typeof find==='string','请指定实际范式的发现入口');
  assert(Array.isArray(uses)&&uses.length,'请指定应参与推导的算子');
  const search=structuredClone(ctx),root=typeof find==='string'?O.proveGoalRecipe(find,search,search.facts,search.target):
    find(search,search.facts,search.target);
  assert(root?.direct,'该范式未找到直接证明');
  // Count-style tactics return a v1 direct plan ({direct,steps}) without the
  // v2 node envelope. Operator recipes return version-2 nodes with scope/finish.
  const legacyV1=!root.scope&&!root.finish;
  const checked=Cert.verifyProof({...ctx,version:legacyV1?1:2,root,mode:'direct'});assert(checked.ok,checked.errors.join('；'));
  const trace=checked.trace;
  assert(!trace.assumptions.length&&trace.steps.every(e=>!e.children.length),'快速入口适用于无分支的直接范式');
  const used=goalSteps(trace,ctx.target),ops=used.map(e=>nameOf(e.step));
  for(const op of uses)assert(ops.includes(op),'目标的依赖链没有 '+op+'；实际：'+ops.join(' → '));
  if(maxSteps!==undefined)assert(root.steps.length<=maxSteps,'证明超过承诺步数 '+maxSteps);
  if(reject){
    const e=used.find(e=>nameOf(e.step)===reject.op);assert(e,'反例没有命中目标依赖链上的算子 '+reject.op);
    const other=structuredClone(board);reject.change(other);assert.notDeepEqual(other,board,'反例必须改变前提');
    const c=context(other);
    let s=S.createState(c,c.facts,legacyV1?{scope:'root',version:1}:{scope:root.scope});
    for(const step of root.steps.slice(0,e.index)){
      const effect=O.inspectOperator(c,s,step);assert(effect,'反例在待测算子之前已失效：'+nameOf(step));
      s=S.commitChecked(s,effect);assert(s);
    }
    assert(!O.inspectOperator(c,s,e.step),'缺少关键前提时仍接受 '+reject.op);
  }
  return {ops,negative:reject?.op,ms:Math.round(performance.now()-t)};
}
// Board modes interpret clues. A proof may use only the first hint's evidence.
function boardFromFirstHint(result){
  if(result?.status!=='ok')throw Error(result?.status==='no-hint'?'原盘没有提示 #1':result?.error||'需要 first_hint.js 输出的完整 JSON');
  const {board:raw,firstHint:h}=result;
  assert(raw&&Array.isArray(raw.rules)&&raw.rules.every(r=>typeof r?.kind==='string')&&
    h?.rank===1&&typeof h.fallback==='boolean'&&Array.isArray(h.evidence)&&h.cost===h.evidence.length,'首条提示 JSON 不完整');
  const {size:N,rows,rules}=raw,kinds=new Set(rules.map(r=>r.kind)),board={rows,clues:[]};
  for(const mode of ['multi','liar','wall'])if(kinds.has(mode))board[mode]=true;
  assert(!(board.wall&&(board.multi||board.liar))&&K.validRows(N,rows,board.wall),'原盘尺寸、编码或线索模式不符');
  const rawTotal=E.readTotal(N,rules,true);
  assert(!rawTotal.error&&rawTotal.total===raw.total,'原盘总雷数与规则栏不符');
  const t=h.target;
  assert(K.validTarget(t,N*N)&&t.row===Math.floor(t.cell/N)+1&&t.column===t.cell%N+1&&
    t.state===(t.value?'mine':'safe'),'首条目标的格号、行列或雷空不符');
  board.target={cell:t.cell,value:t.value};
  for(const e of h.evidence){
    if(e?.kind==='clue'){
      assert(Number.isInteger(e.cell)&&e.cell>=0&&e.cell<N*N&&E.clueValue(rows[Math.floor(e.cell/N)][e.cell%N],board.wall)===e.value,
        '证据线索与截图数字不符');
      board.clues.push({cell:e.cell,value:e.value});
    }else if(e?.kind==='total'){
      assert(e.value!=null&&e.value===raw.total,'证据总雷数与原盘不符');
      board.total=e.value;
    }else if(e?.kind==='cross'){
      board.cross=true;
      if(Number.isInteger(e.reach)) board.reach=e.reach;
      if(e.crossShape) board.crossShape=e.crossShape;
    }else if(['domino','cancellation','snake'].includes(e?.kind)){
      board[e.kind]=true;
      if(e.coloring) board.coloring=e.coloring;
    }else{
      assert(['conn','outside','quad','triple'].includes(e?.kind)&&kinds.has(e.kind),'未知或不在原盘的证据规则：'+e?.kind);
      board[e.kind]=true;
    }
  }
  context(board);
  return board;
}

const caseDir=path.join(__dirname,'pattern_cases');
async function initPattern(name,source){
  assert(typeof name==='string'&&/^[\w][\w-]*$/.test(name)&&name!=='init','请使用未占用的样例名（字母、数字、下划线或连字符），不能传路径');
  const file=path.join(caseDir,name+'.js');
  assert(!fs.existsSync(file),'样例已存在，未覆盖：'+file);
  const result=path.extname(source).toLowerCase()==='.json'?JSON.parse(fs.readFileSync(source,'utf8')):await require('./first_hint').firstHint(source);
  const board=boardFromFirstHint(result),sourceInfo={rank:1,fallback:result.firstHint.fallback};
  const fields=Object.entries(board).map(([k,v])=>'    '+k+': '+JSON.stringify(v)+',').join('\n');
  const draft="'use strict';\nmodule.exports = {\n  source: "+JSON.stringify(sourceInfo)+',\n  board: {\n'+fields+
    '\n  },\n  find: null, // 填生产搜索入口或已登记的范式名。\n  uses: [], // 填应出现在目标推导中的算子名。\n};\n';
  const fd=fs.openSync(file,'wx');
  try{try{fs.writeFileSync(fd,draft);}finally{fs.closeSync(fd);}}catch(err){fs.unlinkSync(file);throw err;}
  console.log('DRAFT '+file+'\n请核对原盘：'+JSON.stringify(result.board)+'\n填写 find 和 uses 后运行：node hint-tool/check_pattern.js '+name);
}

async function main(args){
  if(!args.length||args.includes('--help')||args.includes('-h')){
    console.log('用法：node hint-tool/check_pattern.js <样例名或本地 .js 路径> […]\n'+
      '      node hint-tool/check_pattern.js init <新样例名> <原始截图或 first_hint 的完整 .json>\n'+
      'init 只生成草稿，不覆盖已有样例。例：node hint-tool/check_pattern.js mine-gate');
    if(!args.length)process.exitCode=2;
  }else if(args[0]==='init'){
    assert(args.length===3,'用法：node hint-tool/check_pattern.js init <新样例名> <原始截图或 .json>');
    await initPattern(args[1],args[2]);
  }else for(const arg of args){
    const file=/^[\w-]+$/.test(arg)?path.join(caseDir,arg+'.js'):path.resolve(arg);
    const r=checkPattern(require(file));
    console.log('PASS '+arg+' · '+r.ops.join(' → ')+(r.negative?'；关键前提移除后拒绝 '+r.negative:'')+' · '+r.ms+' ms');
  }
}
if(require.main===module)main(process.argv.slice(2)).catch(err=>{console.error('FAIL: '+err.message);process.exitCode=1;});
module.exports={checkPattern,boardFromFirstHint};
