'use strict';
const fs=require('node:fs/promises'),P=require('./prover');
const {firstHint}=require('./first_hint'),{boardFromFirstHint}=require('./check_pattern');

async function main(args){
  const usage='用法：node hint-tool/first_proof.js <原始截图或 first_hint.js 输出的 JSON>';
  if(args.length===1&&['--help','-h'].includes(args[0]))return console.log(usage);
  if(args.length!==1)throw Error(usage);
  const file=args[0],result=/\.json$/i.test(file)?JSON.parse(await fs.readFile(file,'utf8')):await firstHint(file);
  const board=boardFromFirstHint(result),{evidence}=result.firstHint;
  const {rows,target,multi,liar,wall,domino,cancellation,coloring,cross,crossShape,reach,snake,total:evidenceTotal}=board;
  const total=evidenceTotal ?? null;
  const input={N:rows.length,rows,target,evidence,total,multi,liar,wall,domino,cancellation,coloring,cross,crossShape,reach,snake};
  const r=P.proveHint(structuredClone(input),{alternatives:true,
    preferences:{avoidRefutation:true,avoidArithmetic:true,avoidCases:true,avoidImplications:true,avoidAttention:true}});
  if(!r.ok)throw Error(r.error||'引擎未找到证明');
  const checked=P.verifyProof(r.proof);
  if(!checked.ok)throw Error(checked.errors.join('；'));
  console.log(JSON.stringify({...result,proof:{method:r.method,mode:r.proof.mode,text:P.renderProofText(r.proof,input),
    steps:r.proof.root?.steps||r.proof.steps}},null,2));
}
if(require.main===module)main(process.argv.slice(2)).catch(err=>{console.error(err.message);process.exitCode=1;});
