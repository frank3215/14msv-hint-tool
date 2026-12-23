'use strict';
const assert=require('node:assert/strict'),O=require('../proof_operators'),S=require('../proof_state'),C=require('../proof_composition');
module.exports={
  board:{rows:['F.?.?','..?.?','???.?','???F.','?????'],total:4,outside:true,target:{cell:6,value:0}},
  uses:['count.project','count.outside-mine-cut','count.remainder','bool.outside-corner-majority'],
  find(ctx,st,target){
    // Supply only an upper bound to discovery. The total independently
    // certifies that input on replay; it is unavailable to the search.
    const f={cells:[1,5,6,8,19],side:'max',value:2},input={kind:'operator',op:'count.project',args:{},
      premises:[{kind:'total'}],claims:[{id:1,prop:C.count(f)}],children:[]};
    const restricted={...ctx,total:undefined},state=S.forkState(S.createState(restricted,st),
      [{kind:'prop',prop:C.count(f)}],{scope:'root'}),h=O.generateOperators(restricted,state,{type:'goal',target});
    let path,published=false;
    try{for(let i=0;i<1000&&(!path||!published);i++){
      const r=h.advance({workLeft:128,checksLeft:16});if(r.status==='done')break;if(!r.candidate)continue;
      const steps=r.candidate.steps;
      if(r.candidate.variant==='outside-corner-majority')path=steps;
      if(steps.length===1&&steps[0].op==='count.outside-mine-cut'&&
        String(steps[0].claims[0].prop.body.cells)==='8,19')published=true;
    }}finally{h.close();}
    assert(path&&published,'只有上界时仍须发现拐角证明并独立发布雷路出口');
    return {scope:'root',imports:[],assumptions:[],direct:true,steps:[input,...path],finish:{type:'goal'}};
  },
};
