'use strict';
const assert=require('node:assert/strict'),O=require('../proof_operators'),S=require('../proof_state'),C=require('../proof_composition');
module.exports={board:{rows:['?????','?....','??2??','?.???','?????'],clues:[{cell:12,value:2}],
  outside:true,target:{cell:6,value:0}},uses:['count.project','bool.outside-path-quota'],
  find(ctx,st,target){
    // A scoped upper bound is the only numerical premise available to search.
    // Its projection from the clue is replayed independently in the full proof.
    const f={cells:[6,7,8],side:'max',value:2},prop=C.count(f),limited={...ctx,clues:[]},
      state=S.forkState(S.createState(limited,st),[{kind:'prop',prop}],{scope:'root'}),
      h=O.generateOperators(limited,state,{type:'goal',target});
    let path;
    try{for(let i=0;i<500&&!path;i++){const r=h.advance({workLeft:128,checksLeft:16});if(r.status==='done')break;
      if(r.candidate?.variant==='outside-path-quota')path=r.candidate.steps;}}finally{h.close();}
    assert(path);
    return {direct:true,scope:'root',assumptions:[],imports:[],steps:[
      {kind:'operator',op:'count.project',args:{},premises:[{kind:'clue',cell:12}],claims:[{id:1,prop}],children:[]},...path],finish:{type:'goal'}};
  },
  reject:{op:'bool.outside-path-quota',change:b=>{b.rows[0]='??.??';}},
};
