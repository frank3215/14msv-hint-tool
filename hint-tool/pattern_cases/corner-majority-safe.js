'use strict';
const assert=require('node:assert/strict'),O=require('../proof_operators'),S=require('../proof_state'),C=require('../proof_composition'),E=require('../engine');
module.exports={board:{rows:['..???','.F???','?????','???F.','???.F'],total:5,outside:true,target:{cell:0,value:0}},
  uses:['count.outside-corner','count.remainder','bool.outside-corner-majority'],
  find(ctx,st,target){
    const root=O.proveGoalRecipe('outside-corner-majority',ctx,st,target);assert(root);
    // Actual completions swap the side cells while preserving every board constraint.
    for(const side of [1,5]){
      const model=st.map((v,c)=>Number(v===1||c===side||c===19));
      assert.equal(model.reduce((a,b)=>a+b),ctx.total);assert(E.checkConstraint({kind:'outside'},model,ctx.N));
    }
    // Replay the same final inference against an isolated, weaker premise.
    const last=root.steps.at(-1);
    for(const value of [1,2]){
      const state=S.forkState(S.createState(ctx,st),[{kind:'prop',prop:C.count({cells:[0,1,5],side:'max',value})}],{scope:'test'});
      const step={...last,premises:[{kind:'prop',scope:'test',id:1}],claims:[{...last.claims[0],id:2}]};
      assert.equal(Boolean(O.inspectOperator(ctx,state,step)),value===1);
    }
    return root;
  }};
