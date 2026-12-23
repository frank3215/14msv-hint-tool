'use strict';
module.exports={board:{rows:['.?.','?.?','...'],total:5,outside:true,target:{cell:4,value:0}},
  find(ctx,st,target){
    const root=require('../proof_operators').proveGoalRecipe('outside-detour',ctx,st,target);
    // The first known safe square reaches either side in budget without the
    // centre; only the left/right pair proves the gate.
    require('node:assert/strict').deepEqual(root?.steps.at(-1).args.ends.slice().sort((a,b)=>a-b),[3,5]);
    return root;
  },uses:['bool.outside-detour'],maxSteps:1,
  reject:{op:'bool.outside-detour',change:b=>{b.total=4;}}};
