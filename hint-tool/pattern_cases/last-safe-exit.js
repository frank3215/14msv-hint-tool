'use strict';
module.exports={
  board:{rows:['F??F??2F','222FF12F','F32321??','F4F4223F','?5FFF5FF','1FF.FFF.','?4.5....','F.1?.2..'],
    outside:true,clues:[{cell:51,value:5}],target:{cell:43,value:1}},
  find(ctx){return require('../prover').proveHint({N:ctx.N,rows:ctx.rows,target:ctx.target,
    evidence:[...ctx.clues.map(c=>({...c,kind:'clue'})),{kind:'outside'}]}).proof?.root;},
  uses:['count.outside-safe-cut','bool.count-combination'],maxSteps:2,
};
