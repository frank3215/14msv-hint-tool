'use strict';
module.exports={
  board:{rows:['F??F??2F','222FF12F','F32321??','F4F4223F','?5FFF5FF','1FFFFFF.','?4F5....','F?1?.2..'],
    total:26,outside:true,clues:[{cell:61,value:2}],target:{cell:55,value:0}},
  find(ctx){return require('../prover').proveHint({N:ctx.N,rows:ctx.rows,target:ctx.target,evidence:[
    ...ctx.clues.map(c=>({...c,kind:'clue'})),{kind:'total',value:ctx.total},{kind:'outside'}]}).proof?.root;},
  uses:['count.remainder','implication.outside-safe-gate','bool.anchored-cover'],maxSteps:3,
  reject:{op:'implication.outside-safe-gate',change:b=>{b.outside=false;}},
};
