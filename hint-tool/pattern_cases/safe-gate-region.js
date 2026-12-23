'use strict';
module.exports={
  board:{rows:['F..F','?F.F','????','????'],total:6,outside:true,clues:[],target:{cell:6,value:0}},
  find:require('../proof_operators').proveOutside,
  uses:['implication.outside-safe-gate','bool.anchored-cover'],maxSteps:2,
};
