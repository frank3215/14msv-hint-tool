'use strict';
module.exports={
  board:{rows:['F??F??2F','222FF12F','F32321??','F4F4223F','?5FFF5FF','1FFFFFF.','?4F5...2','F?1?.2..'],
    total:26,outside:true,clues:[{cell:55,value:2}],target:{cell:52,value:1}},
  // Verify this exit proof even when the UI prefers a shorter corner proof.
  find:require('../proof_operators').proveOutside,
  uses:['count.remainder','count.outside-safe-cut','bool.count-combination'],maxSteps:3,
};
