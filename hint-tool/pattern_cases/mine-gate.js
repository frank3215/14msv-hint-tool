'use strict';
module.exports={
  board:{rows:['F??F..2.','222F.12.','F32321??','F4F4.23.','?5F.....','1FF.....','?4.5....','F.1?.2..'],
    outside:true,clues:[{cell:27,value:4}],target:{cell:36,value:1}},
  find:require('../proof_operators').proveOutside,
  uses:['implication.outside-mine-gate','bool.anchored-cover'],maxSteps:2,
  // Open the cell immediately east of the origin: a second route reaches the rim.
  reject:{op:'implication.outside-mine-gate',change:b=>{b.rows[3]='F4F4..3.';}},
};
