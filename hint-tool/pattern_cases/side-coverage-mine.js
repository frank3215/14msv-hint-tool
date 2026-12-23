'use strict';
// The 2 alone also sees an off-ring cell. The 1 accounts for it; the
// remaining mine is in the northwest corner or directly north of the flag.
module.exports={board:{rows:['?2.1','..??','?F..','....'],outside:true,
  clues:[{cell:1,value:2},{cell:3,value:1}],target:{cell:5,value:1}},find:'side-coverage',
  uses:['count.remainder','count.side-coverage','count.fill'],
  reject:{op:'count.side-coverage',change:b=>{b.rows[2]='.F..';}}};
