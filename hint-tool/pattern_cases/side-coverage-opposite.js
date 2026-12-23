'use strict';
// Six safe neighbours. The western flag leaves only one horizontal
// direction: reaching six cells requires both vertical directions.
module.exports={board:{rows:['...','F2.','...'],outside:true,clues:[{cell:4,value:2}],target:{cell:1,value:0}},
  find:'side-coverage',uses:['count.side-coverage','count.fill'],
  reject:{op:'count.side-coverage',change:b=>{b.rows[1]='F3.';b.clues[0].value=3;}}};
