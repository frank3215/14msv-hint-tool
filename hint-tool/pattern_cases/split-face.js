'use strict';
module.exports={
  board:{rows:['..3.....','........','........','.3..5...','........','....4...','...3....','...2?...'],
    outside:true,clues:[{cell:51,value:3},{cell:59,value:2}],target:{cell:42,value:1}},
  find:require('./last-safe-exit').find,
  uses:['count.remainder','implication.outside-split-face','bool.cover'],
  reject:{op:'implication.outside-split-face',change:b=>{b.outside=false;}},
};
