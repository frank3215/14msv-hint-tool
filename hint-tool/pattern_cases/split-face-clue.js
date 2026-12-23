'use strict';
module.exports={
  board:{rows:['........','........','........','..???...','..?1?...','....?...','...?....','...2?...'],
    outside:true,clues:[{cell:35,value:1},{cell:59,value:2}],target:{cell:42,value:1}},
  find:'outside-split-face',uses:['implication.outside-split-face','bool.cover'],
};
