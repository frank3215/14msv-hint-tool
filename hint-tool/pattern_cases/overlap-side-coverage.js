'use strict';
module.exports={board:{rows:['.?..','.?..','F.3F','.1?F'],outside:true,
  clues:[{cell:13,value:1},{cell:10,value:3}],target:{cell:7,value:1}},
  find:'side-coverage',uses:['count.project','count.remainder','count.side-coverage','count.fill']};
