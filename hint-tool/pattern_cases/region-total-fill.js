'use strict';
module.exports={
  board:{rows:['.????','?????','?????','1..1?','?..??'],outside:true,total:3,
    clues:[{cell:15,value:1},{cell:18,value:1}],target:{cell:0,value:1}},
  find:require('../proof_operators').proveOutside,uses:['bool.outside-mine-edge-cut','count-fill'],
};
