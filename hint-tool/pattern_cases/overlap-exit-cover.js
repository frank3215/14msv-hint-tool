'use strict';
module.exports={
  board:{rows:['..?...', '.???..', '.?....', '..2...', '..2...', '.?.?..'],
    clues:[{cell:20,value:2},{cell:26,value:2}],outside:true,target:{cell:14,value:0}},
  find:'outside-neighbor-cover',
  uses:['count.project','count.remainder','bool.outside-neighbor-cover'],
};
