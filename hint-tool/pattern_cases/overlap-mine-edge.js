'use strict';
const base=require('./overlap-exit-cover');
module.exports={...base,board:{...base.board,rows:['..?...', '.?.?..', ...base.board.rows.slice(2)],target:{cell:8,value:0}},
  find:require('../proof_operators').proveOutside,
  uses:['count.project','count.remainder','bool.outside-mine-edge-cut'],
};
