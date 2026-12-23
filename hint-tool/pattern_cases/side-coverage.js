'use strict';
module.exports={board:require('./mixed-corner').board,find:'side-coverage',
  uses:['count.side-coverage','count.remainder','count.fill'],
  reject:{op:'count.side-coverage',change:b=>{b.outside=false;}}};
