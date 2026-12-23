'use strict';
module.exports={
  board:{rows:['..3.....','........','........','.3..5...','........','..F34...','...3....','...2?...'],
    clues:[{cell:43,value:3},{cell:51,value:3}],outside:true,target:{cell:35,value:0}},
  find:require('../proof_operators').proveOutside,
  uses:['count.project','count.remainder','implication.outside-corner','bool.implication-cap'],
};
