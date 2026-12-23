'use strict';
module.exports={board:{rows:['..3.....','........','........','.3..5...','...4....','..F34...','...3....','...2?...'],
  clues:[{cell:28,value:5}],outside:true,target:{cell:21,value:1}},find:'outside-corner-majority',
  uses:['count.outside-corner','count.remainder','count.project','bool.outside-corner-majority']};
