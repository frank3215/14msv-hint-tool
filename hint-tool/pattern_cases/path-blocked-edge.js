'use strict';
module.exports={board:{rows:['.1...','.....','?...?','.....','..?..'],clues:[{cell:1,value:1}],
  total:3,outside:true,target:{cell:12,value:0}},find:'outside-path-quota',uses:['bool.outside-path-quota'],maxSteps:1,
  reject:{op:'bool.outside-path-quota',change:b=>{b.rows[0]='.2...';b.clues[0].value=2;}}};
