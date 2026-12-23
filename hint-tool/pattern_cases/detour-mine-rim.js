'use strict';
module.exports={board:{rows:['.....','.....','?.F.?','.....','..?..'],total:3,outside:true,target:{cell:7,value:1}},
  find:'outside-detour',uses:['bool.outside-detour'],maxSteps:1,
  // The existing central flag now has an equally short right-hand route.
  reject:{op:'bool.outside-detour',change:b=>{b.rows[2]='?.F..';}}};
