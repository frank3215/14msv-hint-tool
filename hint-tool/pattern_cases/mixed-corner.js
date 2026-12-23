'use strict';
module.exports={board:{rows:[".?22....","..F.4...","....FFF.","....F6F?","....F522","....F?F?","......F.","........"],outside:true,clues:[{cell:3,value:2},{cell:12,value:4}],target:{cell:13,value:0}},
  find:'mixed-corner-cover',uses:['count.remainder','implication.corner-exclusion','implication.outside-corner','bool.count-implication','bool.transitive','bool.cover'],
  reject:{op:'implication.corner-exclusion',change:b=>{b.outside=false;}}};
