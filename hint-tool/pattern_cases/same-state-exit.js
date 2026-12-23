'use strict';
module.exports={board:{rows:['..F.....','?4.3....','F31?....','F.2?.3..','..5.....','.FFF....','?35..3..','0?.F....'],
  outside:true,clues:[{cell:49,value:3},{cell:50,value:5}],target:{cell:40,value:0}},find:'same-state-fill',
  uses:['count.outside-safe-cut','bool.same-state-fill'],
  reject:{op:'bool.same-state-fill',change:b=>{b.rows[6]='?34..3..';b.clues[1].value=4;}}};
