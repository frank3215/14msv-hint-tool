'use strict';
module.exports={
  board:{rows:['F.F?F1','.42222','..?12F','..F?2F','?.F53?','..FFF?'],outside:true,
    clues:[{cell:7,value:4},{cell:8,value:2}],target:{cell:1,value:1}},
  find:'outside-detour',
  uses:['count.remainder','bool.outside-detour','clue-unit'],maxSteps:3,
};
