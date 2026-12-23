'use strict';
module.exports={
  board:{rows:['.FFF?00?','??442??1','13F?F?..','?FFFF..F','4FFF434.','FF53?...','F44F?F..','??FF4F?.'],
    outside:true,clues:[{cell:37,value:3},{cell:38,value:4}],target:{cell:45,value:1}},
  find:require('../proof_operators').proveOutside,
  uses:['count.outside-safe-cut','count.remainder','bool.outside-detour','count-fill'],maxSteps:5,
};
