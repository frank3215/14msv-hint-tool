'use strict';
module.exports={board:{rows:['F432??..','FFFF43?.','2?6FFF..','?3FF545.','F5F43F..','F4F34F..','?423FF..','F2F2?...'],
  clues:[{cell:30,value:5}],outside:true,target:{cell:39,value:1}},find:'outside-corner-majority',
  uses:['count.outside-safe-cut','count.remainder','bool.outside-corner-majority']};
