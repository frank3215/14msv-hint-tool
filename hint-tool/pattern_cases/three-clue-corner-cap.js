'use strict';
const base=require('./overlap-corner-cap');
module.exports={...base,board:{
  rows:['.......','.......','.......','..F4...','...?...','??3?3??','??.?.??'],
  clues:[{cell:24,value:4},{cell:37,value:3},{cell:39,value:3}],outside:true,target:{cell:17,value:0}},
  find(ctx,st,target){
    const root=base.find(ctx,st,target);
    const used=root?.steps.flatMap(s=>(s.premises||[]).filter(r=>r.kind==='clue').map(r=>r.cell));
    require('node:assert/strict').deepEqual(new Set(used),new Set(ctx.clues.map(q=>q.cell)));
    return root;
  },
};
