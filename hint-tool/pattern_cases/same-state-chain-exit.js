'use strict';
const assert=require('node:assert/strict'),O=require('../proof_operators'),S=require('../proof_state'),K=require('../proof_core');
module.exports={board:{rows:['?.?.?.?.?.?','?F5?5F3?1??',
  '?FFFFF?????',...Array(8).fill('???????????')],outside:true,
  clues:[{cell:13,value:5},{cell:15,value:5},{cell:17,value:3},{cell:19,value:1}],target:{cell:9,value:1}},
  find(ctx,st,target){
    const root=O.proveGoalRecipe('same-state-fill',ctx,st,target);assert(root);
    const cut=root.steps.find(s=>s.op==='count.outside-mine-cut'),fill=root.steps.at(-1);
    assert.deepEqual(cut.claims[0].prop.body.cells,[1,5]);assert(!cut.claims[0].prop.body.cells.includes(target.cell));
    assert.deepEqual(new Set(fill.premises.filter(p=>p.kind==='clue').map(p=>p.cell)),new Set(ctx.clues.map(c=>c.cell)));
    // Open a different exit on the rim: the claimed boundary no longer seals the flag.
    const rows=ctx.rows.slice();rows[2]='.'+rows[2].slice(1);
    assert(!O.inspectOperator({...ctx,rows},S.createState({...ctx,rows},Array.from(K.parseRows(ctx.N,rows))),cut));
    return root;
  },uses:['count.outside-mine-cut','bool.same-state-fill']};
