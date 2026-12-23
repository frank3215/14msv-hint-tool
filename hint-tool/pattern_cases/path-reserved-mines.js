const assert=require('node:assert/strict'),O=require('../proof_operators');
module.exports={board:{rows:['1.....1',...Array(6).fill('.......')],outside:true,total:5,
  clues:[{cell:0,value:1},{cell:6,value:1}],target:{cell:24,value:0}},uses:['count.remainder','bool.outside-path-quota'],
  find(ctx,st,target){
    const root=O.proveGoalRecipe('outside-path-quota',ctx,st,target);
    assert(root);
    const steps=root.steps.filter(s=>s.op==='count.remainder');
    assert.equal(steps.length,2);
    assert.deepEqual(steps.flatMap(s=>s.premises.filter(r=>r.kind==='clue').map(r=>r.cell)).sort(),[0,6]);
    assert(steps[1].premises.some(r=>r.kind==='prop'&&r.id===steps[0].claims[0].id));
    assert(root.steps.at(-1).premises.some(r=>r.kind==='prop'&&r.id===steps[1].claims[0].id));
    return root;
  }};
