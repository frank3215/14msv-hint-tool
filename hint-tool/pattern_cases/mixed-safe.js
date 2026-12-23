'use strict';
module.exports={board:{rows:["?2..","?.F.","?.??","????"],outside:true,total:4,clues:[{cell:1,value:2}],target:{cell:7,value:1}},
  find(ctx,st,target){
    const root=require('../proof_operators').proveGoalRecipe('mixed-corner-cover',ctx,st,target);
    const assert=require('node:assert/strict'),verify=r=>require('../proof_certificate').verifyProof({...ctx,mode:'direct',root:r}).ok;
    const last=root.steps.at(-1),routes=last.premises.slice(1).map(r=>root.steps.flatMap(s=>s.claims).find(c=>c.id===r.id).prop.body);
    assert(routes.length===2&&routes.every(l=>l.when.val===0&&l.then.cell===target.cell));
    assert(!ctx.adj[last.premises[0].cell].includes(target.cell),'目标必须在起点线索外');
    for(const i of [1,2]){const bad=structuredClone(root);bad.steps.at(-1).premises.splice(i,1);assert(!verify(bad),'删掉必要路线后不能覆盖');}
    return root;
  },uses:['count.remainder','implication.corner-exclusion','implication.outside-corner','bool.count-implication','bool.transitive','bool.cover'],
  reject:{op:'implication.corner-exclusion',change:b=>{b.outside=false;}}};
