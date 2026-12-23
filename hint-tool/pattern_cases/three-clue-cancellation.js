'use strict';
const assert=require('node:assert/strict'),E=require('../engine'),O=require('../proof_operators');

module.exports={
  board:{rows:['121','...','???'],clues:[{cell:0,value:1},{cell:1,value:2},{cell:2,value:1}],target:{cell:4,value:0}},
  uses:['bool.count-combination'],
  find(ctx,st,target){
    // 去掉左、中、右线索时，中排可分别这样放雷。每个布局都只违反去掉的那条，且目标为雷。
    for(const [omit,middle] of ['110','010','011'].entries()){
      const model=Array.from('000'+middle+'000',Number);
      assert(st.every((v,c)=>v===-1||v===model[c])&&model[target.cell]===1-target.value);
      for(const [i,clue] of ctx.clues.entries())
        assert.equal(E.checkConstraint({kind:'clue',...clue},model,ctx.N),i!==omit);
    }
    const root=O.proveClueCombination(ctx,st,target);
    assert(root?.steps.some(s=>s.op==='bool.count-combination'&&
      s.claims.some(({prop})=>prop.theory==='bool'&&prop.body.cell===target.cell&&prop.body.val===target.value)),
      '生产搜索未用计数组合推出目标');
    return root;
  },
};
