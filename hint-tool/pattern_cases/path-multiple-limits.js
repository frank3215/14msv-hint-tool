'use strict';
const assert=require('node:assert/strict'),E=require('../engine'),X=require('../outside_rules');
module.exports={board:{rows:['.....','.1...','....?','.1...','.....'],clues:[{cell:6,value:1},{cell:16,value:1}],
  total:3,outside:true,target:{cell:12,value:0}},uses:['bool.outside-path-quota'],maxSteps:1,
  find(ctx,st,target){
    const root=require('../proof_operators').proveGoalRecipe('outside-path-quota',ctx,st,target),
      refs=root?.steps.at(-1).premises;
    assert(refs?.some(r=>r.kind==='total'));assert.deepEqual(new Set(refs.filter(r=>r.kind==='clue').map(r=>r.cell)),new Set([6,16]));
    // Each omitted cap admits an actual three-mine path, respecting every
    // other premise, not just a cheaper walk in an approximate graph.
    const g=X.geometry(ctx.N);
    for(const [omit,path] of [[6,[12,7,2]],[16,[12,17,22]]]){
      const board=st.map((_,c)=>Number(path.includes(c)));
      assert(st.every((v,c)=>v===-1||board[c]===v));assert.equal(board[target.cell],1);
      assert.equal(board.reduce((s,v)=>s+v,0),ctx.total);
      assert.equal(X.components(g,c=>!board[c]).length,1);
      assert(X.components(g,c=>board[c]).every(cs=>cs.some(g.edge)));
      for(const clue of ctx.clues)assert.equal(E.checkConstraint({kind:'clue',...clue},board,ctx.N),clue.cell!==omit);
    }
    return root;
  }};
