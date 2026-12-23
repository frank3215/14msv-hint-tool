'use strict';
module.exports = {
  source: {"rank":1,"fallback":false},
  board: {
    rows: ["........","..4.....","...?....",".F......","4.......",".F......",".4.F.F..","?...4.?."],
    clues: [{"cell":32,"value":4},{"cell":49,"value":4}],
    target: {"cell":40,"value":1},
    outside: true,
  },
  find(ctx,st,target){
    const assert=require('node:assert/strict'),P=require('../prover');
    const r=P.proveHint({N:ctx.N,rows:ctx.rows,target,evidence:[...ctx.clues.map(c=>({kind:'clue',...c})),{kind:'outside'}]},
      {alternatives:true,preferences:{avoidRefutation:true,avoidArithmetic:true,avoidCases:true,avoidImplications:true,avoidAttention:true,
        excludeMisc:false,forceRefutation:false}});
    assert(r.ok,r.error);assert.equal(r.method,'路径占位');
    const proof=r.proof,step=proof.root.steps.at(-1);
    assert.deepEqual(step.premises.map(p=>p.cell),[49,32]);assert.equal(st[step.args.anchor],0);
    // A leaf is still a legitimate starting square. This one is next to the
    // target, so it cannot witness the required distance from the far anchor.
    const near=structuredClone(proof);near.root.steps.at(-1).args.anchor=32;assert(!P.verifyProof(near).ok);
    const text=P.renderProofText(proof);assert.match(text,/尽头/);assert.match(text,/每层至少占一格/);
    return proof.root;
  },
  uses:['bool.outside-path-quota'],maxSteps:1,
  reject:{op:'bool.outside-path-quota',change:b=>{b.rows[4]='3.......';b.clues[0].value=3;}},
};
