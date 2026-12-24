'use strict';
const assert = require('node:assert/strict');
const E = require('../engine');
const { findCover } = require('./t5-full-group-cover-original');

module.exports = {
  board: {
    rows: ['??.?', 'F..1', 'F?.?', '???F'],
    clues: [{ cell: 7, value: 1 }], triple: true,
    target: { cell: 5, value: 0 },
  },
  uses: ['exact-group-cover'],
  find(ctx, st, target) {
    const root = findCover(ctx, st, target);
    const groups = root.steps[0].rule.groups;
    assert.deepEqual(groups.map(g => g.cells), [[2], [6], [10]]);
    assert.equal(groups.length, 3, '第三组必须参与同一生产 finder 的证书');

    // Any two route premises allow a target mine. Each model preserves the
    // clue, all known states and every triple except the omitted route's line.
    // This is a witness check, not another proof search or a hand-picked proof.
    const blocks = E.tripleBlocks(ctx.N);
    for (const [omit, group] of groups.entries()) {
      const model = Array.from(st, v => v === 1 ? 1 : 0);
      model[target.cell] = 1;
      group.cells.forEach(c => { model[c] = 1; });
      assert(st.every((v, c) => v === -1 || v === model[c]));
      assert(ctx.clues.every(c => E.checkConstraint({ kind: 'clue', ...c }, model, ctx.N)));
      const violated = blocks.filter(cells => cells.every(c => model[c] === 1));
      assert.deepEqual(violated, [group.trace[0].ref.cells]);
      assert(groups.every((g, i) => i === omit ||
        !g.trace[0].ref.cells.every(c => model[c] === 1)));
    }
    console.log('PASS 三组均参与目标推导，任意两组的关系都有目标为雷的模型');
    return root;
  },
};
