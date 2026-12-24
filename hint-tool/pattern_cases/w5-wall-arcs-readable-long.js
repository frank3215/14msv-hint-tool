'use strict';
const assert = require('node:assert/strict');
const Sample = require('./w5-wall-arcs-readable'), Wall = require('../proof_wall_readable');

module.exports = {
  // The centers are two rows apart. Common arcs are single flagged sites,
  // and the receiving ring has a FIVE-cell unique arc, not the original three.
  board: {
    rows: ['??a??', '?F?F?', '?.b.?', '?...?', '?????'],
    wall: true,
    clues: [{ cell: 2, value: 11 }, { cell: 12, value: 12 }],
    target: { cell: 16, value: 0 },
  },
  find(ctx, initial, target) {
    const r = Sample.check(ctx, initial, target);
    assert.equal(r.root.steps.length, 1);
    assert.equal(r.shown.witness.unique.length, 5);
    assert.deepEqual(r.shown.witness.groups.map(g => g.length), [1, 1]);
    assert.equal(r.shown.witness.unique.indexOf(target.cell), 3,
      '目标移到五格弧内偏离中点的位置');
    assert.deepEqual(r.last.rule.cells, [12], '公共格已有旗时，现有单环 wall-unit 足够');
    assert.deepEqual(r.last.conclusions.map(x => x.cell), [16, 17, 18]);
    for (const cell of r.shown.witness.interior)
      assert(Wall.find(ctx, initial, { cell, value: 0 }), '同一 finder 支持每个内部目标');
    for (const cell of [r.shown.witness.unique[0], r.shown.witness.unique.at(-1)])
      assert.equal(Wall.find(ctx, initial, { cell, value: 0 }), null, '端点不由此关系证空');
    return Sample.production(ctx,target);
  },
  uses: ['wall-unit'],
  maxSteps: 1,
};
