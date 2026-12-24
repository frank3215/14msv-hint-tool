'use strict';
const assert = require('node:assert/strict');
const Sample = require('./w5-wall-arcs-readable');

module.exports = {
  board: {
    rows: ['....F', '..bc.', '...F.', '...ba', '.....'],
    wall: true,
    clues: [{ cell: 18, value: 12 }, { cell: 19, value: 11 }],
    target: { cell: 17, value: 0 },
  },
  find(ctx, initial, target) {
    const r = Sample.check(ctx, initial, target);
    assert.equal(r.root.steps.length, 2);
    assert.deepEqual(r.root.steps[0].conclusions, [{ cell: 14, val: 0 }]);
    assert.deepEqual(r.shown.witness.groups.map(g => g.length), [2, 1]);
    assert.deepEqual(r.shown.witness.sourceFlags, [13]);
    assert(r.shown.witness.sourceSafe.includes(14), '前步安全事实必须参与重新切弧');
    assert(r.shown.cards[0].opts.letters.has(14), '新增安全格必须图可核对');
    assert.match(r.shown.text, /已有旗/);
    return r.root;
  },
  uses: ['wall-unit'],
  maxSteps: 2,
};
