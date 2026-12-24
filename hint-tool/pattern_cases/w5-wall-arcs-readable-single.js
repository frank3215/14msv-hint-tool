'use strict';
const assert = require('node:assert/strict');
const Sample = require('./w5-wall-arcs-readable');

module.exports = {
  // One common flagged site, source 1 and receiver 2. The unique arc has
  // seven cells, with five interior cells. This checks that 11/12 and two
  // common groups are consequences of the original, not hard-coded inputs.
  board: {
    rows: ['1????', '?F..?', '?.2.?', '?...?', '?????'],
    wall: true,
    clues: [{ cell: 0, value: 1 }, { cell: 12, value: 2 }],
    target: { cell: 8, value: 0 },
  },
  find(ctx, initial, target) {
    const r = Sample.check(ctx, initial, target);
    assert.equal(r.shown.witness.k, 1);
    assert.equal(r.shown.witness.unique.length, 7);
    assert.equal(r.shown.witness.unique.indexOf(target.cell), 1);
    assert.deepEqual(r.last.conclusions.map(x => x.cell), [8, 13, 16, 17, 18]);
    return r.root;
  },
  uses: ['wall-unit'],
  maxSteps: 1,
};
