'use strict';

/*
 * Changed conditions: 7x7 instead of 6x6, clue 24=3 instead of 19=4, target
 * 16, and three disconnected parts of sizes 2, 1, and 1 after deleting the
 * target. The clue's three mines force both sides of the only feasible
 * bipartition (2 cells against 1+1 cells) to contain a mine. The same public
 * search must find both capacity remainders and the existing separator step.
 */
module.exports = {
  id: 'promotion:C:7x7/[C]partition-capacity-three-parts',
  board: {
    rows: [
      '???????',
      '???????',
      '??...??',
      '???3???',
      '??.?.??',
      '???????',
      '???????',
    ],
    conn: true,
    clues: [{ cell: 24, value: 3 }],
    evidence: [
      { kind: 'clue', cell: 24, value: 3 },
      { kind: 'conn' },
    ],
    target: { cell: 16, value: 1 },
  },
  partitionAudit: {
    clueValue: 3,
    componentSizes: [1, 1, 2],
    sideSizes: [2, 2],
  },
  find: require('./c6-12671-r6-support').find,
  uses: ['source', 'remainder', 'count.conn-separator', 'count-fill'],
  maxSteps: 5,
  reject: {
    op: 'count.conn-separator',
    change: board => { board.conn = false; },
  },
};
