'use strict';

// Genuine promotion for [D]/[S] no-mine-neighbor:
// target 12 has orthogonal neighbours 7, 11, 13, 17.  Cells 11, 13 and 17
// are known safe initially, while 7 is not.  The authorized clue 0 at cell 2
// sees 7 (but not 12), so its public step first derives 7 safe; only then do
// all four orthogonal neighbours of 12 become safe for the no-neighbour step.
module.exports = {
  id: 'S-no-mine-neighbor-derived-neighbour-promoted',
  board: {
    rows: ['??0??', '??.??', '??.??', '?????', '???..'],
    snake: true,
    clues: [{ cell: 2, value: 0 }],
    evidence: [
      { kind: 'clue', cell: 2, value: 0 },
      { kind: 'snake' },
    ],
    target: { cell: 12, value: 0 },
  },
  find: (ctx, initial, target) =>
    require('./s5-12508-r6-support').find(
      ctx, initial, target, module.exports
    ),
  uses: ['clue-unit', 'bool.domino-no-partner-safe'],
  maxSteps: 2,
  reject: {
    op: 'bool.domino-no-partner-safe',
    // Cell 13 is not seen by clue 2, so the preceding clue-unit step still
    // derives 7 safe.  Making 13 unknown removes one critical initial safe
    // orthogonal neighbour of target 12 and must make the final step reject.
    change: board => { board.rows[2] = '??..?'; },
  },
};
