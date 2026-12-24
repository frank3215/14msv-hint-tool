'use strict';

// Key-condition promotion: 7x7 board, different clue positions and readings,
// common ordinary neighbours shrink from two to one, and the higher side's
// exclusive coloured group grows from one cell to two.  The same production
// finder discovers the same two atomic relations for target 5.
module.exports = {
  board: {
    rows: [
      '..6.2..',
      '.......',
      '.......',
      '.......',
      '.......',
      '......?',
      '.......',
    ],
    multi: true,
    clues: [
      { cell: 2, value: 6 },
      { cell: 4, value: 2 },
    ],
    evidence: [
      { kind: 'clue', cell: 2, value: 6 },
      { kind: 'clue', cell: 4, value: 2 },
    ],
    target: { cell: 5, value: 0 },
  },
  find: require('./m6-7969-r0-support').find,
  uses: ['m.exclusive-parity', 'm.weighted-side-fill'],
  maxSteps: 2,
  // Keep both readings even; 6 -> 8 leaves the parity relation untouched
  // while the higher coloured group can no longer cover the larger gap.
  reject: {
    op: 'm.weighted-side-fill',
    change: board => {
      board.rows[0] = '..8.2..';
      board.clues[0].value = 8;
      board.evidence[0].value = 8;
    },
  },
};
