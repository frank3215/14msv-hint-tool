'use strict';

// An authorized ordinary clue first establishes mine 7. Together with the
// two existing flags this makes a three-mine 2x2; its last cell 8 is safe.
// The source must retain all four cells, including all three known mines.
module.exports = {
  id: 'snake-block-max3-derived-mine',
  input: {
    N: 3,
    rows: ['???', '?FF', '2..'],
    target: { cell: 8, value: 0 },
    evidence: [{ kind: 'clue', cell: 6, value: 2 }, { kind: 'snake' }],
    snake: true,
  },
  clue: 6,
  derivedMine: 7,
  block: [4, 5, 7, 8],
  top: 4,
};
