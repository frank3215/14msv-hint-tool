'use strict';
module.exports = {
  board: {
    // Display 2 allows actual 1 or 3. Two flags exclude actual 1, leaving
    // exactly one mine in the unknown cell. The flags cause the uniqueness.
    rows: ['2F?', 'F.?', '???'],
    liar: true,
    clues: [{ cell: 0, value: 2 }],
    flagsPromotion: true,
    expect: { cells: [4], value: 1, size: 1 },
  },
};
