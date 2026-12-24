'use strict';
module.exports = {
  board: {
    // The equal-count group has THREE unknown cells, not the original two.
    // Source 10 needs three mines among {5,11,15,16}; its remaining two
    // cells give a real lower bound for the cover. No proof steps are supplied.
    rows: ['?..??', '.10.?', '4.?.?', '..???', '?????'],
    liar: true,
    clues: [{ cell: 6, value: 1 }, { cell: 7, value: 0 }, { cell: 10, value: 4 }],
    target: { cell: 8, value: 0 },
    expect: { cells: [5, 8, 13], value: 1, size: 3 },
    difference: { positive: [1, 2, 11], negative: [5], side: 'exact', value: 0 },
  },
};
