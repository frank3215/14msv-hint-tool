'use strict';
module.exports = {
  board: {
    // Five cells in the symmetric difference. Four belong to the one-mine
    // source. The same production composition must project that source and
    // add the extra cell before parity.tight, without a sample proof chain.
    rows: ['?1..?', '?..0.', '??..?', '?????', '?????'],
    liar: true,
    clues: [{ cell: 1, value: 1 }, { cell: 8, value: 0 }],
    expect: { cells: [3, 6, 9, 12, 13], value: 1, size: 5 },
  },
};
