'use strict';
const original = require('./c5-conn-source-remainder');

module.exports = {
  board: {
    rows: ['...?', '1?..', '??1.', '??..'],
    conn: true,
    clues: [{ cell: 4, value: 1 }, { cell: 10, value: 1 }],
    target: { cell: 0, value: 0 },
    // This expectation is checked after production search, never supplied
    // to the finder as an extra premise or a chosen combination.
    requiredSourceClue: 10,
  },
  find: original.find,
  uses: ['source', 'count.conn-separator', 'remainder'],
};
