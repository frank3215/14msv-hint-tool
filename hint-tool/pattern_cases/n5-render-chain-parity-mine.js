'use strict';
const support = require('./n5-render-chain-support.js');
const sample = support.caseByName('parity-mine');
module.exports = {
  id: sample.id,
  board: {
    rows: sample.input.rows.slice(),
    clues: sample.input.evidence.filter(item => item.kind === 'clue')
      .map(item => ({ cell: item.cell, value: item.value })),
    target: { ...sample.input.target },
    cancellation: true,
    coloring: 'checker',
  },
  find: support.findFor(sample.name),
  uses: [
    'n.color-balance', 'n.difference-lower-bound', 'count-fill',
  ],
  maxSteps: 3,
};
