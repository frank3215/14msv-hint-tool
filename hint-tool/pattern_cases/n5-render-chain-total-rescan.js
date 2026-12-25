'use strict';
const support = require('./n5-render-chain-support.js');
const sample = support.caseByName('total-rescan');
module.exports = {
  id: sample.id,
  board: {
    rows: sample.input.rows.slice(),
    clues: sample.input.evidence.filter(item => item.kind === 'clue')
      .map(item => ({ cell: item.cell, value: item.value })),
    target: { ...sample.input.target },
    total: sample.input.total,
    cancellation: true,
    coloring: 'checker',
  },
  find: support.findFor(sample.name),
  uses: ['n.color-balance', 'n.difference-upper-bound', 'count-fill'],
  maxSteps: 8,
};
