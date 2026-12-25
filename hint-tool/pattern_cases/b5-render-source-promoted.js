'use strict';

/*
 * Changed-condition promotion:
 * - 6x6 instead of 5x5;
 * - two parallel rows without an intersection instead of a row/column pair;
 * - three fixed flags per line instead of one cancelled non-shared flag;
 * - the fill conclusion is a two-cell region instead of one lettered cell.
 *
 * Discovery still uses the unmodified public default Prover with no options.
 */
const Support = require('./b5-render-source-support.js');

const INPUT = {
  N: 6,
  rows: ['FFF???', 'FFF?..', '......', '......', '......', '......'],
  target: { cell: 10, value: 0 },
  evidence: [{ kind: 'balance' }],
  balance: true,
};

const fixture = {
  id: 'balance:line-upper-fill:6x6-parallel-rows-two-empty',
  input: INPUT,
  board: {
    rows: INPUT.rows.slice(),
    balance: true,
    clues: [],
    evidence: structuredClone(INPUT.evidence),
    target: { ...INPUT.target },
  },
  expectedOps: ['b.line-difference', 'n.difference-upper-bound', 'count.fill'],
  uses: ['b.line-difference', 'n.difference-upper-bound', 'count.fill'],
  maxSteps: 3,
  find(ctx, initial, target) {
    return Support.find(fixture, ctx, initial, target);
  },
  reject: {
    op: 'b.line-difference',
    change(board) {
      board.rows[0] = '?FF???';
    },
  },
};

module.exports = fixture;
