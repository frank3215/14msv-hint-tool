'use strict';

/*
 * Promoted multi-relation ledger example:
 * - two independently authorized real clues instead of one;
 * - the default chain has three count.compare steps instead of two;
 * - the final fill is a two-cell region.
 *
 * Every relation is still discovered by the unmodified default Prover with
 * no options; no combined fact is supplied by the fixture.
 */
const Support = require('./b5-render-source-support.js');

const INPUT = {
  N: 5,
  rows: ['1....', '?....', '.....', '.4...', '...1.'],
  target: { cell: 10, value: 0 },
  evidence: [
    { kind: 'clue', cell: 0, value: 1 },
    { kind: 'clue', cell: 23, value: 1 },
    { kind: 'balance' },
  ],
  balance: true,
};

const fixture = {
  id: 'normal:B:5x5/[B]5x5-10-12038@r2',
  input: INPUT,
  board: {
    rows: INPUT.rows.slice(),
    balance: true,
    clues: [
      { cell: 0, value: 1 },
      { cell: 23, value: 1 },
    ],
    evidence: structuredClone(INPUT.evidence),
    target: { ...INPUT.target },
  },
  expectedOps: [
    'count.source', 'count.source', 'count.compare',
    'b.line-difference', 'count.compare',
    'b.line-difference', 'count.compare',
    'n.difference-upper-bound', 'count.fill',
  ],
  uses: [
    'count.source', 'b.line-difference', 'count.compare',
    'n.difference-upper-bound', 'count.fill',
  ],
  maxSteps: 9,
  find(ctx, initial, target) {
    return Support.find(fixture, ctx, initial, target);
  },
};

module.exports = fixture;
