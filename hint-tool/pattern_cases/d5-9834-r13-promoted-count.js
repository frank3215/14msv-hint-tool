'use strict';

/*
 * Default-entry promotion for count.domino-partner-exclusion.
 *
 * Four ordinary [D] clues (14=1, 17=2, 20=2, 21=3) are combined by three
 * public count.compare steps and bool.difference-implication to publish
 * 9 mine => 10 mine. That relation is not a unique-viable-partner geometry
 * consequence: DominoImplication.inspect returns null on the initial board.
 * count.domino-partner-exclusion consumes the count-derived implication and
 * publishes {3,9} <= 1; together with the known-mine contact cap {2,3} <= 1,
 * bool.domino-partner-cover-safe concludes target 3 safe.
 *
 * The production default entry P.proveHint finds this exact 11-step v2 direct
 * certificate with no options and no budget extension. The complete model
 * [0,1,16,18,19,22,26,29,32,35] satisfies all four clues and [D].
 */
module.exports = {
  id: 'promotion:D:6x6/count-derived-partner-exclusion-default',
  board: {
    N: 6,
    rows: ['.F..?.', '.??..?', '..1?.2', '..23.?', '.?..?.', '......'],
    domino: true,
    clues: [
      { cell: 14, value: 1 },
      { cell: 17, value: 2 },
      { cell: 20, value: 2 },
      { cell: 21, value: 3 },
    ],
    target: { cell: 3, value: 0 },
  },
  evidence: [
    { kind: 'clue', cell: 14, value: 1 },
    { kind: 'clue', cell: 17, value: 2 },
    { kind: 'clue', cell: 20, value: 2 },
    { kind: 'clue', cell: 21, value: 3 },
    { kind: 'domino' },
  ],
  uses: [
    'count.domino-known-mine-contact-cap',
    'count.source',
    'count.compare',
    'bool.difference-implication',
    'count.domino-partner-exclusion',
    'bool.domino-partner-cover-safe',
  ],
  maxSteps: 11,
  find(ctx, initial, target) {
    const fixture = module.exports;
    const result = require('../prover').proveHint({
      N: fixture.board.N,
      rows: fixture.board.rows.slice(),
      domino: true,
      evidence: fixture.evidence.map(item => ({ ...item })),
      target: { ...target },
    });
    if (!result.ok || !result.proof.root?.direct) return null;
    const rejections = require('./d5-9834-r13-rejections.js');
    rejections.assertMissingPremiseRejected(result.proof);
    rejections.assertRemovedKnownMineContactRejected(result.proof);
    return result.proof.root;
  },
  expect: {
    clueCells: [14, 17, 20, 21],
    implication: { when: 9, then: 10 },
    partnerExclusionPair: [3, 9],
    contactCapPair: [2, 3],
    geometryImplication: null,
    countCompareSteps: 3,
    sourceCells: [[16, 22, 26, 27], [9, 13, 19], [13, 19, 26, 27], [10, 16, 22]],
    model: [0, 1, 16, 18, 19, 22, 26, 29, 32, 35],
  },
};
