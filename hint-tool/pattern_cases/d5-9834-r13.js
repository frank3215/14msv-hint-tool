'use strict';

/*
 * Original round-13 case for the [D] partner-exclusion atom.
 *
 * The strict evidence is only clue 13 = 4 and the [D] rule. Other digits on
 * the board are revealed safe cells, not authorized clues, and there is no
 * total-mine count. The two atoms are registered in the shared Composition
 * registry; the independent recipe in proof_domino_partner_exclusion_recipes.js
 * is wired through Operators, and the default entry finds the 11-step direct
 * certificate. Acceptance runs through ./d5-9834-r13-support.js.
 */
module.exports = {
  id: 'normal:D:5x5/[D]5x5-8-9834@r13',
  source: {
    file: '/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/756d6ca3f95e0fc2.json',
    rank: 1,
    fallback: false,
  },
  board: {
    N: 5,
    rows: ['FF3.?', '23.F?', '02.4.', '??F..', '.....'],
    domino: true,
    clues: [{ cell: 13, value: 4 }],
    target: { cell: 23, value: 0 },
  },
  evidence: [
    { kind: 'clue', cell: 13, value: 4 },
    { kind: 'domino' },
  ],
  uses: [
    'count.source',
    'count.domino-known-mine-contact-cap',
    'bool.domino-partner-implication',
    'count.domino-partner-exclusion',
    'count.remainder',
    'bool.count-implication',
    'bool.transitive',
    'bool.cover',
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
    require('./d5-9834-r13-rejections.js').assertMissingPremiseRejected(result.proof);
    return result.proof.root;
  },
  expect: {
    solutionCount: 6,
    targetAlwaysSafe: true,
    partnerExclusionPair: [19, 23],
    partnerExclusionPremise: { when: 23, then: 24 },
    alternativeReading: 3,
    alternativeTargetMineModel: [0, 1, 3, 8, 12, 17, 23, 24],
  },
};
