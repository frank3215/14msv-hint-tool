'use strict';

// Pattern fixture for the projected [W] wall-chain enumeration view.
// Both boards are the frozen inputs used by the parent focus/domain math
// fixture; every certificate is found by the production Prover.proveHint and
// replayed by the public Certificate.verifyProof, never hand-filled.

const P = require('../prover.js');

const ORIGINAL = {
  input: {
    N: 7,
    rows: [
      '...a...',
      '.g.?...',
      '..Fc...',
      '.c.....',
      'Fca....',
      'F..1...',
      '.......',
    ],
    target: { cell: 15, value: 1 },
    wall: true,
    evidence: [
      { kind: 'clue', cell: 8, value: 23 },
      { kind: 'clue', cell: 17, value: 13 },
      { kind: 'clue', cell: 22, value: 13 },
    ],
  },
  focus: [15, 9, 23],
  initialCount: 8,
  finalCount: 3,
  finalValues: [
    [{ cell: 15, mine: 1 }, { cell: 9, mine: 0 }, { cell: 23, mine: 0 }],
    [{ cell: 15, mine: 1 }, { cell: 9, mine: 0 }, { cell: 23, mine: 1 }],
    [{ cell: 15, mine: 1 }, { cell: 9, mine: 1 }, { cell: 23, mine: 1 }],
  ],
};

const PROMOTED = {
  input: {
    N: 7,
    rows: [
      '.......',
      '...?...',
      '..g.c..',
      '...F.?.',
      '..c.c..',
      '...?...',
      '.......',
    ],
    target: { cell: 23, value: 1 },
    wall: true,
    evidence: [
      { kind: 'clue', cell: 16, value: 23 },
      { kind: 'clue', cell: 18, value: 13 },
      { kind: 'clue', cell: 30, value: 13 },
      { kind: 'clue', cell: 32, value: 13 },
    ],
  },
  focus: [23, 17, 25, 31],
  initialCount: 16,
  finalCount: 2,
  finalValues: [
    [{ cell: 23, mine: 1 }, { cell: 17, mine: 0 }, { cell: 25, mine: 0 }, { cell: 31, mine: 0 }],
    [{ cell: 23, mine: 1 }, { cell: 17, mine: 1 }, { cell: 25, mine: 1 }, { cell: 31, mine: 1 }],
  ],
};

function prove(input) {
  const result = P.proveHint(structuredClone(input));
  if (!result.ok) throw new Error(result.error || '生产入口没有找到证明');
  const proof = result.proof;
  if (proof.root?.steps?.length !== 1 ||
      proof.root.steps[0].rule?.type !== 'wall-chain')
    throw new Error('生产入口没有给出单步 wall-chain 证书');
  return proof;
}

module.exports = {
  ORIGINAL,
  PROMOTED,
  prove,
  // check_pattern.js representative board and production finder.
  board: {
    rows: ORIGINAL.input.rows.slice(),
    wall: true,
    clues: ORIGINAL.input.evidence.map(item => ({ cell: item.cell, value: item.value })),
    target: { ...ORIGINAL.input.target },
  },
  find(ctx, initial, target) {
    const input = {
      N: ctx.N,
      rows: ctx.rows.slice(),
      wall: true,
      target: { cell: target.cell, value: target.value },
      evidence: ctx.clues.map(clue => ({
        kind: 'clue', cell: clue.cell, value: clue.value,
      })),
    };
    return prove(input).root;
  },
  uses: ['wall-chain'],
  maxSteps: 1,
};
