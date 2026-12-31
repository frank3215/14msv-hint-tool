'use strict';
const assert = require('node:assert/strict');
const P = require('./prover.js');
const C = require('./cancellation_proof.js');
const cancel = { kind: 'cancellation', coloring: 'checker' };
const clue = (cell, value) => ({ kind: 'clue', cell, value });
const totalBoard = {
  N: 8,
  rows: ['F2FF11F0', '231F0FF?', 'F1102FF0', '1FF10F?2',
    '0F01?2F?', '011FFF3F', 'F1F2.?4?', '.....F?F'],
  evidence: [clue(49, 1), clue(51, 2), { kind: 'total', value: 26 }, cancel],
  cancellation: true, coloring: 'checker', target: { cell: 52, value: 1 },
};
const networkBoard = {
  N: 7,
  rows: ['0...0..', '1......', '0F.....', '0.....2',
    '..002..', '1......', '.....01'],
  evidence: [clue(21, 0), clue(30, 0), clue(31, 0), cancel],
  cancellation: true, coloring: 'checker', target: { cell: 25, value: 0 },
};

// Original complaints exercise both public search paths, all preferences,
// alternatives, public replay, and direct rendering of a retained certificate.
for (const input of [totalBoard, networkBoard]) {
  for (const strict of [false, true]) for (const atomicOnly of [false, true]) {
    const preferences = Object.fromEntries(['avoidRefutation', 'avoidCases',
      'avoidArithmetic', 'avoidImplications', 'avoidAttention'].map(k => [k, strict]));
    const r = P.proveHint(input, { atomicOnly, alternatives: true, preferences });
    assert.equal(r.ok, false);
    assert.equal(r.status, 'readable_proof_unavailable');
    assert.equal(r.errorCode, 'N_OPAQUE_ENDPOINT_CERTIFICATE');
    assert.equal(r.proof, undefined, 'machine certificate must not be a displayed proof');
    assert.deepEqual(r.alternatives, []);
    assert.equal(r.diagnostics.verified, true);
    assert.equal(P.verifyProof(r.diagnostics.proof).ok, true,
      'presentation removal must preserve mathematical replay');
    for (const render of [P.renderProofText, P.renderProofHtml])
      assert.throws(() => render(r.diagnostics.proof),
        e => e.code === 'N_OPAQUE_ENDPOINT_CERTIFICATE');
  }
  assert.equal(P.hasOneStepProof(input), false);
}

// An authorized whole-board total still has a complete, local explanation.
const whole = { N: 2, rows: ['.?', '??'],
  evidence: [{ kind: 'total', value: 1 }, cancel],
  cancellation: true, target: { cell: 0, value: 1 } };
for (const atomicOnly of [false, true]) {
  const r = P.proveHint(whole, { atomicOnly });
  assert.equal(r.ok, true, r.error);
  assert.equal(P.verifyProof(r.proof).ok, true);
  assert.match(P.renderProofText(r.proof), /每个格都必须放雷/);
  assert.doesNotMatch(P.renderProofText(r.proof), /容量|名额|联立|钉/);
}

// Explainable fill/pair search remains available instead of disabling [N].
const fill = { N: 8,
  rows: ['.0.....1', '1...0...', '.....2..', '..2..2..',
    '110.....', 'F22.....', '3F1.....', '.....0..'],
  evidence: [clue(48, 3), cancel], cancellation: true,
  target: { cell: 56, value: 1 } };
assert.equal(P.proveHint(fill).ok, true);
assert.equal(P.hasOneStepProof(fill), true);
assert.equal(C.isHumanRule({ type: 'n-total-quota', variant: 'whole', clues: [] }), true);
assert.equal(C.isHumanRule({ type: 'n-total-quota', variant: 'capacity', clues: [] }), false);
console.log('PASS: opaque total/network removed from both human search paths and renderers; replay and simple proofs preserved');
