'use strict';

// Regression for a real N hint whose exact-difference premises reached the
// count-only renderer, and whose merged card produced a false colorEntry.
const assert = require('node:assert/strict');
const P = require('./prover');

const inputs = [
  {
    N: 6,
    rows: ['00...1', '00...1', '....11', '10....', '...1..', '..1...'],
    cancellation: true,
    coloring: 'checker',
    target: { cell: 14, value: 0 },
    evidence: [1, 6, 7].map(cell => ({
      kind: 'clue', cell, value: 0, cancellation: true, coloring: 'checker',
    })),
  },
  {
    N: 5,
    rows: ['?0???', '?...0', '?.0.?', '0.?.?', '?????'],
    cancellation: true,
    coloring: 'checker',
    target: { cell: 18, value: 0 },
    evidence: [1, 9, 15, 12].map(cell => ({
      kind: 'clue', cell, value: 0, cancellation: true, coloring: 'checker',
    })),
  },
];

for (const input of inputs) {
  const found = P.proveHint(input);
  assert(found.ok, found.error);
  const proof = found.proof, checked = P.verifyProof(proof);
  assert(checked.ok, checked.errors.join('；'));
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.total, null);
  assert.deepEqual(proof.target, input.target);
  assert.deepEqual(proof.clues.map(({ cell, value }) => ({ cell, value })),
    input.evidence.map(({ cell, value }) => ({ cell, value })));
  assert.deepEqual(checked.trace.assumptions, []);
  const html = P.renderProofHtml(proof);
  assert(html.includes('为空'));
  assert(html.includes('n-zero-pairs'), '两种证书都应走可见的零线索对子图卡');
  const text = P.renderProofText(proof);
  assert(text.includes('为空'));
  assert(!/undefined|NaN/.test(text));
}

console.log('PASS public parity render: two exact-evidence N inputs, public replay, HTML/text, merged cards; readability is reviewed separately');
