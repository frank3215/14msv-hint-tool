'use strict';

const assert = require('node:assert/strict');
const P = require('../prover.js');
const Cert = require('../proof_certificate.js');

function find(ctx, st, target) {
  const evidence = [
    ...ctx.clues.map(({ cell, value }) => ({ kind: 'clue', cell, value })),
    ...(ctx.conn ? [{ kind: 'conn' }] : []),
    ...(Number.isInteger(ctx.total) ? [{ kind: 'total', value: ctx.total }] : []),
  ];
  const input = {
    N: ctx.N, rows: ctx.rows.slice(), target: { ...target }, evidence,
    conn: ctx.conn === true, total: ctx.total,
  };
  const result = P.proveHint(structuredClone(input));
  assert(result.ok, result.error);
  assert.equal(result.proof.mode, 'direct');
  assert.deepEqual(result.proof.clues, [{ cell: 54, value: 4 }]);
  assert.equal(result.proof.total, 26);
  const checked = P.verifyProof(JSON.parse(JSON.stringify(result.proof)));
  assert(checked.ok, checked.errors.join('；'));
  assert.equal(checked.trace.assumptions.length, 0);
  const used = Cert.directGoalSteps(checked.trace, input.target);
  const separator = used.find(entry => entry.step.op === 'count.conn-separator');
  assert(separator);
  assert(separator.step.premises.every(ref => ref.kind === 'flag'),
    '连接两面已知旗，不再用大计数组作端点');
  assert(used.some(entry => entry.step.kind === 'bound' &&
    entry.step.rule?.type === 'remainder'));
  const text = P.renderProofText(result.proof, input);
  assert.doesNotMatch(text, /\b[A-Z](?: \+ [A-Z]){2,}/);
  assert.match(text, /恰有 4 颗雷/);
  assert.match(text, /至少/);
  assert.match(text, /为空/);
  return result.proof.root;
}

module.exports = {
  board: {
    rows: [
      'F?FF??F1',
      '2F??FF3?',
      '113F423F',
      '1?3F3??F',
      '?F54F2..',
      '?FFF54..',
      'F4?FFF4.',
      '2F3F....',
    ],
    conn: true,
    clues: [{ cell: 54, value: 4 }],
    total: 26,
    target: { cell: 60, value: 0 },
  },
  find,
  uses: ['source', 'count.conn-separator', 'remainder'],
  maxSteps: 6,
};
