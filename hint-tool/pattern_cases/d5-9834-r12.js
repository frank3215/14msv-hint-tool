'use strict';

const assert = require('node:assert/strict');
const P = require('../prover');
const Cert = require('../proof_certificate');

// D5-9834-r12 的研究样例。默认生产入口优先；atomicOnly 只用于排查。
// 盘面其余数字格只代表已知安全格，证据中只放 clue 2=3 和 [D]。
function find(ctx, st, target) {
  const input = {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence: [
      ...ctx.clues.map(({ cell, value }) => ({ kind: 'clue', cell, value })),
      { kind: 'domino' },
    ],
  };
  const result = P.proveHint(input);
  assert(result.ok, result.error);

  const proof = result.proof;
  assert.equal(proof.version, 1);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.total, null, '不得读取总雷数');
  assert.deepEqual(proof.clues, [{ cell: 2, value: 3 }], '不得引入其他数字线索');
  assert.deepEqual(proof.facts, Array.from(st));

  const checked = P.verifyProof(JSON.parse(JSON.stringify(proof)));
  assert(checked.ok, checked.errors.join('；'));
  assert.equal(checked.trace.assumptions.length, 0);

  const used = Cert.directGoalSteps(checked.trace, target);
  assert.equal(used.length, 1);
  const step = used[0].step;
  assert.equal(step.kind, 'derive');
  assert.equal(step.rule.type, 'domino-unique-exit-mine');
  assert.deepEqual(step.rule.clue, { cell: 2, value: 3 });
  assert.equal(step.rule.x, 3);
  assert.equal(step.rule.partner, 8);
  assert.deepEqual(step.rule.U, [3, 7, 8]);
  assert.equal(step.rule.need, 2);
  assert.deepEqual(step.conclusions, [{ cell: 8, val: 1 }]);

  console.log('PASS D5-9834-r12 默认生产入口自行生成单步直证 domino-unique-exit-mine');
  return proof.root;
}

module.exports = {
  source: {
    rank: 1,
    note: '467f3390d7b5ec8e.json：target=8 雷，最小证据只有 clue 2=3 与 [D]',
  },
  board: {
    rows: [
      'FF3.?',
      '23..?',
      '02.4.',
      '??F..',
      '.....',
    ],
    domino: true,
    clues: [{ cell: 2, value: 3 }],
    target: { cell: 8, value: 1 },
  },
  find,
  uses: ['domino-unique-exit-mine'],
};
