'use strict';

const assert = require('node:assert/strict');
const P = require('../prover.js');
const Cert = require('../proof_certificate.js');

const ROWS = ['FF3..', 'FF...', '3....', '...F.', '.....'];
const TOTAL = 8;
const TARGET = { cell: 24, value: 0 };
const CLUES = [{ cell: 2, value: 3 }, { cell: 10, value: 3 }];

function inputFor(clues) {
  return {
    N: ROWS.length,
    rows: ROWS.slice(),
    target: { ...TARGET },
    evidence: [
      ...clues.map(({ cell, value }) => ({ kind: 'clue', cell, value })),
      { kind: 'conn' },
      { kind: 'total', value: TOTAL },
    ],
    conn: true,
    total: TOTAL,
  };
}

function find(ctx) {
  const input = inputFor(ctx.clues);
  const result = P.proveHint(structuredClone(input));
  assert(result.ok, result.error);
  assert.equal(result.proof.mode, 'direct');
  const checked = P.verifyProof(JSON.parse(JSON.stringify(result.proof)));
  assert(checked.ok, checked.errors.join('；'));
  const used = Cert.directGoalSteps(checked.trace, input.target);
  const clueSources = used.filter(entry => entry.step.kind === 'bound' &&
    entry.step.rule?.type === 'source' &&
    entry.step.rule.from?.some(ref => ref.kind === 'clue'));
  assert.deepEqual(
    clueSources.map(entry => entry.step.rule.from[0].cell).sort((a, b) => a - b),
    [2, 10],
    '两条线索必须共同进入目标依赖链'
  );
  const combinedRemainder = used.find(entry => entry.step.kind === 'bound' &&
    entry.step.rule?.type === 'remainder' &&
    entry.step.rule.from.some(ref => ref.kind === 'bound'));
  assert(combinedRemainder, '目标推导必须使用整组与两条线索的余量');
  const premises = combinedRemainder.step.rule.from;
  assert.equal(premises[0].kind, 'bound');
  assert.equal(premises.slice(1).filter(ref => ref.kind === 'bound').length, 2);
  const separator = used.find(entry => entry.step.op === 'count.conn-separator');
  assert(separator);
  assert(separator.step.premises.every(ref => ref.kind === 'flag'),
    '连接两面已知旗，不再用大计数组作端点');

  for (const omitted of CLUES) {
    const reduced = inputFor(CLUES.filter(clue => clue.cell !== omitted.cell));
    const rejected = P.proveHint(reduced);
    assert.equal(rejected.ok, false, `移除线索 ${omitted.cell} 后目标不应仍可推出`);
  }

  const text = P.renderProofText(result.proof, input);
  assert.doesNotMatch(text, /\b[A-Z](?: \+ [A-Z]){2,}/);
  assert.match(text, /线索 ①/);
  assert.match(text, /线索 ②/);
  assert.match(text, /空/);
  return result.proof.root;
}

module.exports = {
  board: {
    rows: ROWS.slice(),
    conn: true,
    clues: CLUES.slice(),
    total: TOTAL,
    target: { ...TARGET },
  },
  find,
  uses: ['source', 'count.conn-separator', 'remainder'],
  maxSteps: 6,
};
