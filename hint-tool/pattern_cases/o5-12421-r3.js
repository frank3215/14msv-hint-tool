'use strict';

const assert = require('node:assert/strict');
const Prover = require('../prover');
const Certificate = require('../proof_certificate');
const CoverView = require('../proof_outside_neighbor_cover_view');
const View = require('../proof_view');

module.exports = {
  id: 'normal:O:5x5/[O]5x5-10-12421@r3',
  board: {
    rows: ['111..', '..1..', '.4...', '.....', '..?..'],
    outside: true,
    clues: [{ cell: 0, value: 1 }],
    target: { cell: 5, value: 1 },
    evidence: [{ kind: 'clue', cell: 0, value: 1 }, { kind: 'outside' }],
  },
  find(ctx, initial, target) {
    const result = Prover.proveHint({
      N: ctx.N, rows: ctx.rows.slice(), target: { ...target },
      evidence: structuredClone(ctx.evidence), outside: true,
    });
    assert(result.ok, result.error);
    const proof = result.proof;
    assert.deepEqual(proof.facts, Array.from(initial));
    assert.deepEqual(proof.clues, ctx.clues);
    assert.equal(proof.total, null);
    assert.equal(proof.mode, 'direct');
    assert.deepEqual(proof.root.steps.map(step => step.op || step.rule.type),
      ['bool.outside-neighbor-cover', 'clue-unit']);
    const checked = Certificate.verifyProof(proof);
    assert(checked.ok, checked.errors.join('；'));
    const writer = View.createProofWriter(proof);
    const card = CoverView.card(proof, checked.trace.steps[0], { writer }).card;
    assert.equal(card.opts.letters.get(target.cell), 'A');
    assert.equal(card.opts.letters.get(6), 'B');
    assert.equal(card.after[target.cell], -1, '中间卡不能提前显示目标雷');
    assert.equal(card.after[6], 0);
    const text = Prover.renderProofText(proof);
    const html = Prover.renderProofHtml(proof);
    assert.match(text, /第 1 步：B为空/);
    assert.match(text, /第 2 步：A是雷/);
    assert.match(text, /此前已推出B为空/);
    assert.match(text, /还需要的这一颗雷只能在A/);
    assert.equal((html.match(/data-proof-number="/g) || []).length, 2);
    return proof.root;
  },
  uses: ['bool.outside-neighbor-cover', 'clue-unit'],
};
