'use strict';
const assert = require('node:assert/strict');
const H = require('./m5-weighted-difference-readable-support');

// Compared with the 5x5 original, the high exclusive group becomes two cells
// with weights 2 and 1, while the low exclusive group and common region stay
// nonempty. This is a different board size, location and weighted geometry.
const board = {
  rows: [
    '?..???',
    '??4.??',
    '??.1.?',
    '??????',
    '??????',
    '??????',
  ],
  multi: true,
  clues: [{ cell: 8, value: 4 }, { cell: 15, value: 1 }],
  target: { cell: 2, value: 1 },
};

function checkPromoted() {
  const found = H.findProduction(board);
  const { proof, step } = found;
  assert.deepEqual(step.rule, { type: 'weighted-balance', clue: 8, minus: 15, subtract: [] });
  assert.deepEqual(step.count, { cells: [1, 2], value: 3 });
  assert.deepEqual(step.conclusions, [{ cell: 1, val: 1 }, { cell: 2, val: 1 }]);

  const analysis = H.Difference.inspect(proof, proof.facts, step);
  assert(analysis, '改变独有格长度和染色权重后仍须命中');
  assert.equal(analysis.high.need, 4);
  assert.equal(analysis.low.need, 1);
  assert.deepEqual(analysis.shared, [9, 14]);
  assert.deepEqual(analysis.highOnly, [1, 2]);
  assert.deepEqual(analysis.highOnlyWeights, [
    { cell: 1, weight: 2 },
    { cell: 2, weight: 1 },
  ]);
  assert.deepEqual(analysis.lowOnly, [16]);
  assert.deepEqual(analysis.lowOnlyWeights, [{ cell: 16, weight: 1 }]);
  assert.equal(analysis.difference, 3);
  assert.equal(analysis.maxHigh, 3);
  assert.deepEqual(analysis.forced, [
    { cell: 1, val: 1, side: 'high', weight: 2 },
    { cell: 2, val: 1, side: 'high', weight: 1 },
    { cell: 16, val: 0, side: 'low', weight: 1 },
  ]);

  const { shown, card } = H.renderChecked(found);
  H.assertPlain(shown.text);
  assert.equal(card.title.replace(/<[^>]*>/g, ''), '蓝区全是雷');
  assert.match(shown.text, /眼前没有旗，未知邻格还要计 4/);
  assert.match(shown.text, /眼前没有旗，未知邻格还要计 1/);
  assert.match(shown.text, /共同看到的未知格条纹区/);
  assert.match(shown.text, /前者多要 3/);
  assert.match(shown.text, /蓝区全部放雷也只计 3/);
  assert.match(shown.text, /蓝区必须全放雷，A必须为空/);
  assert.match(shown.text, /所以蓝区全是雷/);
  assert.equal(card.after[1], 1);
  assert.equal(card.after[2], 1);
  assert.equal(card.after[16], -1, '低侧结论只能从 before 核对，不能随本卡提前写入');
  assert(card.references.groups.some(group => JSON.stringify(group) === '[1,2]'));
  assert(card.references.groups.some(group => JSON.stringify(group) === '[9,14]'));
  assert.match(shown.html, /wr-blue/);
  assert(card.references.singles.includes(16));

  const safe = H.findProduction(board, { cell: 16, value: 0 });
  assert.deepEqual(safe.step.count, { cells: [16], value: 0 });
  assert.deepEqual(safe.step.conclusions, [{ cell: 16, val: 0 }]);
  const safeAnalysis = H.Difference.inspect(safe.proof, safe.proof.facts, safe.step);
  assert.deepEqual(safeAnalysis.forced, analysis.forced);
  const safeShown = H.renderChecked(safe);
  H.assertPlain(safeShown.shown.text);
  assert.match(safeShown.card.title.replace(/<[^>]*>/g, ''), /绿框 A为空/);
  assert.equal(safeShown.card.after[16], 0);
  assert.equal(safeShown.card.after[1], -1);

  // A public-verifiable subset still checks each declared cell independently.
  const subsetStep = structuredClone(step);
  subsetStep.count = { cells: [2], value: 1 };
  subsetStep.conclusions = [{ cell: 2, val: 1 }];
  const subsetProof = {
    ...proof,
    root: { assume: null, direct: true, steps: [subsetStep] },
  };
  assert(H.P.verifyProof(subsetProof).ok, '子集结论必须仍由公共校验器接受');
  const subset = H.Difference.inspect(subsetProof, subsetProof.facts, subsetStep);
  assert(subset, '逐条独立核对，不要求同一步先写入其余格');
  assert.deepEqual(subset.conclusions, [
    { cell: 2, val: 1, side: 'high', weight: 1 },
  ]);
  assert.deepEqual(subset.forced, analysis.forced);

  // Removing the weight-2 cell from the high exclusive group changes the
  // equality condition, so the same production entry must no longer prove
  // the target from the two minimal clues.
  const changedWeight = structuredClone(board);
  changedWeight.rows[0] = '??.???';
  const noLongerProved = H.P.proveHint(H.request(changedWeight), { alternatives: true });
  assert.equal(noLongerProved.ok, false,
    '去掉高侧独有的染色格后，生产入口必须不再沿用这条结论');

  H.assertNotGeneralWeighted();
  H.assertCatalogIsolation(found);
  H.assertRejectsMutations(found, 9);
  return found;
}

function find() {
  return checkPromoted().proof.root;
}

module.exports = {
  board,
  find,
  uses: ['weighted-balance'],
  maxSteps: 1,
  reject: {
    op: 'weighted-balance',
    change: candidate => {
      candidate.clues[1].value = 2;
      candidate.rows[2] = '??.2.?';
    },
  },
};
