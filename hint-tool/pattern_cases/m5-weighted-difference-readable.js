'use strict';
const assert = require('node:assert/strict');
const H = require('./m5-weighted-difference-readable-support');

const board = {
  rows: ['.4...', '1.F..', '.3...', '3.5..', '.....'],
  multi: true,
  clues: [{ cell: 1, value: 4 }, { cell: 5, value: 1 }],
  target: { cell: 2, value: 1 },
};

function checkOriginal() {
  const found = H.findProduction(board);
  const { proof, step } = found;
  assert.deepEqual(step.rule, { type: 'weighted-balance', clue: 1, minus: 5, subtract: [] });
  assert.deepEqual(step.count, { cells: [2], value: 1 });
  assert.deepEqual(step.conclusions, [{ cell: 2, val: 1 }]);

  const before = proof.facts.slice(), saved = before.slice();
  const analysis = H.Difference.inspect(proof, before, step);
  assert(analysis, '原盘必须命中独立检查器');
  assert.deepEqual(before, saved, 'inspect 不得修改 before');
  assert.deepEqual(analysis.high.knownMines, [7]);
  assert.equal(analysis.high.knownPoints, 2);
  assert.equal(analysis.high.need, 2);
  assert.equal(analysis.low.need, 1);
  assert.deepEqual(analysis.shared, [0, 6]);
  assert.deepEqual(analysis.sharedWeights, [
    { cell: 0, high: 1, low: 1 },
    { cell: 6, high: 1, low: 1 },
  ]);
  assert.deepEqual(analysis.highOnly, [2]);
  assert.deepEqual(analysis.highOnlyWeights, [{ cell: 2, weight: 1 }]);
  assert.deepEqual(analysis.lowOnly, [10]);
  assert.deepEqual(analysis.lowOnlyWeights, [{ cell: 10, weight: 1 }]);
  assert.equal(analysis.difference, 1);
  assert.equal(analysis.maxHigh, 1);
  assert.deepEqual(analysis.forced, [
    { cell: 2, val: 1, side: 'high', weight: 1 },
    { cell: 10, val: 0, side: 'low', weight: 1 },
  ]);
  assert.deepEqual(analysis.conclusions, [
    { cell: 2, val: 1, side: 'high', weight: 1 },
  ]);

  const { shown, card } = H.renderChecked(found);
  H.assertPlain(shown.text);
  assert.equal(card.title.replace(/<[^>]*>/g, ''), '绿框 A是雷');
  assert.match(shown.text, /染色格里的雷在线索中计 2，其余格有雷计 1/);
  assert.match(shown.text, /眼前已有染色旗B（计 2），未知邻格还要计 2/);
  assert.match(shown.text, /共同看到的未知格条纹区/);
  assert.match(shown.text, /前者多要 1/);
  assert.match(shown.text, /只计 1，这是它最多能计的雷数/);
  assert.match(shown.text, /A必须是雷，C必须为空/);
  assert.match(shown.text, /所以绿框 A是雷/);
  assert.equal(card.after[2], 1);
  assert.equal(card.after[10], -1, '不得把本步未声明的另一侧提前写入盘面');
  assert.deepEqual(card.references.clues, [1, 5]);
  assert.deepEqual(card.references.groups, [[0, 6]]);

  // 同一盘面、同一证据，生产入口给出另一侧的明确空结论。
  const safe = H.findProduction(board, { cell: 10, value: 0 });
  assert.deepEqual(safe.step.count, { cells: [10], value: 0 });
  assert.deepEqual(safe.step.conclusions, [{ cell: 10, val: 0 }]);
  const safeAnalysis = H.Difference.inspect(safe.proof, safe.proof.facts, safe.step);
  assert.deepEqual(safeAnalysis.forced, analysis.forced, '两侧结论都必须由同一个 before 核对');
  assert.deepEqual(safeAnalysis.conclusions, [
    { cell: 10, val: 0, side: 'low', weight: 1 },
  ]);
  const safeShown = H.renderChecked(safe);
  H.assertPlain(safeShown.shown.text);
  assert.match(safeShown.card.title.replace(/<[^>]*>/g, ''), /绿框 A为空/);
  assert.match(safeShown.shown.text, /绿框 A必须为空。所以绿框 A为空/);
  assert.equal(safeShown.card.after[10], 0);
  assert.equal(safeShown.card.after[2], -1, '本卡只写入自己声明的结论');

  const noFlagBefore = before.slice();
  noFlagBefore[7] = -1;
  const noFlagCtx = {
    ...proof,
    rows: proof.rows.map((row, index) => index === 1 ? '1....' : row),
  };
  const widened = H.Difference.inspect(noFlagCtx, noFlagBefore, step);
  assert(widened, '检查器必须从当前 before 重新分组，不能记死原盘的三格');
  assert.deepEqual(widened.highOnly, [2, 7]);
  assert.deepEqual(widened.highOnlyWeights, [{ cell: 2, weight: 1 }, { cell: 7, weight: 2 }]);
  assert.equal(widened.difference, 3);
  assert.equal(widened.maxHigh, 3);
  assert.deepEqual(widened.conclusions, [{ cell: 2, val: 1, side: 'high', weight: 1 }]);

  const safeVariantBefore = before.slice();
  safeVariantBefore[7] = 0;
  const safeVariantCtx = {
    ...proof,
    rows: proof.rows.map((row, index) => index === 1 ? '1.?..' : row),
  };
  assert.equal(H.Difference.inspect(safeVariantCtx, safeVariantBefore, step), null,
    '把眼前的染色旗改成已知安全格后，高侧剩余格不足，不能沿用比较卡');
  assert.equal(H.Difference.inspect({ ...proof, multi: false }, before, step), null,
    '普通雷不能套用 [M] 加权比较');

  H.assertNotGeneralWeighted();
  H.assertCatalogIsolation(found);
  H.assertRejectsMutations(found, 0);
  return found;
}

function find() {
  return checkOriginal().proof.root;
}

module.exports = {
  board,
  find,
  uses: ['weighted-balance'],
  maxSteps: 1,
  reject: {
    op: 'weighted-balance',
    change: candidate => {
      candidate.clues[0].value = 3;
      candidate.rows[0] = '.3...';
    },
  },
};
