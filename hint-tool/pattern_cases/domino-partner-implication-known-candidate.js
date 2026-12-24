'use strict';

const assert = require('node:assert/strict');
const Core = require('../proof_core');
const Engine = require('../engine');
const DominoImplication = require('../proof_domino_implication');

// X=4 自己已经正交邻接固定雷 1。若只看未知邻格，7 被固定雷 6 挡掉后
// 会误以为只剩 Y=5；但 1 本身可以是 X 的搭档，所以必须拒绝这条关系。
const rows = ['?F?', '?..', 'F.?'];
const x = 4;
const y = 5;

function verifyBoundary() {
  const N = rows.length;
  const ctx = { N, n: N * N, domino: true };
  const st = Array.from(Core.parseRows(N, rows));
  const raw = Engine.orthNeighbors(N, x).filter(cell => st[cell] === -1).sort((a, b) => a - b);
  const viable = raw.filter(cell => !Engine.orthNeighbors(N, cell).some(other => st[other] === 1));
  assert.deepEqual(raw, [5, 7]);
  assert.deepEqual(viable, [5]);
  assert.equal(DominoImplication.inspect(ctx, st, DominoImplication.proposition(x, y)), null);
  assert.equal(DominoImplication.candidates(ctx, st).some(item =>
    item.when.cell === x && item.then.cell === y), false);
  return true;
}

if (require.main === module) {
  verifyBoundary();
  console.log('PASS X 已邻接固定雷时拒绝伪唯一搭档');
}

module.exports = { rows, x, y, verifyBoundary };
