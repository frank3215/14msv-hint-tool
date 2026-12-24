'use strict';
const assert = require('node:assert/strict');
const E = require('../engine');
const Core = require('../proof_core');
const original = require('./q5-disjoint-lower-fill');

const board = {
  rows: ['..F..', '35F53', 'FF.FF', '..F53', '13FF1'],
  quad: true, total: 12, clues: [],
  target: { cell: 12, value: 0 },
  expectedGroups: [[0, 1], [3, 4], [15, 16]],
};

function find(ctx, st, target) {
  const groups = ctx.expectedGroups;
  const blocks = E.quadBlocks(ctx.N);
  const flags = Array.from(st).flatMap((v, c) => v === 1 ? [c] : []);
  assert.equal(flags.length, 9);
  assert.equal(Array.from(st).filter(v => v === -1).length, 7);

  // Validate an actual game board, separately from proof evidence. Only
  // flags, the square rule and total reach the production proof input.
  const legal = new Set([...flags, 1, 3, 16]);
  const adj = Core.buildAdj(ctx.N);
  assert.equal(legal.size, ctx.total);
  assert(blocks.every(cells => cells.some(c => legal.has(c))));
  for (const [c, ch] of [...ctx.rows.join('')].entries())
    if (/\d/.test(ch)) assert.equal(adj[c].filter(n => legal.has(n)).length, Number(ch));

  // Any two lower groups allow a target mine. Each witness satisfies all
  // known cell states, total, and every square except the omitted source.
  // No further proof search is needed to show that all three are necessary.
  for (let omit = 0; omit < groups.length; omit++) {
    const mines = new Set([...flags, target.cell,
      ...groups.flatMap((cells, i) => i === omit ? [] : [cells[0]])]);
    assert.equal(mines.size, ctx.total);
    assert(mines.has(target.cell));
    assert(Array.from(st).every((v, c) => v === -1 || Number(mines.has(c)) === v));
    assert(groups.every((cells, i) => cells.some(c => mines.has(c)) === (i !== omit)));
    const violated = blocks.filter(cells => !cells.some(c => mines.has(c)));
    assert.equal(violated.length, 1);
    assert.deepEqual(violated[0].filter(c => st[c] === -1), groups[omit]);
  }
  console.log('PASS 三组均必需；任意两组都有目标为雷的反例');
  return original.find(ctx, st, target);
}

module.exports = { board, find, uses: ['source', 'remainder'] };
