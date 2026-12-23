'use strict';
const assert = require('node:assert/strict');
const { checkConstraint } = require('./engine');
const { simplify } = require('./review_model');

const clue = (cell, value) => ({ kind: 'clue', cell, value });
const total = value => ({ kind: 'total', value });
const range = (start, end) => Array.from({ length: end - start }, (_, i) => start + i);
const cases = [
  {
    grid: ['F2..', '?2F.', '....', 'F..3'], target: 2, evidence: [clue(5, 2)],
    rect: { top: 0, left: 0, bottom: 3, right: 3 }, kept: [0, 6], result: 0,
  },
  {
    // The clue and target alone fit in a 2×3 rectangle. The [Q] block
    // needed to force the target extends into the third row.
    grid: ['1F..', '.?..', '.??.', '....'], target: 6, evidence: [clue(0, 1), { kind: 'quad' }],
    rect: { top: 0, left: 0, bottom: 3, right: 3 }, kept: [5, 9, 10], result: 1,
  },
  {
    grid: ['3?.', '?.F', '...'], target: 4, evidence: [{ kind: 'quad' }],
    rect: { top: 0, left: 0, bottom: 2, right: 2 }, kept: [0, 1, 3], result: 1,
  },
  {
    // Cropping irrelevant rows redraws the compact board as adjacent; the
    // simplified board itself must still force the target.
    grid: ['F?F', '...', '???'], target: 4, evidence: [{ kind: 'conn' }],
    axes: [[0, 1], [0, 1, 2]], kept: [0, 1, 2], result: 1,
  },
  {
    // Deleting the interior row and the extra columns closes gaps on the
    // compact board; keep only the clue/flag/fact substructure it needs.
    grid: ['F?..', '.?..', '....', 'F...'], target: 4, evidence: [{ kind: 'conn' }],
    axes: [[0, 1, 3], [0]], kept: [0, 12], result: 1,
  },
  {
    grid: ['F..F', '??..', '....', '....'], target: 1, evidence: [{ kind: 'conn' }],
    axes: [[0], [0, 1, 3]], kept: [0, 3], result: 1,
  },
  {
    // Target alone remains visible; the exterior facts only enter the mine range.
    grid: ['F..', '.?F', '...'], target: 1, evidence: [total(2)],
    axes: [[0], [1]], kept: [], result: 0,
  },
  {
    grid: ['??.', '??.', '???'], target: 2, evidence: [total(2)],
    axes: [[0], [2]], kept: [], result: 1,
  },
  {
    // Two adjacent [Q] blocks must share the single mine allowed inside.
    grid: ['.?.', '...', '.F.'], target: 4, evidence: [total(2), { kind: 'quad' }],
    axes: [[0, 1], [0, 1, 2]], kept: [1], result: 1,
  },
  {
    // All four [Q] blocks are needed to determine the only mine.
    grid: ['...', '...', '...'], target: 4, evidence: [total(1), { kind: 'quad' }],
    axes: [[0, 1, 2], [0, 1, 2]], kept: [], result: 1,
  },
  {
    // Outside safe cells may still matter in the proof on the original graph.
    grid: ['F.F', '.?.', '...'], target: 1, evidence: [total(3), { kind: 'conn' }],
    axes: [[0], [0, 1, 2]], kept: [0, 2], result: 1,
  },
  {
    // The crop flips checkerboard parity. The single mine can meet clue 2
    // only on a cell that was shaded in the original board.
    grid: ['..2?', '..?.', '....', '....'], target: 1, multi: true, evidence: [clue(2, 2), total(1)],
    axes: [[0, 1], [1, 2, 3]], kept: [3, 6], result: 1,
  },
];

// Independent exhaustive oracle for these small boards, with neither CNF nor proof search.
function outcomes(facts, n, evidence, target, check = checkConstraint) {
  const results = new Set();
  const board = facts.map(ch => ch === '.' ? -1 : Number(ch === 'F'));
  function enumerate(i) {
    while (i < board.length && board[i] !== -1) i++;
    if (i === board.length) {
      if (evidence.every(e => check(e, board, n))) results.add(board[target]);
      return;
    }
    board[i] = 0;
    enumerate(i + 1);
    if (results.size < 2) {
      board[i] = 1;
      enumerate(i + 1);
    }
    board[i] = -1;
  }
  enumerate(0);
  return results;
}

function connected(board, width) {
  const mines = board.flatMap((value, i) => value ? [i] : []);
  if (!mines.length) return true;
  const reached = new Set([mines[0]]);
  for (const a of reached) for (const b of mines) {
    if (Math.abs(a % width - b % width) <= 1 &&
        Math.abs(Math.floor(a / width) - Math.floor(b / width)) <= 1) reached.add(b);
  }
  return reached.size === mines.length;
}

for (const p of cases) {
  const { steps } = simplify(p);
  const n = p.grid.length, facts = [...p.grid.join('')];
  let rows = range(0, n), cols = range(0, n);
  const totalMines = p.evidence.find(e => e.kind === 'total')?.value;
  const fullOutcomes = cells => outcomes(cells, n, p.evidence, p.target,
    (e, b) => checkConstraint({ ...e, multi: p.multi }, b, n));
  const compactOutcomes = (cells, step) => {
    const active = rows.flatMap(r => cols.map(c => r * n + c));
    const outside = cells.filter((_, i) => !active.includes(i));
    const flags = outside.filter(c => c === 'F').length;
    const unknown = outside.filter(c => c === '.').length;
    const min = Math.max(0, totalMines - flags - unknown), max = Math.min(active.length, totalMines - flags);
    if (totalMines != null && outside.length && step) {
      assert.deepEqual(step.mineRange, { min, max, flags, safe: outside.length - flags - unknown, unknown });
    }
    return outcomes(active.map(i => cells[i]), cols.length, p.evidence, active.indexOf(p.target),
      (e, board, width) => {
        if (e.kind === 'conn') return connected(board, width);
        if (e.kind === 'total') {
          const count = board.reduce((s, cell) => s + cell, 0);
          return count >= min && count <= max;
        }
        if (e.kind === 'quad') {
          return board.every((v, i) => i % width === width - 1 || i + width >= board.length ||
            v || board[i + 1] || board[i + width] || board[i + width + 1]);
        }
        const c = active.indexOf(e.cell);
        return board.reduce((sum, v, i) => {
          if (i === c || Math.abs(i % width - c % width) > 1 ||
              Math.abs(Math.floor(i / width) - Math.floor(c / width)) > 1) return sum;
          const original = active[i];
          const shaded = p.multi && (Math.floor(original / n) + original % n) % 2;
          return sum + v * (shaded ? 2 : 1);
        }, 0) === e.value;
      });
  };
  const expected = new Set([p.result]);
  assert.deepEqual(fullOutcomes(facts), expected);
  const pins = p.evidence.map(e => e.cell);
  for (const step of steps) {
    if (step.kind === 'fact') {
      assert(!pins.includes(step.cell) && facts[step.cell] !== '.');
      facts[step.cell] = '.';
    } else {
      if (step.kind === 'crop') { rows = step.rows; cols = step.cols; }
      if (step.kind === 'row') rows = rows.filter(r => r !== step.line);
      if (step.kind === 'col') cols = cols.filter(c => c !== step.line);
    }
    // Proof replay keeps facts hidden inside removed rows/columns; the compact
    // board shown to the reader uses only the cells that remain visible.
    assert.deepEqual(fullOutcomes(facts), expected);
    assert.deepEqual(compactOutcomes(facts, step), expected);
  }
  assert.deepEqual([rows, cols], p.axes || [range(p.rect.top, p.rect.bottom), range(p.rect.left, p.rect.right)]);
  // Only facts that remain visible are cell-level information of the reduced
  // board; facts hidden in removed lines are summarized by the mine range.
  const kept = facts.flatMap((ch, i) => ch !== '.' && !pins.includes(i) &&
    rows.includes(Math.floor(i / n)) && cols.includes(i % n) ? [i] : []);
  assert.deepEqual(kept, p.kept);
  for (const cell of kept) {
    const less = facts.slice();
    less[cell] = '.';
    assert(fullOutcomes(less).size === 2 || compactOutcomes(less).size === 2);
  }
}

assert.throws(() => simplify({ grid: ['0F', '..'], target: 2, evidence: [clue(0, 0)] }), /矛盾/);
assert.throws(() => simplify({ grid: ['1.', '..'], target: 2, evidence: [clue(0, 1)] }), /不能唯一确定/);
console.log('PASS: 逐步穷举核对裁剪、盘内雷数上下界、[C]/[Q]/[M] 交互及剩余事实的不可删性');
