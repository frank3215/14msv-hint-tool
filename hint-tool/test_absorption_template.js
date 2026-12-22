'use strict';
const assert = require('node:assert/strict');
const A = require('./proof_algebra_view');
const name = cells => cells.map(c => String.fromCharCode(65 + c)).join('、');
const sum = cells => cells.map(c => String.fromCharCode(65 + c)).join(' + ');
// Multiple regions bypass the specialised single-region explanation.
const info = { source: { cells: [0, 1, 2, 3, 4, 5, 6], value: 4 },
  groups: [{ group: [6] }, { group: [1, 2] }], edges: [{ cells: [0, 1, 9] }],
  cliques: [[4, 5]], regions: [{ cells: [0, 1, 2, 3], cap: 2, seed: { kind: 'triple', cells: [0, 2, 3] },
    trace: [{ pivot: 1, blocked: [0, 2], rest: [3], cap: 2 }] }], capacity: 3 };
const text = A.describeTripleClique(info, '线索扣去已知雷', name, '\n', sum, true);
assert.match(text, /A \+ B ≤ 1/);
assert.match(text, /G = 0；B \+ C ≤ 1/);
assert.match(text, /临时计算条件，不是已知落子/);
assert.match(text, /A 由图中三连线及已知雷排空；C 由 B \+ C ≤ 1 的临时条件排空/);
assert.match(text, /A \+ C \+ D ≤ 2（仅由图中三连线的无三连约束）/);
assert.match(text, /1 \+ 1 = 2 ≤ 2/);
assert.match(text, /B = 0 时，A \+ C \+ D \+ B = A \+ C \+ D ≤ 2/);
assert(!/它|自身|总数/.test(text));
assert.match(text, /总容量 ≤ 1 \+ 2 = 3/);
assert.match(text, /至少一个候选组全雷/);
// Sequential absorption names the updated region and recomputes each step's room.
const sequential = { ...info, cliques: [], capacity: 2,
  edges: [...info.edges, { cells: [0, 4, 10] }, { cells: [1, 4, 11] }, { cells: [2, 4, 12] }],
  regions: [{ ...info.regions[0], cells: [0, 1, 2, 3, 4], trace: [...info.regions[0].trace,
    { pivot: 4, blocked: [0, 1, 2], rest: [3], cap: 2 }] }] };
const later = A.describeTripleClique(sequential, '线索扣去已知雷', name, '\n', sum);
assert.match(later, /加入 E/);
assert.match(later, /A \+ C \+ D \+ B \+ E ≤ 2/);
assert.equal((later.match(/= 0 时/g) || []).length, 2);
console.log('PASS: 通用模板明确已有约束、临时条件、逐次吸收、剩余容量与最终覆盖');
