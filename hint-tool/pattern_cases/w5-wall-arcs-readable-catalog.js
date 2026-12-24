'use strict';
const assert = require('node:assert/strict');
const Sample = require('./w5-wall-arcs-readable'), Wall = require('../proof_wall_readable');

module.exports = {
  board: {
    ...Sample.board,
    clues: [...Sample.board.clues, { cell: 8, value: 13 }],
  },
  find(ctx, initial, target) {
    const r = Sample.check(ctx, initial, target);
    const found = Wall.findPresentation(ctx, initial, target);
    assert(found);
    assert.deepEqual(found.refs, { source: 19, receiver: 18 });
    assert.deepEqual(found.evidence.map(e => e.cell).sort((a,b) => a-b), [18, 19]);
    assert.deepEqual(found.step.rule.cells.slice().sort((a,b) => a-b), [18, 19]);
    assert(!r.shown.cards.some(c => c.references.clues.includes(8)));
    // Explicit references allow inspect and rendering to avoid even fetching
    // another authorized clue's value. The extra clue still keeps its board
    // safe state and its position in the numbered catalog.
    const unrelated = { cell: 8 };
    Object.defineProperty(unrelated, 'value', { get() {
      throw Error('读取了本展示未使用的线索值');
    } });
    const restricted = { ...ctx, clues: [...ctx.clues.slice(0, 2), unrelated],
      evidence: [...ctx.clues.slice(0, 2).map(c => ({ kind: 'clue', ...c })),
        { kind: 'clue', ...unrelated }] };
    assert(Wall.inspect(restricted, initial, found.step, target, found.refs));
    const display = Wall.render(restricted, initial, found.step, { refs: found.refs });
    assert(display);
    assert.deepEqual(display.witness.evidence, found.evidence);
    assert(Wall.findPresentation(restricted, initial, target));
    return r.root;
  },
  uses: ['wall-unit'],
  maxSteps: 1,
};
