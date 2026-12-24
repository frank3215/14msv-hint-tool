'use strict';
/*
 * Sample-only helpers for the w6-11400-r2 W enumeration view.
 *
 * The production adapter lives in ../proof_wall_enumeration_view.js. This
 * file only delegates and provides an independent mask oracle for assertions.
 */
const E = require('../engine');
const View = require('../proof_wall_enumeration_view');

function render(proof, before, step, options = {}) {
  return View.render(proof, before, step, { first: 1, ...options });
}

function relation(proof, before, target, step) {
  return View.inspect(proof, before, step, target);
}

// Independent all-mask oracle: check every 8-bit ring assignment directly
// against the one authorized clue value and the current known safe/flag facts.
// It deliberately does not call E.wallDomain or Core.wallLocal.
function independentMasks(N, before, clue) {
  const ring = E.wallRing(N, N, clue.cell);
  const result = [];
  for (let mask = 0; mask < 256; mask++) {
    let compatible = true;
    ring.forEach((cell, index) => {
      const bit = Boolean(mask & (1 << index));
      if (cell < 0) {
        if (bit) compatible = false;
      } else if ((before[cell] === 0 && bit) || (before[cell] === 1 && !bit)) {
        compatible = false;
      }
    });
    if (!compatible) continue;
    const board = Array(N * N).fill(0);
    ring.forEach((cell, index) => {
      if (cell >= 0 && Boolean(mask & (1 << index))) board[cell] = 1;
    });
    if (E.checkConstraint(
      { kind: 'clue', cell: clue.cell, value: clue.value, wall: true },
      board, N)) result.push(mask);
  }
  return result;
}

function plain(value) {
  return String(value).replace(/<[^>]*>/g, '');
}

module.exports = {
  View,
  MAX_LAYOUTS: View.MAX_LAYOUTS,
  PAIR_BUDGET: View.PAIR_BUDGET,
  render,
  relation,
  independentMasks,
  plain,
};
