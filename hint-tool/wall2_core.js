/*
 * [P] 墙 2 的独立数学核心。
 *
 * 八个邻位按顺时针排列为左上、上、右上、右、右下、下、左下、左。
 * 读数是这个环上连续雷组的数量：无雷为 0，整环全雷为 1，其余为 1..4。
 * 越界位置恒为空，不产生棋盘变量。
 *
 * 本文件不依赖 engine、proof 或 DOM；只提供环几何、掩码读数、完整盘
 * 读数、局部允许掩码和对应的完整赋值 CNF 编码。
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.HintWall2Core = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  const FIRST_VALUE = 0;
  const LAST_VALUE = 4;
  const UNKNOWN = -1;
  const SAFE = 0;
  const MINE = 1;

  // Clockwise from the upper-left neighbour: NW, N, NE, E, SE, S, SW, W.
  const RING_OFFSETS = Object.freeze([
    Object.freeze([-1, -1]),
    Object.freeze([-1, 0]),
    Object.freeze([-1, 1]),
    Object.freeze([0, 1]),
    Object.freeze([1, 1]),
    Object.freeze([1, 0]),
    Object.freeze([1, -1]),
    Object.freeze([0, -1]),
  ]);

  function requireInteger(value, name) {
    if (typeof value !== 'number' || !Number.isInteger(value))
      throw new TypeError(name + ' must be an integer');
  }

  function requireGridSize(N) {
    requireInteger(N, 'N');
    if (N <= 0) throw new RangeError('N must be a positive integer');
    const n = N * N;
    if (!Number.isSafeInteger(n)) throw new RangeError('N*N must be a safe integer');
    return n;
  }

  function requireCell(N, cell) {
    requireInteger(cell, 'cell');
    if (cell < 0 || cell >= N * N)
      throw new RangeError('cell must be in [0, N*N)');
  }

  function requireMask(mask) {
    requireInteger(mask, 'mask');
    if (mask < 0 || mask > 255)
      throw new RangeError('mask must be in [0, 255]');
  }

  function requireValue(value) {
    requireInteger(value, 'value');
    if (value < FIRST_VALUE || value > LAST_VALUE)
      throw new RangeError('value must be an integer in [0, 4]');
  }

  function isSizedArray(value) {
    return Array.isArray(value) || ArrayBuffer.isView(value);
  }

  function requireBoard(board, n) {
    if (!isSizedArray(board))
      throw new TypeError('board must be an array or typed array');
    if (board.length !== n)
      throw new RangeError('board must have length N*N (' + n + ')');
    for (let i = 0; i < n; i++) {
      const cell = board[i];
      if (cell !== false && cell !== true && cell !== 0 && cell !== 1)
        throw new RangeError('board[' + i + '] must be boolean or 0/1');
    }
  }

  function requireState(st, n) {
    if (!isSizedArray(st))
      throw new TypeError('st must be an array or typed array');
    if (st.length !== n)
      throw new RangeError('st must have length N*N (' + n + ')');
    for (let i = 0; i < n; i++) {
      const value = st[i];
      if (value !== UNKNOWN && value !== SAFE && value !== MINE)
        throw new RangeError('st[' + i + '] must be -1, 0, or 1');
    }
  }

  function buildRing(N, cell) {
    const r = Math.floor(cell / N);
    const c = cell % N;
    const out = new Array(8);
    for (let k = 0; k < 8; k++) {
      const rr = r + RING_OFFSETS[k][0];
      const cc = c + RING_OFFSETS[k][1];
      out[k] = rr < 0 || rr >= N || cc < 0 || cc >= N ? -1 : rr * N + cc;
    }
    return out;
  }

  function rawValueOfMask(mask) {
    if (mask === 0) return 0;
    if (mask === 255) return 1;
    let runs = 0;
    for (let k = 0; k < 8; k++) {
      const mine = (mask >> k) & 1;
      const previous = (mask >> ((k + 7) & 7)) & 1;
      if (mine && !previous) runs++;
    }
    return runs;
  }

  const VALUE_BY_MASK = Object.freeze(
    Array.from({ length: 256 }, (_, mask) => rawValueOfMask(mask))
  );
  const MASKS_BY_VALUE = Object.freeze(
    Array.from({ length: LAST_VALUE + 1 }, (_, value) =>
      Object.freeze(
        VALUE_BY_MASK.reduce((masks, current, mask) => {
          if (current === value) masks.push(mask);
          return masks;
        }, [])
      )
    )
  );

  /*
   * Return the eight clockwise neighbour indices. Missing positions are -1
   * so a caller never mistakes an off-board position for cell 0.
   */
  function ring(N, cell) {
    requireGridSize(N);
    requireCell(N, cell);
    return buildRing(N, cell);
  }

  /*
   * Read a 0..255 ring bitmask. Bit k is 1 exactly when ring slot k is a
   * mine. The cycle wraps between k=7 and k=0.
   */
  function valueOfMask(mask) {
    requireMask(mask);
    return VALUE_BY_MASK[mask];
  }

  /*
   * Compute the reading from a complete truth board (boolean or 0/1).
   * The centre cell is not part of the ring. A caller representing a P clue
   * must also keep that clue cell safe in its board facts.
   */
  function clue(board, N, cell) {
    const n = requireGridSize(N);
    requireCell(N, cell);
    requireBoard(board, n);
    const ringCells = buildRing(N, cell);
    let mask = 0;
    for (let k = 0; k < 8; k++) {
      const index = ringCells[k];
      if (index >= 0 && (board[index] === 1 || board[index] === true))
        mask |= 1 << k;
    }
    return VALUE_BY_MASK[mask];
  }

  /*
   * Return all ascending 8-bit masks whose P reading is value and which:
   * - keep every off-board ring slot at 0;
   * - set every known-mine ring cell (st[cell] === 1) to 1;
   * - clear every known-safe ring cell (st[cell] === 0) to 0.
   *
   * st[cell] === -1 is an unknown board cell ('.'). st[cell] === 0 is a
   * known safe cell, including a revealed clue or a '?' cell. The ring
   * never contains the centre clue cell itself.
   */
  function domain(N, cell, value, st) {
    const n = requireGridSize(N);
    requireCell(N, cell);
    requireValue(value);
    requireState(st, n);

    const ringCells = buildRing(N, cell);
    let present = 0;
    let mines = 0;
    let safe = 0;
    for (let k = 0; k < 8; k++) {
      const index = ringCells[k];
      if (index < 0) continue;
      const bit = 1 << k;
      present |= bit;
      if (st[index] === MINE) mines |= bit;
      else if (st[index] === SAFE) safe |= bit;
    }

    const offBoard = 255 ^ present;
    return MASKS_BY_VALUE[value].filter(mask =>
      (mask & offBoard) === 0 &&
      (mask & mines) === mines &&
      (mask & safe) === 0
    );
  }

  /*
   * Add CNF clauses for one P clue. For every complete assignment to the
   * in-board ring cells whose reading differs from value, add the clause
   * that forbids exactly that assignment. Literals use the engine.js
   * convention: +(cell+1) is the mine literal, -(cell+1) the safe literal.
   *
   * Off-board slots are constant empty. They neither create a variable nor
   * contribute a repeated boundary literal. Each in-board assignment appears
   * once, and this function only reads its own clue arguments.
   */
  function addClue(cls, N, cell, value) {
    if (!Array.isArray(cls)) throw new TypeError('cls must be an array');
    const n = requireGridSize(N);
    requireCell(N, cell);
    requireValue(value);

    const ringCells = buildRing(N, cell);
    let present = 0;
    for (let k = 0; k < 8; k++) {
      if (ringCells[k] >= 0) present |= 1 << k;
    }

    // Enumerating submasks of present visits each in-board assignment once;
    // every off-board bit remains fixed at zero and never becomes a literal.
    for (let mask = present; ; mask = (mask - 1) & present) {
      if (VALUE_BY_MASK[mask] !== value) {
        const clause = [];
        for (let k = 0; k < 8; k++) {
          const index = ringCells[k];
          if (index < 0) continue;
          clause.push(mask & (1 << k) ? -(index + 1) : index + 1);
        }
        cls.push(clause);
      }
      if (mask === 0) break;
    }
  }

  return {
    ring,
    valueOfMask,
    clue,
    domain,
    addClue,
  };
});
