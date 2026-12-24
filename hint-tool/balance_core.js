/*
 * [B] balanced rows and columns independent math core.
 *
 * All rows and all columns of the square board must contain the same number
 * k of mines.  k is not supplied by the caller: it ranges over 0..N and is
 * selected inside the CNF.  The ordinary eight-neighbour clue reading is
 * separate from this global constraint.
 *
 * Cell i uses the engine convention: variable i+1 is true exactly when cell
 * i is a mine.  Every auxiliary variable is requested from the supplied
 * newVar allocator.  The one-hot k selector is shared by every row and every
 * column; each row/column has its own prefix-threshold variables.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.HintBalanceCore = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  function requireGridSize(N) {
    if (!Number.isInteger(N) || N < 1)
      throw new RangeError('N must be a positive integer');
    const n = N * N;
    if (!Number.isSafeInteger(n))
      throw new RangeError('N*N must be a safe integer');
    return n;
  }

  function requireBoard(board, n) {
    if (!board || typeof board.length !== 'number')
      throw new TypeError('board must be an array or typed array');
    if (board.length !== n)
      throw new RangeError('board must have length N*N (' + n + ')');
    for (let i = 0; i < n; i++) {
      const value = board[i];
      if (value !== 0 && value !== 1 && value !== false && value !== true)
        throw new RangeError('board[' + i + '] must be boolean or 0/1');
    }
  }

  function matrixCounts(board, N) {
    const n = requireGridSize(N);
    requireBoard(board, n);
    const rows = new Array(N).fill(0);
    const columns = new Array(N).fill(0);
    for (let r = 0; r < N; r++) {
      for (let c = 0; c < N; c++) {
        if (board[r * N + c]) {
          rows[r]++;
          columns[c]++;
        }
      }
    }
    return { rows, columns };
  }

  function rowCounts(board, N) {
    return matrixCounts(board, N).rows;
  }

  function columnCounts(board, N) {
    return matrixCounts(board, N).columns;
  }

  // Return the common count when every row and every column has it, else null.
  function commonCount(board, N) {
    const { rows, columns } = matrixCounts(board, N);
    const value = rows[0];
    for (let i = 1; i < N; i++) {
      if (rows[i] !== value || columns[i] !== value) return null;
    }
    return columns[0] === value ? value : null;
  }

  function check(board, N) {
    return commonCount(board, N) !== null;
  }

  function requireClauseTarget(cls) {
    if (!Array.isArray(cls))
      throw new TypeError('cls must be an array of clauses');
  }

  function requireAllocator(newVar) {
    if (typeof newVar !== 'function')
      throw new TypeError('newVar must be a function');
  }

  /*
   * Encode one [B] constraint into cls.
   *
   * The returned metadata records the shared k selector, each row/column's
   * cells and final >=j thresholds, and every auxiliary variable allocated for
   * that line.  It is intentionally data only; the clauses carry the complete
   * constraint semantics.
   */
  function addClauses(cls, N, newVar) {
    requireClauseTarget(cls);
    const n = requireGridSize(N);
    requireAllocator(newVar);

    const allocated = new Set();
    const allocate = () => {
      const variable = newVar();
      if (!Number.isSafeInteger(variable) || variable <= n)
        throw new RangeError('newVar() must return a fresh variable greater than N*N');
      if (allocated.has(variable))
        throw new RangeError('newVar() reused auxiliary variable ' + variable);
      allocated.add(variable);
      return variable;
    };

    // One shared selector chooses the common mine count k in 0..N.
    const kLits = [];
    for (let k = 0; k <= N; k++) kLits.push(allocate());
    cls.push(kLits.slice());
    for (let i = 0; i < kLits.length; i++) {
      for (let j = i + 1; j < kLits.length; j++) {
        cls.push([-kLits[i], -kLits[j]]);
      }
    }

    const lines = [];

    function addLine(kind, index, cells) {
      const lineAux = [];
      let previous = [];

      // After adding cell i, prefix[j-1] is true exactly when at least j of
      // the first i+1 cells are mines.
      for (let i = 0; i < N; i++) {
        const mine = cells[i] + 1;
        const current = [];
        for (let j = 1; j <= i + 1; j++) {
          const atLeastJ = allocate();
          lineAux.push(atLeastJ);
          current.push(atLeastJ);

          if (j === 1) {
            if (i === 0) {
              cls.push([-mine, atLeastJ]);
              cls.push([-atLeastJ, mine]);
            } else {
              const previousAtLeastJ = previous[0];
              cls.push([-previousAtLeastJ, atLeastJ]);
              cls.push([-mine, atLeastJ]);
              cls.push([-atLeastJ, previousAtLeastJ, mine]);
            }
            continue;
          }

          const previousAtLeastJ = j <= i ? previous[j - 1] : null;
          const previousAtLeastJMinusOne = previous[j - 2];
          cls.push([-previousAtLeastJMinusOne, -mine, atLeastJ]);
          if (previousAtLeastJ) {
            cls.push([-previousAtLeastJ, atLeastJ]);
            cls.push([-atLeastJ, previousAtLeastJ, previousAtLeastJMinusOne]);
            cls.push([-atLeastJ, previousAtLeastJ, mine]);
          } else {
            cls.push([-atLeastJ, previousAtLeastJMinusOne]);
            cls.push([-atLeastJ, mine]);
          }
        }
        previous = current;
      }

      // If k=t is selected, this line must have at least t mines (when t>0)
      // and at most t mines (when t<N).
      for (let t = 0; t <= N; t++) {
        if (t > 0) cls.push([-kLits[t], previous[t - 1]]);
        if (t < N) cls.push([-kLits[t], -previous[t]]);
      }

      lines.push({
        kind,
        index,
        cells: cells.slice(),
        thresholds: previous.slice(),
        aux: lineAux,
      });
    }

    for (let r = 0; r < N; r++) {
      const cells = [];
      for (let c = 0; c < N; c++) cells.push(r * N + c);
      addLine('row', r, cells);
    }
    for (let c = 0; c < N; c++) {
      const cells = [];
      for (let r = 0; r < N; r++) cells.push(r * N + c);
      addLine('column', c, cells);
    }

    return {
      kLits,
      lines,
      aux: Array.from(allocated),
    };
  }

  return {
    check,
    commonCount,
    rowCounts,
    columnCounts,
    addClauses,
  };
});
