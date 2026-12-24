/*
 * [E] cave clue independent math core.
 *
 * A clue counts itself once, then the consecutive non-mine cells along each
 * of the four orthogonal rays before the first mine or the board edge.
 * Ray order matches the native DIRX/DIRY table: up, left, down, right.
 * This file has no dependency on engine.js so the encoder can be injected
 * without creating a circular module dependency.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.HintEyeCore = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  // Native MinesweeperSolver.DIRX/DIRY order: up, left, down, right.
  const DIRECTIONS = Object.freeze([
    Object.freeze([-1, 0]),
    Object.freeze([0, -1]),
    Object.freeze([1, 0]),
    Object.freeze([0, 1])
  ]);

  function checkN(N) {
    if (!Number.isInteger(N) || N < 1)
      throw new RangeError('N must be a positive integer');
  }

  function checkCell(N, cell) {
    checkN(N);
    if (!Number.isInteger(cell) || cell < 0 || cell >= N * N)
      throw new RangeError('cell must be an integer in 0..' + (N * N - 1));
  }

  function checkValue(N, value) {
    const max = 2 * N - 1;
    if (!Number.isInteger(value) || value < 1 || value > max)
      throw new RangeError('value must be an integer in 1..' + max);
  }

  function checkBoard(board, N) {
    const n = N * N;
    if (!board || typeof board.length !== 'number' || board.length !== n)
      throw new RangeError('board must have length ' + n);
    for (let i = 0; i < n; i++) {
      if (board[i] !== 0 && board[i] !== 1)
        throw new RangeError('board[' + i + '] must be 0 or 1');
    }
  }

  function checkState(st, N) {
    const n = N * N;
    if (!st || typeof st.length !== 'number' || st.length !== n)
      throw new RangeError('st must have length ' + n);
    for (let i = 0; i < n; i++) {
      if (st[i] !== -1 && st[i] !== 0 && st[i] !== 1)
        throw new RangeError('st[' + i + '] must be -1, 0, or 1');
    }
  }

  // Four rays in up, left, down, right order. Each ray excludes the clue cell
  // and lists cells from nearest to farthest.
  function rays(N, cell) {
    checkCell(N, cell);
    const row = Math.floor(cell / N);
    const col = cell % N;
    return DIRECTIONS.map(([dr, dc]) => {
      const out = [];
      for (let r = row + dr, c = col + dc;
        r >= 0 && r < N && c >= 0 && c < N;
        r += dr, c += dc) {
        out.push(r * N + c);
      }
      return out;
    });
  }

  // Complete-board clue value: the clue cell contributes 1, then each ray
  // contributes its consecutive non-mine prefix before the first mine.
  function clue(board, N, cell) {
    checkCell(N, cell);
    checkBoard(board, N);
    let total = 1;
    for (const ray of rays(N, cell)) {
      for (const next of ray) {
        if (board[next] === 1) break;
        total++;
      }
    }
    return total;
  }

  // All four-direction visible-length tuples compatible with the known state
  // st (-1 unknown, 0 safe, 1 mine). The returned tuples have sum value - 1.
  // Only length tuples are enumerated; no complete mine layout is enumerated.
  function domain(N, cell, value, st) {
    checkCell(N, cell);
    checkValue(N, value);
    checkState(st, N);

    const allowed = rays(N, cell).map(ray => {
      const lengths = [];
      let prefixHasMine = false;
      for (let len = 0; len <= ray.length; len++) {
        // Before a mine, the stopping cell must be able to be a mine. At the
        // edge there is no stopping cell, so the full ray length is allowed.
        if (!prefixHasMine && (len === ray.length || st[ray[len]] !== 0))
          lengths.push(len);
        if (len < ray.length && st[ray[len]] === 1)
          prefixHasMine = true;
      }
      return lengths;
    });

    if (allowed.some(lengths => lengths.length === 0)) return [];

    const minRest = [0, 0, 0, 0, 0];
    const maxRest = [0, 0, 0, 0, 0];
    for (let d = 3; d >= 0; d--) {
      minRest[d] = minRest[d + 1] + allowed[d][0];
      maxRest[d] = maxRest[d + 1] + allowed[d][allowed[d].length - 1];
    }

    const target = value - 1;
    if (target < minRest[0] || target > maxRest[0]) return [];

    const out = [];
    const current = [0, 0, 0, 0];
    function visit(direction, left) {
      if (direction === 4) {
        out.push(current.slice());
        return;
      }
      for (const len of allowed[direction]) {
        const rest = left - len;
        if (rest < minRest[direction + 1] || rest > maxRest[direction + 1])
          continue;
        current[direction] = len;
        visit(direction + 1, rest);
      }
    }
    visit(0, target);
    return out;
  }

  // Encode [E] with a safe prefix variable at every ray position:
  //   p_0     <=> not x_0
  //   p_j     <=> p_(j-1) and not x_j
  // The number of true prefix variables in a ray is its visible length, so
  // counting all prefix variables exactly value - 1 expresses the clue.
  // addEqualsKCard and newVar are injected by engine.js at integration time.
  function addClue(cls, N, cell, value, newVar, addEqualsKCard) {
    if (!Array.isArray(cls)) throw new TypeError('cls must be an array');
    checkCell(N, cell);
    checkValue(N, value);
    if (typeof newVar !== 'function')
      throw new TypeError('newVar must be a function');
    if (typeof addEqualsKCard !== 'function')
      throw new TypeError('addEqualsKCard must be a function');

    const allocate = () => {
      const variable = newVar();
      if (!Number.isInteger(variable) || variable < 1)
        throw new RangeError('newVar() must return a positive integer');
      return variable;
    };

    const prefixes = [];
    for (const ray of rays(N, cell)) {
      let previous = 0;
      for (const next of ray) {
        const prefix = allocate();
        const mine = next + 1;
        if (previous === 0) {
          cls.push([-prefix, -mine]); // prefix -> first cell is safe
          cls.push([mine, prefix]);   // first cell safe -> prefix
        } else {
          cls.push([-prefix, previous]);       // prefix -> previous prefix
          cls.push([-prefix, -mine]);          // prefix -> current cell safe
          cls.push([-previous, mine, prefix]); // both true -> prefix
        }
        prefixes.push(prefix);
        previous = prefix;
      }
    }

    // Same fact convention as engine.encodeConstraints: the clue cell is known
    // safe outside the clue encoder. Callers that do not carry that fact in
    // their state must add the unit clause [-(cell + 1)] in their fact clauses.
    addEqualsKCard(cls, prefixes, value - 1, newVar);
  }

  return { rays, clue, domain, addClue };
});
