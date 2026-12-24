/*
 * [S] 蛇形变体的独立 CNF 核心。
 *
 * 所有雷组成一条正交连通的简单路径：每颗雷有 1 或 2 个正交雷邻，
 * 并且恰有两颗雷只有 1 个正交雷邻。本文件只负责局部度数、端点与
 * 连通入口，完整盘面检查复用 snake_proof.js 的 inspectSnake。
 *
 * 变量沿用 engine.js 的约定：格 i 的变量为 i+1，变量为真表示该格是雷。
 * 四邻连通不在本文件复制，由父代理通过 addConnected4 注入。
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./snake_proof.js'));
  else root.HintSnakeCore = factory(root.HintSnakeProof);
})(typeof self !== 'undefined' ? self : this, function (SnakeProof) {
  'use strict';

  if (!SnakeProof ||
      typeof SnakeProof.inspectSnake !== 'function' ||
      typeof SnakeProof.orthNeighbors !== 'function') {
    throw new Error('snake_core.js requires snake_proof.js');
  }

  function requireGridSize(N) {
    if (!Number.isInteger(N) || N < 1)
      throw new RangeError('N must be a positive integer');
    const n = N * N;
    if (!Number.isSafeInteger(n))
      throw new RangeError('N*N must be a safe integer');
    return n;
  }

  function requireBoard(board, n) {
    if (!(Array.isArray(board) || ArrayBuffer.isView(board)))
      throw new TypeError('board must be an array or typed array');
    if (board.length !== n)
      throw new RangeError('board must have length N*N (' + n + ')');
    for (let i = 0; i < n; i++) {
      const value = board[i];
      if (value !== 0 && value !== 1 && value !== false && value !== true)
        throw new RangeError('board[' + i + '] must be boolean or 0/1');
    }
  }

  function requireTotal(total, n) {
    if (total == null) return null;
    if (!Number.isInteger(total) || total < 0 || total > n)
      throw new RangeError('total must be null or an integer in 0..' + n);
    return total;
  }

  function requireFunction(value, name) {
    if (typeof value !== 'function')
      throw new TypeError(name + ' must be a function');
  }

  function allocate(newVar) {
    const variable = newVar();
    if (!Number.isSafeInteger(variable) || variable < 1)
      throw new RangeError('newVar() must return a positive integer');
    return variable;
  }

  /*
   * 检查完整盘面的蛇性质。board 使用 false/0 表示空、true/1 表示雷。
   * total 为 null 或 undefined 时，不额外检查端点颜色与总雷数的关系。
   */
  function check(board, N, total = null) {
    const n = requireGridSize(N);
    requireBoard(board, n);
    const checkedTotal = requireTotal(total, n);
    const st = new Int8Array(n);
    for (let i = 0; i < n; i++)
      st[i] = board[i] === 1 || board[i] === true ? 1 : 0;
    return checkedTotal == null
      ? SnakeProof.inspectSnake(st, N)
      : SnakeProof.inspectSnake(st, N, { total: checkedTotal });
  }

  /*
   * 编码局部蛇条件：
   * - 每颗雷有 1 或 2 个正交雷邻；
   * - e_v 当且仅当 v 是雷且恰有一个正交雷邻；
   * - 所有 e_v 中恰好两个为真。
   *
   * 不编码总雷数、端点颜色或四邻连通。
   */
  function addLocalClauses(cls, N, newVar, addEqualsKCard) {
    if (!Array.isArray(cls)) throw new TypeError('cls must be an array');
    const n = requireGridSize(N);
    requireFunction(newVar, 'newVar');
    requireFunction(addEqualsKCard, 'addEqualsKCard');

    const endpoints = [];
    for (let v = 0; v < n; v++) {
      const xv = v + 1;
      const neighbors = SnakeProof.orthNeighbors(N, v).map(u => u + 1);

      // 每颗雷至少有一个正交雷邻。
      cls.push([-xv, ...neighbors]);

      // 每颗雷至多有两个正交雷邻：任意三个正交邻不能同时都是雷。
      for (let i = 0; i < neighbors.length; i++) {
        for (let j = i + 1; j < neighbors.length; j++) {
          for (let k = j + 1; k < neighbors.length; k++) {
            cls.push([-xv, -neighbors[i], -neighbors[j], -neighbors[k]]);
          }
        }
      }

      const endpoint = allocate(newVar);
      endpoints.push(endpoint);

      // e_v -> v 是雷，且正交雷邻至少有一个、至多有一个。
      cls.push([-endpoint, xv]);
      cls.push([-endpoint, ...neighbors]);
      for (let i = 0; i < neighbors.length; i++) {
        for (let j = i + 1; j < neighbors.length; j++) {
          cls.push([-endpoint, -neighbors[i], -neighbors[j]]);
        }
      }

      // 若 v 是雷、唯一正交雷邻是 u，则 e_v 必须为真。
      for (let i = 0; i < neighbors.length; i++) {
        const others = neighbors.filter((_, j) => j !== i);
        cls.push([-xv, -neighbors[i], ...others, endpoint]);
      }
    }

    addEqualsKCard(cls, endpoints, 2, newVar);
  }

  /*
   * 先编码局部条件，再调用注入的四邻连通编码。
   * addConnected4 的接口与 engine.js 的 addConnected8 一致：(cls, N, newVar)。
   */
  function addClauses(cls, N, newVar, addEqualsKCard, addConnected4) {
    if (!Array.isArray(cls)) throw new TypeError('cls must be an array');
    requireGridSize(N);
    requireFunction(newVar, 'newVar');
    requireFunction(addEqualsKCard, 'addEqualsKCard');
    requireFunction(addConnected4, 'addConnected4');

    addLocalClauses(cls, N, newVar, addEqualsKCard);
    addConnected4(cls, N, newVar);
  }

  return { check, addLocalClauses, addClauses };
});
