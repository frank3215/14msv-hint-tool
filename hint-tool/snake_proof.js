/*
 * [S] 蛇形变体的直接证明算子。
 *
 * 语义来自 MinesweeperSolver.cs 的 [S]：
 * - 所有雷构成一条四连通简单路径；
 * - 每颗雷恰有 1 或 2 个正交雷邻；
 * - 全盘恰好两个度数为 1 的端点；
 * - 总雷数为偶数时，棋盘黑白二分各有一个端点；奇数时两个端点同色。
 *
 * 本文件只做可独立重算的局部规则与完整语义检查，不依赖 DOM。
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.HintSnakeProof = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  const MINE = 1;
  const SAFE = 0;
  const UNK = -1;

  function orthNeighbors(N, cell) {
    const r = Math.floor(cell / N), c = cell % N;
    const out = [];
    if (r > 0) out.push(cell - N);
    if (r + 1 < N) out.push(cell + N);
    if (c > 0) out.push(cell - 1);
    if (c + 1 < N) out.push(cell + 1);
    return out;
  }

  function clueNeighbors(N, cell) {
    const r = Math.floor(cell / N), c = cell % N;
    const out = [];
    for (let dr = -1; dr <= 1; dr++) {
      for (let dc = -1; dc <= 1; dc++) {
        if (dr === 0 && dc === 0) continue;
        const rr = r + dr, cc = c + dc;
        if (rr >= 0 && rr < N && cc >= 0 && cc < N) out.push(rr * N + cc);
      }
    }
    return out;
  }

  function sortCells(cells) {
    return cells.slice().sort((a, b) => a - b);
  }

  function sameCells(a, b) {
    if (a.length !== b.length) return false;
    const x = sortCells(a), y = sortCells(b);
    return x.every((v, i) => v === y[i]);
  }

  function clueNeed(st, N, clue) {
    const neighbors = clueNeighbors(N, clue.cell);
    const mines = neighbors.filter(c => st[c] === MINE).length;
    const unknown = neighbors.filter(c => st[c] === UNK);
    return { mines, unknown, need: clue.value - mines };
  }

  // 检查当前已定格盘面是否仍满足线索。未知格不视为违约。
  function checkClues(st, N, clues) {
    for (const clue of clues || []) {
      const info = clueNeed(st, N, clue);
      if (info.need < 0 || info.need > info.unknown.length) {
        return { ok: false, reason: 'clue-range', clue: clue.cell, ...info };
      }
    }
    return { ok: true };
  }

  function inspectSnake(st, N, options = {}) {
    const mines = [];
    for (let i = 0; i < N * N; i++) if (st[i] === MINE) mines.push(i);
    const degree = new Map();
    for (const m of mines) {
      const ns = orthNeighbors(N, m).filter(v => st[v] === MINE);
      degree.set(m, ns.length);
      if (ns.length < 1 || ns.length > 2) {
        return { ok: false, reason: 'degree', cell: m, degree: ns.length };
      }
    }

    const endpoints = mines.filter(m => degree.get(m) === 1);
    if (endpoints.length !== 2) {
      return { ok: false, reason: 'endpoints', count: endpoints.length, endpoints };
    }

    // 连通性：从一个端点遍历全部雷。
    const seen = new Set([endpoints[0]]);
    const stack = [endpoints[0]];
    while (stack.length) {
      const m = stack.pop();
      for (const v of orthNeighbors(N, m)) {
        if (st[v] === MINE && !seen.has(v)) {
          seen.add(v);
          stack.push(v);
        }
      }
    }
    if (seen.size !== mines.length) {
      return { ok: false, reason: 'connectivity', reached: seen.size, mines: mines.length };
    }

    if (options.total != null) {
      if (mines.length !== options.total) return { ok: false, reason: 'total', count: mines.length, total: options.total };
    }

    const parity = endpoints.map(m => (Math.floor(m / N) + m % N) % 2);
    if (options.total != null) {
      const even = parity.filter(x => x === 0).length;
      const odd = 2 - even;
      const totalEven = options.total % 2 === 0;
      const ok = totalEven ? even === 1 && odd === 1 : (even === 2 && odd === 0) || (even === 0 && odd === 2);
      if (!ok) return { ok: false, reason: 'endpoint-parity', parity, total: options.total };
    }

    return { ok: true, mines, endpoints: sortCells(endpoints), degree: Object.fromEntries(degree) };
  }

  function makeStep(type, rule, conclusions) {
    return { kind: 'derive', rule: { type, ...rule }, conclusions };
  }

  // 只生成当前定格下无需猜测的局部步骤。目标相关步骤优先。
  function findDirectSteps(st, N, clues = [], target = null) {
    const steps = [];
    const pushTargetFirst = step => {
      if (target && step.conclusions.some(c => c.cell === target.cell && c.val === target.value)) {
        steps.unshift(step);
      } else {
        steps.push(step);
      }
    };

    for (const clue of clues) {
      const info = clueNeed(st, N, clue);
      if (info.need === 0 && info.unknown.length) {
        pushTargetFirst(makeStep('snake-clue-fill', {
          clue: { cell: clue.cell, value: clue.value },
          cells: sortCells(info.unknown),
          value: SAFE,
        }, info.unknown.map(cell => ({ cell, val: SAFE }))));
      } else if (info.need === info.unknown.length && info.unknown.length) {
        pushTargetFirst(makeStep('snake-clue-fill', {
          clue: { cell: clue.cell, value: clue.value },
          cells: sortCells(info.unknown),
          value: MINE,
        }, info.unknown.map(cell => ({ cell, val: MINE }))));
      }
    }

    for (let m = 0; m < N * N; m++) {
      if (st[m] !== MINE) continue;
      const ns = orthNeighbors(N, m);
      const knownMines = ns.filter(v => st[v] === MINE);
      const unknown = ns.filter(v => st[v] === UNK);

      // 路径雷最多两个雷邻；已有两个搭档时，其余未知邻必须为空。
      if (knownMines.length >= 2 && unknown.length) {
        pushTargetFirst(makeStep('snake-degree-cap-safe', {
          mine: m, partners: sortCells(knownMines), cells: sortCells(unknown),
        }, unknown.map(cell => ({ cell, val: SAFE }))));
      }

      // 尚无雷邻且只剩一个未知邻时，该未知邻必须是搭档。
      if (knownMines.length === 0 && unknown.length === 1) {
        const partner = unknown[0];
        pushTargetFirst(makeStep('snake-partner-mine', {
          mine: m, partner, neighbors: sortCells(ns),
        }, [{ cell: partner, val: MINE }]));
      }
    }

    // 去重：同一结论集合只保留第一个。
    const seen = new Set();
    return steps.filter(step => {
      const key = step.rule.type + ':' + step.conclusions.map(c => c.cell + ':' + c.val).join(',');
      if (seen.has(key)) return false;
      seen.add(key);
      return true;
    });
  }

  function verifyStep(st, N, clues, step, options = {}) {
    if (!step || step.kind !== 'derive' || !step.rule) return 'bad-step';
    const rule = step.rule;
    const conclusions = step.conclusions || [];
    if (!conclusions.length) return 'empty-conclusions';

    const next = st.slice();
    for (const c of conclusions) {
      if (!Number.isInteger(c.cell) || c.cell < 0 || c.cell >= N * N) return 'bad-cell';
      if (st[c.cell] !== UNK) return 'conclusion-not-unknown';
      next[c.cell] = c.val;
    }

    if (rule.type === 'snake-clue-fill') {
      const clue = (clues || []).find(c => c.cell === rule.clue?.cell && c.value === rule.clue?.value);
      if (!clue) return 'clue-missing';
      const info = clueNeed(st, N, clue);
      if (!sameCells(rule.cells || [], info.unknown)) return 'clue-cells-mismatch';
      if (rule.value === SAFE) {
        if (info.need !== 0) return 'clue-not-zero';
      } else if (rule.value === MINE) {
        if (info.need !== info.unknown.length) return 'clue-not-full';
      } else {
        return 'clue-value-invalid';
      }
    } else if (rule.type === 'snake-degree-cap-safe') {
      const m = rule.mine;
      if (st[m] !== MINE) return 'mine-not-known';
      const knownMines = orthNeighbors(N, m).filter(v => st[v] === MINE);
      const unknown = orthNeighbors(N, m).filter(v => st[v] === UNK);
      if (knownMines.length < 2) return 'degree-cap-premise';
      if (!sameCells(rule.partners || [], knownMines) || !sameCells(rule.cells || [], unknown)) return 'degree-cap-fields';
      if (conclusions.some(c => c.val !== SAFE || !unknown.includes(c.cell))) return 'degree-cap-conclusion';
    } else if (rule.type === 'snake-partner-mine') {
      const m = rule.mine;
      if (st[m] !== MINE) return 'mine-not-known';
      const ns = orthNeighbors(N, m);
      const knownMines = ns.filter(v => st[v] === MINE);
      const unknown = ns.filter(v => st[v] === UNK);
      if (knownMines.length !== 0 || unknown.length !== 1 || unknown[0] !== rule.partner) return 'partner-premise';
      if (!sameCells(rule.neighbors || [], ns)) return 'partner-neighbors';
      if (conclusions.length !== 1 || conclusions[0].cell !== rule.partner || conclusions[0].val !== MINE) return 'partner-conclusion';
    } else {
      return 'unknown-rule';
    }

    // 局部结论应用后，相关盘面不能立即违反 S 度约束。
    const snake = inspectSnake(next, N, options);
    if (snake.ok === false && ['degree', 'endpoints', 'connectivity', 'endpoint-parity'].includes(snake.reason)) {
      // 结论可能只推进局部；完整路径尚未形成时，端点/连通尚不能判定。
      if (snake.reason === 'degree') return 'produces-bad-degree';
    }
    const clueCheck = checkClues(next, N, clues);
    if (!clueCheck.ok) return 'clue-violation';
    return null;
  }

  return {
    MINE, SAFE, UNK,
    orthNeighbors, sortCells, sameCells, clueNeed, checkClues, inspectSnake,
    findDirectSteps, verifyStep,
  };
});
