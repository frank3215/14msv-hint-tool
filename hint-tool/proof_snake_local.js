/* Two pure [S] local atoms. Discovery reuses SnakeProof's local proposals;
 * the checker independently rebuilds the conditions with Engine geometry.
 * Current validated cells, including derived cells, are the only premises.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'), require('./snake_proof.js'));
  else root.HintProofSnakeLocal = factory(root.HintEngine, root.HintSnakeProof);
})(typeof self !== 'undefined' ? self : this, function (Engine, SnakeProof) {
  'use strict';

  const DEGREE_SAFE = 'bool.snake-degree-safe';
  const ONLY_PARTNER = 'bool.snake-only-partner';
  const { MINE, SAFE, UNK } = SnakeProof;
  const PROPOSAL_WORK = 256; // Discovery budget only, independent of the theorem.

  const fields = (value, keys) => value && typeof value === 'object' &&
    !Array.isArray(value) && Object.keys(value).every(key => keys.includes(key));
  const same = (a, b) => a.length === b.length && a.every((value, i) => value === b[i]);
  const sorted = cells => cells.slice().sort((a, b) => a - b);

  function valid(ctx, snapshot) {
    return ctx?.snake === true && Number.isSafeInteger(ctx.N) && ctx.N > 0 &&
      Number.isSafeInteger(ctx.N * ctx.N) && snapshot?.version === 2 &&
      Array.isArray(snapshot.st) && snapshot.st.length === ctx.N * ctx.N &&
      snapshot.st.every(value => value === UNK || value === SAFE || value === MINE);
  }

  // No complete-snake check here. An unpaired flag may still have unknown
  // neighbours, so a partial board with current degree 0 is not a rejection.
  function analyze(ctx, snapshot, op, mine) {
    if (!valid(ctx, snapshot) || !Number.isSafeInteger(mine) ||
        mine < 0 || mine >= snapshot.st.length || snapshot.st[mine] !== MINE) return null;
    const st = snapshot.st;
    const neighbors = sorted(Engine.orthNeighbors(ctx.N, mine));
    const partners = neighbors.filter(cell => st[cell] === MINE);
    const unknown = neighbors.filter(cell => st[cell] === UNK);
    if (op === DEGREE_SAFE) {
      if (partners.length !== 2 || unknown.length === 0) return null;
      return { op, mine, neighbors, partners, cells: unknown, val: SAFE,
        reads: sorted([mine, ...partners]).map(cell => ({ cell, val: st[cell] })) };
    }
    if (op === ONLY_PARTNER) {
      if (partners.length !== 0 || unknown.length !== 1) return null;
      return { op, mine, neighbors, partners, cells: unknown, val: MINE,
        reads: sorted([mine, ...neighbors]).map(cell => ({ cell, val: st[cell] })) };
    }
    return null;
  }

  function boolClaim(claim) {
    const prop = claim?.prop;
    if (!fields(prop, ['theory', 'body']) || prop.theory !== 'bool' ||
        !fields(prop.body, ['cell', 'val']) ||
        !Number.isSafeInteger(prop.body.cell) ||
        (prop.body.val !== SAFE && prop.body.val !== MINE)) return null;
    return prop.body;
  }

  function checker(op) {
    return function check(ctx, snapshot, request) {
      if (!request) return false;
      const { step, claims, premises } = request;
      if (!fields(step, ['kind', 'op', 'args', 'premises', 'claims', 'children']) ||
          step.kind !== 'operator' || step.op !== op ||
          !fields(step.args, ['mine']) ||
          !Array.isArray(step.premises) || step.premises.length !== 0 ||
          !Array.isArray(premises) || premises.length !== 0 ||
          !Array.isArray(step.children) || step.children.length !== 0) return false;
      const info = analyze(ctx, snapshot, op, step.args.mine);
      if (!info || !Array.isArray(step.claims) || !Array.isArray(claims) ||
          step.claims.length !== info.cells.length || claims.length !== info.cells.length) return false;
      const raw = step.claims.map(boolClaim), resolved = claims.map(boolClaim);
      if (raw.some(body => !body || body.val !== info.val) ||
          resolved.some(body => !body || body.val !== info.val) ||
          !same(sorted(raw.map(body => body.cell)), info.cells) ||
          !same(raw.map(body => body.cell), resolved.map(body => body.cell))) return false;
      return { reads: info.reads };
    };
  }

  function generator(op) {
    return function* generate(ctx, snapshot, objective) {
      if (!valid(ctx, snapshot) || !Array.isArray(snapshot.facts)) return;
      let work = PROPOSAL_WORK;
      const candidates = [];
      const type = op === DEGREE_SAFE ? 'snake-degree-cap-safe' : 'snake-partner-mine';
      // Passing no clues excludes snake-clue-fill. The existing generator
      // scans the board once; at most PROPOSAL_WORK local proposals are tried.
      const proposed = SnakeProof.findDirectSteps(snapshot.st, ctx.N, [], objective?.target || null);
      for (const proposal of proposed) {
        if (work-- <= 0) break;
        if (proposal.rule?.type !== type) continue;
        // Independently rebuild the exact theorem, including "exactly two".
        const info = analyze(ctx, snapshot, op, proposal.rule.mine);
        if (info) candidates.push({ mine: info.mine, cells: info.cells });
      }
      const target = objective?.target?.cell;
      candidates.sort((a, b) => Number(b.cells.includes(target)) - Number(a.cells.includes(target)) ||
        a.mine - b.mine);
      const firstId = 1 + snapshot.facts.reduce((max, fact) =>
        fact.kind === 'prop' && fact.scope === snapshot.scope &&
          Number.isSafeInteger(fact.id) ? Math.max(max, fact.id) : max, 0);
      if (!Number.isSafeInteger(firstId)) return;
      for (const { mine, cells } of candidates) {
        if (!Number.isSafeInteger(firstId + cells.length - 1)) continue;
        yield { kind: 'operator', op, args: { mine }, premises: [],
          claims: cells.map((cell, i) => ({ id: firstId + i,
            prop: { theory: 'bool', body: { cell, val: op === DEGREE_SAFE ? SAFE : MINE } } })),
          children: [] };
      }
    };
  }

  // Parent integration can pass a public writer card API. No UI dependency
  // or hand-written coordinates, letters or clue numbers are needed here.
  function explain(info, api) {
    if (info.op === DEGREE_SAFE) {
      const cells = info.cells.length === 1 ? api.cell(info.cells[0]) : api.group(info.cells);
      const conclusion = info.cells.length === 1 ? cells + '为空' : cells + '全为空';
      return { title: conclusion,
        text: '按 [S]，每颗雷最多只能有两个正交雷邻。' + api.cell(info.mine) +
          '是雷，' + api.group(info.partners) + '是它的两个正交雷邻，所以' + conclusion + '。' };
    }
    if (info.op === ONLY_PARTNER) {
      const mine = api.cell(info.mine), partner = api.cell(info.cells[0]);
      return { title: partner + '是雷',
        text: '按 [S]，每颗雷至少要有一个正交雷邻。' + mine +
          '是雷，它的其他正交邻格都已知为空，只有' + partner + '还未定，所以' + partner + '是雷。' };
    }
    return null;
  }

  const operators = Object.freeze({
    [DEGREE_SAFE]: Object.freeze({ check: checker(DEGREE_SAFE), generate: generator(DEGREE_SAFE) }),
    [ONLY_PARTNER]: Object.freeze({ check: checker(ONLY_PARTNER), generate: generator(ONLY_PARTNER) }),
  });
  return Object.freeze({ DEGREE_SAFE, ONLY_PARTNER, analyze, explain, operators,
    extension: Object.freeze({ operators }), budgets: Object.freeze({ proposals: PROPOSAL_WORK }) });
});
