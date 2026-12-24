/* Two direct [P] atoms from one authorized numeric clue.
 * Only clockwise ring geometry is imported. No domain, SAT or proof search.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./wall2_core.js'));
  else root.HintProofWall2Simple = factory(root.HintWall2Core);
})(typeof self !== 'undefined' ? self : this, function (Wall2) {
  'use strict';
  const ZERO_SAFE = 'bool.wall2-zero-safe';
  const ODD_ARC_FILL = 'bool.wall2-odd-arc-fill';
  const SOURCE_WORK = 256; // Discovery budget, independent of the theorem.
  const fields = (x, keys) => !!x && typeof x === 'object' && !Array.isArray(x) &&
    Object.keys(x).every(key => keys.includes(key));
  const handles = op => op === ZERO_SAFE || op === ODD_ARC_FILL;

  function valid(ctx, s) {
    return ctx?.p === true && !ctx.e && !ctx.multi && !ctx.liar && !ctx.wall &&
      !ctx.cancellation && !ctx.cross && Number.isSafeInteger(ctx.N) && ctx.N > 0 &&
      Number.isSafeInteger(ctx.N * ctx.N) && s?.version === 2 &&
      s.st?.length === ctx.N * ctx.N &&
      Array.from(s.st).every(val => val === -1 || val === 0 || val === 1);
  }
  function authorized(ctx, s, clue) {
    if (!valid(ctx, s) || !fields(clue, ['cell', 'value']) ||
        !Number.isSafeInteger(clue.cell) || clue.cell < 0 || clue.cell >= s.st.length ||
        s.st[clue.cell] !== 0 || !Number.isInteger(clue.value) ||
        clue.value < 0 || clue.value > 4 || !Array.isArray(ctx.clues)) return null;
    const matches = ctx.clues.filter(c => c?.cell === clue.cell);
    if (matches.length !== 1 || matches[0].value !== clue.value) return null;
    // Read the authorized clue's digit only. Other numeric values and totals
    // are not inputs to either theorem. Rows establish the source's identity.
    if (!Array.isArray(ctx.rows) || ctx.rows.length !== ctx.N ||
        ctx.rows.some(row => typeof row !== 'string' || row.length !== ctx.N)) return null;
    const digit = ctx.rows[Math.floor(clue.cell / ctx.N)][clue.cell % ctx.N];
    if (!/^[0-4]$/.test(digit) || Number(digit) !== clue.value) return null;
    return { cell: clue.cell, value: clue.value };
  }
  function analyze(ctx, s, clue) {
    const auth = authorized(ctx, s, clue);
    if (!auth) return null;
    const ring = Wall2.ring(ctx.N, auth.cell);
    if (ring.some(cell => cell >= 0 && s.st[cell] === 1)) return null;
    const unknownAt = k => ring[k] >= 0 && s.st[ring[k]] === -1;
    const unknown = ring.filter(cell => cell >= 0 && s.st[cell] === -1);
    const zeroClaims = auth.value === 0
      ? unknown.map(cell => ({ cell, val: 0 })) : [];

    let arc = [], cuts = [], oddClaims = [];
    // Eight positions are the physical game ring, not an example-size limit.
    // One start after a non-unknown position identifies an open arc. Require
    // all unknown positions to belong to it; multiple arcs cannot be joined.
    const starts = ring.map((_, k) => k)
      .filter(k => unknownAt(k) && !unknownAt((k + 7) % 8));
    if (starts.length === 1 && unknown.length % 2 === 1) {
      const start = starts[0], slots = [];
      for (let k = start; unknownAt(k); k = (k + 1) % 8) slots.push(k);
      if (slots.length === unknown.length &&
          auth.value === (slots.length + 1) / 2) {
        arc = slots.map(k => ring[k]);
        cuts = [ring[(start + 7) % 8], ring[(start + slots.length) % 8]];
        // k runs require at least k mines and k-1 intervening safe cells.
        // The open arc has exactly 2k-1 cells, so runs and gaps are singletons
        // and neither end can be safe. This is a direct argument, not search.
        oddClaims = arc.map((cell, i) => ({ cell, val: i % 2 === 0 ? 1 : 0 }));
      }
    }
    const reads = [...new Set([auth.cell, ...ring.filter(cell => cell >= 0)])]
      .sort((a, b) => a - b).map(cell => ({ cell, val: s.st[cell] }));
    return { clue: auth, ring, unknown, zeroClaims, arc, cuts, oddClaims, reads };
  }
  function boolBody(claim) {
    const prop = claim?.prop, body = prop?.body;
    return fields(prop, ['theory', 'body']) && prop.theory === 'bool' &&
      fields(body, ['cell', 'val']) && Number.isSafeInteger(body.cell) &&
      (body.val === 0 || body.val === 1) ? body : null;
  }
  function check(ctx, s, request) {
    const { step, claims, premises } = request || {};
    if (!valid(ctx, s) || step?.kind !== 'operator' || !handles(step.op) ||
        !fields(step.args, ['clue']) || !Array.isArray(step.children) ||
        step.children.length || !Array.isArray(step.premises) || step.premises.length ||
        !Array.isArray(premises) || premises.length || !Array.isArray(step.claims) ||
        !step.claims.length || !Array.isArray(claims) ||
        claims.length !== step.claims.length) return false;
    const info = analyze(ctx, s, step.args.clue);
    if (!info) return false;
    const allowed = step.op === ZERO_SAFE ? info.zeroClaims : info.oddClaims;
    const seen = new Set();
    for (let i = 0; i < claims.length; i++) {
      const raw = boolBody(step.claims[i]), body = boolBody(claims[i]);
      if (!raw || !body || raw.cell !== body.cell || raw.val !== body.val ||
          step.claims[i].id !== claims[i].id || !Number.isSafeInteger(claims[i].id) ||
          claims[i].id < 1 || seen.has(body.cell) ||
          !allowed.some(c => c.cell === body.cell && c.val === body.val) ||
          s.st[body.cell] !== -1) return false;
      seen.add(body.cell);
    }
    return { reads: info.reads };
  }
  function* generate(ctx, s) {
    if (!valid(ctx, s) || !Array.isArray(ctx.clues) || !Array.isArray(s.facts)) return;
    const first = 1 + Math.max(0, ...s.facts.filter(f =>
      f.kind === 'prop' && f.scope === s.scope).map(f => f.id));
    let work = SOURCE_WORK;
    for (const source of ctx.clues) {
      if (work-- <= 0) return;
      const info = analyze(ctx, s, { cell: source?.cell, value: source?.value });
      if (!info) continue;
      for (const [op, bodies] of [[ZERO_SAFE, info.zeroClaims], [ODD_ARC_FILL, info.oddClaims]]) {
        if (!bodies.length) continue;
        const sorted = bodies.slice().sort((a, b) => a.cell - b.cell);
        yield { kind: 'operator', op, args: { clue: info.clue }, premises: [],
          claims: sorted.map((body, i) => ({ id: first + i,
            prop: { theory: 'bool', body } })), children: [] };
      }
    }
  }
  const operators = Object.freeze(Object.fromEntries([ZERO_SAFE, ODD_ARC_FILL].map(op =>
    [op, Object.freeze({ check, generate(ctx, s) {
      return (function* () {
        for (const step of generate(ctx, s)) if (step.op === op) yield step;
      })();
    } })])));
  return Object.freeze({ ZERO_SAFE, ODD_ARC_FILL, handles, analyze, check, generate, operators,
    extension: Object.freeze({ operators }), budgets: Object.freeze({ sources: SOURCE_WORK }) });
});
