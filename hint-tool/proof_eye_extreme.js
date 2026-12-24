/* [E] visible extremes from one authorized clue and current known cells.
 * No domain enumeration, total count, other clue reader or proof dependency.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./eye_core.js'));
  else root.HintProofEyeExtreme = factory(root.HintEyeCore);
})(typeof self !== 'undefined' ? self : this, function (Eye) {
  'use strict';
  const OP_END_MINE = 'bool.eye-visible-end-mine';
  const OP_FILL_SAFE = 'bool.eye-visible-fill-safe';
  const CLUE_WORK = 256; // Discovery budget only, not a theorem size limit.
  const fields = (x, keys) => !!x && typeof x === 'object' && !Array.isArray(x) &&
    Object.keys(x).every(k => keys.includes(k));
  const handles = op => op === OP_END_MINE || op === OP_FILL_SAFE;

  function valid(ctx, s) {
    return ctx?.e === true && Number.isSafeInteger(ctx.N) && ctx.N > 0 &&
      !ctx.multi && !ctx.liar && !ctx.wall && !ctx.cancellation && !ctx.cross && !ctx.p &&
      s?.st?.length === ctx.N * ctx.N &&
      Array.from(s.st).every(v => v === -1 || v === 0 || v === 1);
  }
  function authorized(ctx, s, clue) {
    if (!valid(ctx, s) || !fields(clue, ['cell', 'value']) ||
        !Number.isSafeInteger(clue.cell) || clue.cell < 0 || clue.cell >= s.st.length ||
        s.st[clue.cell] !== 0 || !Number.isSafeInteger(clue.value) ||
        clue.value < 1 || clue.value > 2 * ctx.N - 1 || !Array.isArray(ctx.clues)) return null;
    const matches = ctx.clues.filter(c => c?.cell === clue.cell);
    if (matches.length !== 1 || matches[0].value !== clue.value) return null;
    if (ctx.rows !== undefined) {
      if (!Array.isArray(ctx.rows) || ctx.rows.length !== ctx.N ||
          ctx.rows.some(row => typeof row !== 'string' || row.length !== ctx.N)) return null;
      const ch = ctx.rows[Math.floor(clue.cell / ctx.N)][clue.cell % ctx.N];
      const value = /^[0-9A-Z]$/.test(ch) ? parseInt(ch, 36) : null;
      if (value !== clue.value) return null;
    }
    return { cell: clue.cell, value: clue.value };
  }

  // Each ray can see at least its initial known-safe cells, and at most all
  // cells before its first known mine (or its edge). Let delta be the reading
  // beyond the clue itself and all four known-safe prefixes. For a ray whose
  // first unknown cell is followed by at least delta known-safe cells, passing
  // that unknown cell would see more than delta cells on this ray alone, so
  // the sight must stop there and the unknown cell is a mine. The old
  // minimum-reading case is delta = 0. Rebuild geometry here; ctx.adj,
  // claimed segments and other displayed numbers are never inputs.
  function analyze(ctx, s, clue) {
    const auth = authorized(ctx, s, clue);
    if (!auth) return null;
    let minimum = 1, maximum = 1;
    const directions = Eye.rays(ctx.N, auth.cell).map(ray => {
      let low = 0, high = 0;
      while (low < ray.length && s.st[ray[low]] === 0) low++;
      while (high < ray.length && s.st[ray[high]] !== 1) high++;
      minimum += low;
      maximum += high;
      const end = low < ray.length ? ray[low] : null;
      const gapSafe = [];
      if (end !== null && s.st[end] === -1)
        for (let i = low + 1; i < ray.length && s.st[ray[i]] === 0; i++) gapSafe.push(ray[i]);
      return {
        ray, knownSafe: ray.slice(0, low), visible: ray.slice(0, high),
        end,
        flag: high < ray.length ? ray[high] : null,
        gapSafe,
      };
    });
    const reading = auth.value >= minimum && auth.value <= maximum;
    const delta = reading ? auth.value - minimum : -1;
    for (const d of directions) {
      d.limit = reading ? d.knownSafe.length + delta : null;
      d.gapMine = reading && d.end !== null && s.st[d.end] === -1 &&
        d.gapSafe.length >= delta;
    }
    const mineCells = directions.filter(d => d.gapMine).map(d => d.end);
    const safeCells = auth.value === maximum ? directions
      .flatMap(d => d.visible.filter(cell => s.st[cell] === -1)) : [];
    return { clue: auth, minimum, maximum, delta, directions,
      mineCells: mineCells.sort((a, b) => a - b),
      safeCells: safeCells.sort((a, b) => a - b) };
  }
  function reads(s, info, op) {
    const cells = new Set([info.clue.cell]);
    for (const d of info.directions) {
      const segment = op === OP_END_MINE ? d.knownSafe : d.visible;
      segment.forEach(cell => cells.add(cell));
      const stop = op === OP_END_MINE ? d.end : d.flag;
      if (stop !== null) cells.add(stop);
      if (op === OP_END_MINE && d.gapMine) d.gapSafe.forEach(cell => cells.add(cell));
    }
    return [...cells].sort((a, b) => a - b).map(cell => ({ cell, val: s.st[cell] }));
  }
  function boolBody(claim) {
    const p = claim?.prop, b = p?.body;
    return fields(p, ['theory', 'body']) && p.theory === 'bool' &&
      fields(b, ['cell', 'val']) && Number.isSafeInteger(b.cell) &&
      (b.val === 0 || b.val === 1) ? b : null;
  }
  function check(ctx, s, request) {
    const { step, claims, premises } = request || {};
    if (!valid(ctx, s) || step?.kind !== 'operator' || !handles(step.op) ||
        !fields(step.args, ['clue']) || !Array.isArray(step.children) || step.children.length ||
        !Array.isArray(step.premises) || step.premises.length ||
        !Array.isArray(premises) || premises.length ||
        !Array.isArray(step.claims) || !step.claims.length ||
        !Array.isArray(claims) || claims.length !== step.claims.length) return false;
    const info = analyze(ctx, s, step.args.clue);
    if (!info) return false;
    const targets = step.op === OP_END_MINE ? info.mineCells : info.safeCells;
    const val = step.op === OP_END_MINE ? 1 : 0, seen = new Set();
    for (let i = 0; i < claims.length; i++) {
      const raw = boolBody(step.claims[i]), b = boolBody(claims[i]);
      if (!raw || !b || raw.cell !== b.cell || raw.val !== b.val ||
          b.val !== val || !targets.includes(b.cell) || seen.has(b.cell)) return false;
      seen.add(b.cell);
    }
    return { reads: reads(s, info, step.op) };
  }
  function* generate(ctx, s) {
    if (!valid(ctx, s) || !Array.isArray(ctx.clues) || !Array.isArray(s.facts)) return;
    const first = 1 + Math.max(0, ...s.facts.filter(f =>
      f.kind === 'prop' && f.scope === s.scope).map(f => f.id));
    let work = CLUE_WORK;
    for (const auth of ctx.clues) {
      if (work-- <= 0) return;
      const info = analyze(ctx, s, { cell: auth?.cell, value: auth?.value });
      if (!info) continue;
      for (const [op, cells, val] of [[OP_END_MINE, info.mineCells, 1],
        [OP_FILL_SAFE, info.safeCells, 0]]) {
        if (!cells.length) continue;
        yield { kind: 'operator', op, args: { clue: info.clue }, premises: [],
          claims: cells.map((cell, i) => ({ id: first + i,
            prop: { theory: 'bool', body: { cell, val } } })), children: [] };
      }
    }
  }
  const operators = Object.freeze(Object.fromEntries([OP_END_MINE, OP_FILL_SAFE].map(op =>
    [op, Object.freeze({ check, generate(ctx, s) {
      return (function* () { for (const step of generate(ctx, s)) if (step.op === op) yield step; })();
    } })])));
  return Object.freeze({ OP_END_MINE, OP_FILL_SAFE, CLUE_WORK, handles, analyze, check, generate,
    operators, extension: Object.freeze({ operators }) });
});
