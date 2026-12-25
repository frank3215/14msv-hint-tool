/* [P] bounded-arc maximum saturation from one authorized numeric clue.
 * Import only clockwise ring geometry. No domain, SAT, total or other clue
 * reader is consulted.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./wall2_core.js'));
  else root.HintProofPArcSaturation = factory(root.HintWall2Core);
})(typeof self !== 'undefined' ? self : this, function (Wall2) {
  'use strict';

  const OP = 'bool.wall2-open-arc-max-fill';
  const SOURCE_WORK = 256; // Discovery budget only, not a geometry limit.

  const fields = (x, keys) => !!x && typeof x === 'object' && !Array.isArray(x) &&
    Object.keys(x).every(key => keys.includes(key));
  const handles = op => op === OP;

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
    // Read the authorized clue's digit only. Rows establish its identity.
    if (!Array.isArray(ctx.rows) || ctx.rows.length !== ctx.N ||
        ctx.rows.some(row => typeof row !== 'string' || row.length !== ctx.N)) return null;
    const digit = ctx.rows[Math.floor(clue.cell / ctx.N)][clue.cell % ctx.N];
    if (!/^[0-4]$/.test(digit) || Number(digit) !== clue.value) return null;
    return { cell: clue.cell, value: clue.value };
  }

  /*
   * Known-safe in-board cells and off-board positions cut the eight-slot ring
   * into maximal non-safe segments. A segment containing only known mines is
   * already one fixed mine group. Every segment containing an unknown cell,
   * with or without known mines, includes all its flags in its length L and
   * contributes at most ceil(L / 2) groups.
   *
   * All flags must be compatible with attaining those upper bounds. This has
   * a closed form, checked directly without enumeration:
   * - an odd segment has its flags only at 1-based odd positions;
   * - an even segment has every odd-position flag before every even-position
   *   flag, so its last odd-position flag precedes its first even-position flag.
   * The odd rule follows because a maximum fill uses every position in the
   * alternating pattern mine, safe, mine, ..., mine. The even rule follows
   * because a maximum fill of length 2g is the minimum 2g-1 pattern with one
   * extra position, so the mine parity can shift from odd to even at most once.
   *
   * If all segment maxima are attainable and the clue reading equals their
   * sum, every segment attains its maximum. An odd unknown-containing segment
   * then forces its still-unknown cells in the alternating pattern. Even
   * unknown-containing segments contribute to the sum and attainability check
   * but produce no per-cell claim here.
   */
  function flagsCanReachMaximum(length, states) {
    const positions = states.flatMap((value, index) =>
      value === 1 ? [index + 1] : []);
    if (length % 2 === 1)
      return positions.every(position => position % 2 === 1);
    let lastOdd = 0;
    let firstEven = length + 1;
    for (const position of positions) {
      if (position % 2 === 1) lastOdd = Math.max(lastOdd, position);
      else firstEven = Math.min(firstEven, position);
    }
    return lastOdd < firstEven;
  }

  function analyze(ctx, s, clue) {
    const auth = authorized(ctx, s, clue);
    if (!auth) return null;
    const ring = Wall2.ring(ctx.N, auth.cell);
    const stateAt = k => ring[k] < 0 ? 0 : s.st[ring[k]];
    const nonSafeAt = k => stateAt(k) !== 0;
    // Closed fixed runs and bounded open arcs both require at least one
    // known-safe/off-board cut. A full ring has no two-ended segment.
    if (!ring.some((_, k) => stateAt(k) === 0)) return null;
    const unknown = ring.filter(cell => cell >= 0 && s.st[cell] === -1);
    const starts = [];
    for (let k = 0; k < 8; k++)
      if (nonSafeAt(k) && !nonSafeAt((k + 7) % 8)) starts.push(k);

    const arcs = [];
    const fixedRuns = [];
    for (const start of starts) {
      const slots = [];
      for (let step = 0; step < 8 && nonSafeAt((start + step) % 8); step++)
        slots.push((start + step) % 8);
      const states = slots.map(stateAt);
      const hasKnownMine = states.some(val => val === 1);
      const hasUnknown = states.some(val => val === -1);
      const cells = slots.map(k => ring[k]);
      const length = cells.length;
      const flagPositions = states.flatMap((value, index) =>
        value === 1 ? [index + 1] : []);
      if (!hasUnknown) {
        fixedRuns.push({
          start, slots, cells, length, maxGroups: 1,
          fixed: true, mixed: false, flagPositions, attainable: true,
        });
        continue;
      }
      const maxGroups = Math.ceil(length / 2);
      arcs.push({
        start, slots, cells, length, maxGroups,
        fixed: false, mixed: hasKnownMine, flagPositions,
        attainable: flagsCanReachMaximum(length, states),
      });
    }

    const fixedMax = fixedRuns.reduce((sum, run) => sum + run.maxGroups, 0);
    const totalMax = fixedMax + arcs.reduce((sum, arc) => sum + arc.maxGroups, 0);
    const attainable = arcs.every(arc => arc.attainable);
    const readingAtMax = auth.value === totalMax;
    const saturated = arcs.length > 0 && readingAtMax && attainable;
    const claims = [];
    if (saturated) {
      for (const arc of arcs) {
        if (arc.length % 2 === 0) continue;
        arc.cells.forEach((cell, index) => {
          if (s.st[cell] === -1)
            claims.push({ cell, val: index % 2 === 0 ? 1 : 0 });
        });
      }
      claims.sort((a, b) => a.cell - b.cell);
    }

    const reads = [...new Set([auth.cell, ...unknown, ...ring.filter(cell => cell >= 0)])]
      .sort((a, b) => a - b).map(cell => ({ cell, val: s.st[cell] }));
    return {
      clue: auth,
      ring,
      unknown,
      arcs,
      fixedRuns,
      totalMax,
      attainable,
      readingAtMax,
      saturated,
      claims,
      reads,
    };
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
    if (!info || !info.claims.length) return false;
    const allowed = new Set(info.claims.map(claim => claim.cell * 2 + claim.val));
    const seenCells = new Set(), seenIds = new Set();
    for (let i = 0; i < claims.length; i++) {
      const raw = boolBody(step.claims[i]), body = boolBody(claims[i]);
      if (!raw || !body || raw.cell !== body.cell || raw.val !== body.val ||
          step.claims[i].id !== claims[i].id || !Number.isSafeInteger(claims[i].id) ||
          claims[i].id < 1 || seenIds.has(claims[i].id) || seenCells.has(body.cell) ||
          s.st[body.cell] !== -1 || !allowed.has(body.cell * 2 + body.val)) return false;
      seenIds.add(claims[i].id);
      seenCells.add(body.cell);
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
      // A single open arc without fixed mine groups already has the production
      // odd-arc recipe when it contains no flags. Keep this generator for
      // multiple arcs, fixed flag runs, or any mixed segment, including one
      // mixed segment with no separate fixed run.
      if (!info?.claims.length) continue;
      if (info.arcs.length < 2 && info.fixedRuns.length === 0 &&
          !info.arcs.some(arc => arc.mixed)) continue;
      const sorted = info.claims.slice().sort((a, b) => a.cell - b.cell);
      yield {
        kind: 'operator',
        op: OP,
        args: { clue: info.clue },
        premises: [],
        claims: sorted.map((body, i) => ({
          id: first + i,
          prop: { theory: 'bool', body },
        })),
        children: [],
      };
    }
  }

  const operator = Object.freeze({
    check,
    generate(ctx, state) {
      return (function* () {
        yield* generate(ctx, state);
      })();
    },
  });
  const operators = Object.freeze({ [OP]: operator });

  return Object.freeze({
    OP,
    handles,
    analyze,
    check,
    generate,
    operators,
    extension: Object.freeze({ operators }),
    budgets: Object.freeze({ sources: SOURCE_WORK }),
  });
});
