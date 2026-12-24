/* One [E] ray-prefix atom. The checker rebuilds all four rays from geometry
 * and current known mines; it never enumerates domains or reads other clues.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./eye_core.js'));
  else root.HintProofEyePrefix = factory(root.HintEyeCore);
})(typeof self !== 'undefined' ? self : this, function (Eye) {
  'use strict';

  const OP_PREFIX_SAFE = 'bool.eye-visible-prefix-safe';
  const CLUE_WORK = 256; // Discovery budget only; the checker has no clue cap.
  const fields = (x, keys) => !!x && typeof x === 'object' && !Array.isArray(x) &&
    Object.keys(x).every(k => keys.includes(k));
  const handles = op => op === OP_PREFIX_SAFE;

  function valid(ctx, s) {
    return ctx?.e === true && Number.isSafeInteger(ctx.N) && ctx.N > 0 &&
      !ctx.multi && !ctx.liar && !ctx.wall && !ctx.cancellation && !ctx.cross && !ctx.p &&
      s?.st?.length === ctx.N * ctx.N &&
      Array.from(s.st).every(v => v === -1 || v === 0 || v === 1);
  }

  // Only the named clue is authorized. Other displayed digits are board-safe
  // facts handled outside this atom and are never read as clue values.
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

  // A ray's visible prefix ends before its first known mine, or at the edge.
  // Let M_i be that largest possible visible length. Since the clue sees
  // itself and all four ray prefixes, ray j must see at least
  //     value - 1 - sum_{i != j} M_i
  // cells. A positive lower bound forces that many leading positions safe.
  function analyze(ctx, s, clue) {
    const auth = authorized(ctx, s, clue);
    if (!auth) return null;
    let minimum = 1, maximum = 1;
    const directions = Eye.rays(ctx.N, auth.cell).map(ray => {
      let minVisible = 0, maxVisible = 0;
      while (minVisible < ray.length && s.st[ray[minVisible]] === 0) minVisible++;
      while (maxVisible < ray.length && s.st[ray[maxVisible]] !== 1) maxVisible++;
      minimum += minVisible;
      maximum += maxVisible;
      const stop = maxVisible < ray.length ? ray[maxVisible] : null;
      return {
        ray,
        minVisible,
        maxVisible,
        visible: ray.slice(0, maxVisible),
        stop,
        required: 0,
        prefix: [],
        forced: [],
      };
    });
    if (auth.value < minimum || auth.value > maximum) return null;
    for (const d of directions) {
      d.required = Math.max(0, auth.value - (maximum - d.maxVisible));
      if (d.required > d.maxVisible) return null;
      d.prefix = d.ray.slice(0, d.required);
      d.forced = d.prefix.filter(cell => s.st[cell] === -1);
    }
    const claims = [...new Set(directions.flatMap(d => d.forced))].sort((a, b) => a - b);
    return { clue: auth, minimum, maximum, directions, claims };
  }

  function reads(s, info) {
    const cells = new Set([info.clue.cell]);
    for (const d of info.directions) {
      for (const cell of d.visible) cells.add(cell);
      if (d.stop !== null) cells.add(d.stop);
    }
    return [...cells].sort((a, b) => a - b).map(cell => ({ cell, val: s.st[cell] }));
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
        !fields(step.args, ['clue']) || !Array.isArray(step.children) || step.children.length ||
        !Array.isArray(step.premises) || step.premises.length ||
        !Array.isArray(premises) || premises.length ||
        !Array.isArray(step.claims) || !step.claims.length ||
        !Array.isArray(claims) || claims.length !== step.claims.length) return false;
    const info = analyze(ctx, s, step.args.clue);
    if (!info) return false;
    const allowed = new Set(info.claims), seenCells = new Set(), seenIds = new Set();
    for (let i = 0; i < claims.length; i++) {
      const raw = boolBody(step.claims[i]), body = boolBody(claims[i]);
      if (!raw || !body || raw.cell !== body.cell || raw.val !== body.val ||
          body.val !== 0 || !allowed.has(body.cell) || seenCells.has(body.cell)) return false;
      const rawId = step.claims[i]?.id, bodyId = claims[i]?.id;
      if (!Number.isSafeInteger(rawId) || rawId < 1 || rawId !== bodyId ||
          seenIds.has(bodyId)) return false;
      seenCells.add(body.cell);
      seenIds.add(bodyId);
    }
    return { reads: reads(s, info) };
  }

  function* generate(ctx, s) {
    if (!valid(ctx, s) || !Array.isArray(ctx.clues) || !Array.isArray(s.facts)) return;
    const first = 1 + Math.max(0, ...s.facts.filter(f =>
      f.kind === 'prop' && f.scope === s.scope).map(f => f.id));
    let work = CLUE_WORK;
    for (const clue of ctx.clues) {
      if (work-- <= 0) return;
      const info = analyze(ctx, s, { cell: clue?.cell, value: clue?.value });
      if (!info || !info.claims.length) continue;
      yield {
        kind: 'operator',
        op: OP_PREFIX_SAFE,
        args: { clue: info.clue },
        premises: [],
        claims: info.claims.map((cell, i) => ({
          id: first + i,
          prop: { theory: 'bool', body: { cell, val: 0 } },
        })),
        children: [],
      };
    }
  }

  const operators = Object.freeze({
    [OP_PREFIX_SAFE]: Object.freeze({
      check,
      generate(ctx, s) {
        return (function* () {
          for (const step of generate(ctx, s)) if (step.op === OP_PREFIX_SAFE) yield step;
        })();
      },
    }),
  });

  return Object.freeze({
    OP_PREFIX_SAFE,
    CLUE_WORK,
    handles,
    authorized,
    analyze,
    check,
    generate,
    operators,
    extension: Object.freeze({ operators }),
    budgets: Object.freeze({ clues: CLUE_WORK }),
  });
});
