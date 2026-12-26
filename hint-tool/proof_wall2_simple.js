/* Direct [P] atoms from authorized numeric clues.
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
  const SHARED_CHAIN_SAFE = 'bool.wall2-shared-chain-flag-safe';
  const SOURCE_WORK = 256; // Discovery budget, independent of the theorem.
  const SHARED_CHAIN_WORK = 256;
  const fields = (x, keys) => !!x && typeof x === 'object' && !Array.isArray(x) &&
    Object.keys(x).every(key => keys.includes(key));
  const handles = op => op === ZERO_SAFE || op === ODD_ARC_FILL || op === SHARED_CHAIN_SAFE;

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
  // Two authorized [P] clues share a contiguous chain S of unknown cells.
  // Clue B's ring consists of S plus exactly one known mine F at one end of
  // S, with every other ring position safe or off-board. If reading(B) is
  // reading(A)+1 and clue A's ring has a safe/off-board cut (so S lies in a
  // linear segment), the cell of S adjacent to F is safe and S already uses
  // all reading(A) groups. Every unknown cell of clue A's ring separated
  // from S by that safe cell, another safe cut or off-board position is safe
  // as well; the part beyond S's other end is left unclaimed.
  function analyzeSharedChain(ctx, s, args) {
    if (!valid(ctx, s) || !fields(args, ['a', 'b', 'chain', 'flag'])) return null;
    const authA = authorized(ctx, s, args.a);
    const authB = authorized(ctx, s, args.b);
    if (!authA || !authB || authA.cell === authB.cell) return null;
    if (!Number.isInteger(authA.value) || authA.value < 1 ||
        authB.value !== authA.value + 1) return null;
    const N = ctx.N, n = N * N;
    const chain = args.chain, flag = args.flag;
    if (!Array.isArray(chain) || chain.length < 1 || chain.length > 6) return null;
    if (new Set(chain).size !== chain.length) return null;
    if (chain.some(cell => !Number.isSafeInteger(cell) || cell < 0 || cell >= n ||
        s.st[cell] !== -1)) return null;
    if (!Number.isSafeInteger(flag) || flag < 0 || flag >= n ||
        s.st[flag] !== 1 || chain.includes(flag)) return null;
    const m = chain.length;
    if (authB.value > Math.ceil((m + 1) / 2)) return null;
    const ringB = Wall2.ring(N, authB.cell);
    let startB = -1;
    for (let start = 0; start < 8; start++) {
      let ok = true;
      for (let k = 0; k < m; k++)
        if (ringB[(start + k) % 8] !== chain[k]) { ok = false; break; }
      if (ok) { startB = start; break; }
    }
    if (startB < 0) return null;
    const beforeSlot = (startB + 7) % 8, afterSlot = (startB + m) % 8;
    if (beforeSlot === afterSlot) return null;
    const beforeCell = ringB[beforeSlot], afterCell = ringB[afterSlot];
    const safeOrOff = cell => cell < 0 || s.st[cell] === 0;
    let flagAtEnd;
    if (afterCell === flag && safeOrOff(beforeCell)) flagAtEnd = true;
    else if (beforeCell === flag && safeOrOff(afterCell)) flagAtEnd = false;
    else return null;
    for (let k = 0; k < 8; k++) {
      const cell = ringB[k];
      if (cell < 0 || cell === flag || chain.includes(cell)) continue;
      if (s.st[cell] !== 0) return null;
    }
    const e = flagAtEnd ? chain[m - 1] : chain[0];
    const ringA = Wall2.ring(N, authA.cell);
    // S must sit in a linear segment of A's ring. A fully non-safe ring has
    // no cut, so its two ends can connect around the complement and a
    // contiguous subchain may contain more linear runs than the whole cycle.
    if (!ringA.some(cell => cell < 0 || s.st[cell] === 0)) return null;
    const idx0 = ringA.indexOf(chain[0]);
    if (idx0 < 0) return null;
    let dir = 0;
    for (const candidate of [1, -1]) {
      let ok = true;
      for (let k = 0; k < m; k++)
        if (ringA[((idx0 + candidate * k) % 8 + 8) % 8] !== chain[k]) {
          ok = false; break;
        }
      if (ok) { dir = candidate; break; }
    }
    if (!dir) return null;
    const eIndex = flagAtEnd ? m - 1 : 0;
    const eSlot = ((idx0 + dir * eIndex) % 8 + 8) % 8;
    const outwardDir = flagAtEnd ? dir : -dir;
    const outside = [];
    for (let k = 1; k <= 8 - m; k++) {
      const slot = ((eSlot + outwardDir * k) % 8 + 8) % 8;
      const cell = ringA[slot];
      outside.push({ slot, cell, state: cell < 0 ? 0 : s.st[cell] });
    }
    const runs = [];
    for (let i = 0; i < outside.length; i++) {
      if (outside[i].state === 0) continue;
      let j = i;
      while (j + 1 < outside.length && outside[j + 1].state !== 0) j++;
      runs.push({ start: i, end: j, cells: outside.slice(i, j + 1).map(item => item.cell) });
      i = j;
    }
    const claims = [{ cell: e, val: 0 }];
    const seen = new Set([e]);
    const noCut = runs.length === 1 && runs[0].start === 0 &&
      runs[0].end === outside.length - 1;
    if (!noCut) {
      for (const run of runs) {
        const eSide = run.start === 0;
        const oppositeSide = run.end === outside.length - 1;
        if (oppositeSide && !eSide) continue;
        if (run.cells.some(cell => s.st[cell] === 1)) return null;
        for (const cell of run.cells)
          if (s.st[cell] === -1 && !seen.has(cell)) {
            seen.add(cell); claims.push({ cell, val: 0 });
          }
      }
    }
    claims.sort((x, y) => x.cell - y.cell);
    const reads = [...new Set([authA.cell, authB.cell,
      ...ringA.filter(cell => cell >= 0), ...ringB.filter(cell => cell >= 0)])]
      .sort((x, y) => x - y).map(cell => ({ cell, val: s.st[cell] }));
    return { op: SHARED_CHAIN_SAFE, a: authA, b: authB, chain: chain.slice(),
      flag, e, claims, ringA, ringB, reads };
  }
  function boolBody(claim) {
    const prop = claim?.prop, body = prop?.body;
    return fields(prop, ['theory', 'body']) && prop.theory === 'bool' &&
      fields(body, ['cell', 'val']) && Number.isSafeInteger(body.cell) &&
      (body.val === 0 || body.val === 1) ? body : null;
  }
  function checkSharedChain(ctx, s, request) {
    const { step, claims, premises } = request || {};
    if (!valid(ctx, s) || step?.kind !== 'operator' || step.op !== SHARED_CHAIN_SAFE ||
        !fields(step.args, ['a', 'b', 'chain', 'flag']) ||
        !Array.isArray(step.children) || step.children.length ||
        !Array.isArray(step.premises) || step.premises.length ||
        !Array.isArray(premises) || premises.length ||
        !Array.isArray(step.claims) || !step.claims.length ||
        !Array.isArray(claims) || claims.length !== step.claims.length) return false;
    const info = analyzeSharedChain(ctx, s, step.args);
    if (!info) return false;
    const allowed = new Set(info.claims.map(c => c.cell * 2 + c.val));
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
  function check(ctx, s, request) {
    const { step, claims, premises } = request || {};
    if (step?.op === SHARED_CHAIN_SAFE) return checkSharedChain(ctx, s, request);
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
  function* generateSharedChain(ctx, s) {
    if (!valid(ctx, s) || !Array.isArray(ctx.clues) || !Array.isArray(s.facts)) return;
    const first = 1 + Math.max(0, ...s.facts.filter(f =>
      f.kind === 'prop' && f.scope === s.scope).map(f => f.id));
    let work = SHARED_CHAIN_WORK;
    const seen = new Set(), N = ctx.N;
    for (const sourceB of ctx.clues) {
      if (work-- <= 0) return;
      const authB = authorized(ctx, s, { cell: sourceB?.cell, value: sourceB?.value });
      if (!authB || authB.value < 2) continue;
      const ringB = Wall2.ring(N, authB.cell);
      const stateAt = slot => ringB[slot] < 0 ? 0 : s.st[ringB[slot]];
      const segments = [];
      for (let slot = 0; slot < 8; slot++) {
        if (stateAt(slot) === 0 || stateAt((slot + 7) % 8) !== 0) continue;
        const slots = [];
        for (let k = 0; k < 8 && stateAt((slot + k) % 8) !== 0; k++)
          slots.push((slot + k) % 8);
        segments.push(slots);
      }
      if (segments.length !== 1) continue;
      const segSlots = segments[0];
      if (segSlots.length < 2 || segSlots.length > 7) continue;
      const mineSlots = segSlots.filter(slot => stateAt(slot) === 1);
      if (mineSlots.length !== 1) continue;
      const flagSlot = mineSlots[0];
      if (flagSlot !== segSlots[0] && flagSlot !== segSlots[segSlots.length - 1])
        continue;
      const chainSlots = segSlots.filter(slot => slot !== flagSlot);
      if (chainSlots.length < 1 || chainSlots.length > 6) continue;
      const chain = chainSlots.map(slot => ringB[slot]);
      const flag = ringB[flagSlot];
      if (chain.some(cell => cell < 0) || flag < 0) continue;
      for (const sourceA of ctx.clues) {
        if (work-- <= 0) return;
        if (sourceA?.cell === sourceB?.cell) continue;
        const authA = authorized(ctx, s, { cell: sourceA?.cell, value: sourceA?.value });
        if (!authA || authA.value < 1 || authB.value !== authA.value + 1) continue;
        const args = { a: authA, b: authB, chain: chain.slice(), flag };
        const key = JSON.stringify(args);
        if (seen.has(key)) continue;
        const info = analyzeSharedChain(ctx, s, args);
        if (!info || !info.claims.length) continue;
        seen.add(key);
        yield {
          kind: 'operator', op: SHARED_CHAIN_SAFE, args, premises: [],
          claims: info.claims.map((body, i) => ({ id: first + i,
            prop: { theory: 'bool', body } })), children: [],
        };
      }
    }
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
    yield* generateSharedChain(ctx, s);
  }
  const operators = Object.freeze(Object.fromEntries(
    [ZERO_SAFE, ODD_ARC_FILL, SHARED_CHAIN_SAFE].map(op =>
    [op, Object.freeze({ check, generate(ctx, s) {
      return (function* () {
        for (const step of generate(ctx, s)) if (step.op === op) yield step;
      })();
    } })])));
  return Object.freeze({ ZERO_SAFE, ODD_ARC_FILL, SHARED_CHAIN_SAFE, handles, analyze,
    analyzeSharedChain, check, generate, operators,
    extension: Object.freeze({ operators }),
    budgets: Object.freeze({ sources: SOURCE_WORK, sharedChain: SHARED_CHAIN_WORK }) });
});
