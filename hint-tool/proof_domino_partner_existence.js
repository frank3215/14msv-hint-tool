/* [D] partner-edge coverage existence (min 1).
 *
 * Rule [D]: every mine has exactly one orthogonal mine neighbour (its partner).
 *
 * Given a currently checked count-positive fact for a nonempty group A
 * (side 'min' or 'exact', value >= 1) and an arbitrary nonempty group B
 * (B need not be a subset of A and has no fixed shape/size), if every
 * locally feasible partner of every x in A\B lies in B, then B contains at
 * least one mine.  This is a direct existence witness: a mine in A has a
 * unique orthogonal partner under [D]; the pair passes through A, hence
 * through B.  No ceil/multiplicity formula, no B-source clue number, and no
 * fixed group size are used.
 *
 * P(x) is local to the consulted neighbourhood only:
 *   safe cell        -> empty
 *   known mine       -> |K|>=2 empty; |K|=1 K; |K|=0 unknown orth y with K(y)={x}
 *   unknown cell     -> |K|>=2 empty; |K|=1 {M} (or empty if K(M)!=empty
 *                       because M is already paired); |K|=0 unknown orth y
 *                       with K(y)=empty
 * where K(z) is the set of orthogonal known-mine neighbours of z.
 * Reads are recorded only for known cells actually consulted while computing
 * P(x) for x in A\B; there is no whole-board validDominoState scan.
 *
 * Module interface (UMD):
 *   Node:    module.exports = factory(require('./engine.js'))
 *   Browser: root.HintProofDominoPartnerExistence = factory(root.HintEngine)
 * Exports:
 *   OPERATOR ('count.domino-partner-existence')
 *   partnersWithSupport(st, N, x) -> {partners:number[], support:Set<number>} | null
 *   feasiblePartners(st, N, x)    -> number[]
 *   check(ctx, snapshot, request) -> {reads:[{cell,val}]} | false
 *   generate(ctx, snapshot, objective) -> iterator of candidate steps/bundles
 *   operator ({check, generate}), operators ({[OPERATOR]: operator})
 *
 * Search-layer generate (not a completeness claim; check accepts arbitrary B):
 *   - A candidates are existing positive count facts plus count-positive A
 *     derived from visible clue/source exact counts minus a contained upper/
 *     exact count using the existing count.remainder step (bounded at 8).
 *   - B candidates reuse current-scope clue/count-group intersections A∩G,
 *     P(x) seeds (including cells outside A), direct clue/count groups, and
 *     bounded partner closure (MAX_CLOSURE_STEPS=8); at most MAX_CANDIDATES=32
 *     candidates per call are yielded.  Group-contained candidates are kept
 *     first; a derived A with no group-contained candidate may keep up to two
 *     bounded outside-group candidates so B is never restricted to B⊆A.
 *   - When an exact value-1 count source contains B, the existing
 *     bool.unique-intersection step is appended as a search-layer candidate
 *     bundle.  Every bundled step is still replayed and checked by the public
 *     certificate pipeline; no coordinates, clue cells, or goal-specific proof
 *     steps are hard-coded.  Search caps are listed here, not in check/math.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'));
  else root.HintProofDominoPartnerExistence = factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';

  const OPERATOR = 'count.domino-partner-existence';
  const UNKNOWN = -1;
  const SAFE = 0;
  const MINE = 1;
  // Search-layer candidate caps (never used by check / mathematics).
  const MAX_CLOSURE_STEPS = 8;
  const MAX_CANDIDATES = 32;

  const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const emptyArgs = args => plain(args) && Object.keys(args).length === 0;
  const sorted = cells => cells.slice().sort((a, b) => a - b);
  const uniqueSorted = cells => [...new Set(cells)].sort((a, b) => a - b);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, i) => cell === b[i]);
  const validCells = (cells, n) => Array.isArray(cells) && cells.length > 0 &&
    cells.every(cell => Number.isInteger(cell) && cell >= 0 && cell < n) &&
    new Set(cells).size === cells.length;

  function cellsOf(value) {
    const st = value && typeof value === 'object' && 'st' in value ? value.st : value;
    return st && (Array.isArray(st) || ArrayBuffer.isView(st)) ? st : null;
  }

  function snapshotOf(value, facts = []) {
    const st = cellsOf(value);
    if (!st || !Array.isArray(facts)) return null;
    if (value && typeof value === 'object' && 'facts' in value && !Array.isArray(value.facts)) return null;
    return {
      st,
      facts: value && typeof value === 'object' && Array.isArray(value.facts) ? value.facts : facts,
      scope: value && typeof value === 'object' && typeof value.scope === 'string' ? value.scope : 'root',
      version: value && typeof value === 'object' && value.version !== undefined ? value.version : 2,
    };
  }

  function readState(st, cell) {
    const value = st[cell];
    return value === UNKNOWN || value === SAFE || value === MINE ? value : undefined;
  }

  // Local feasible partners P(x) with exact consulted support.
  // Every real [D] partner of x is in partners; no whole-board scan is done.
  function partnersWithSupport(st, N, x) {
    const n = N * N;
    if (!Number.isInteger(x) || x < 0 || x >= n) return null;
    const support = new Set();
    const read = cell => {
      const value = readState(st, cell);
      if (value === undefined) return undefined;
      support.add(cell);
      return value;
    };
    const value = read(x);
    if (value === undefined) return null;
    if (value === SAFE) return { partners: [], support };
    const neighbors = E.orthNeighbors(N, x).slice().sort((a, b) => a - b);
    const known = [];
    for (const y of neighbors) {
      const v = read(y);
      if (v === undefined) return null;
      if (v === MINE) known.push(y);
    }
    if (value === MINE) {
      if (known.length >= 2) return { partners: [], support };
      if (known.length === 1) return { partners: known.slice(), support };
      const partners = [];
      for (const y of neighbors) {
        if (st[y] !== UNKNOWN) continue;
        const ky = [];
        for (const z of E.orthNeighbors(N, y)) {
          const v = read(z);
          if (v === undefined) return null;
          if (v === MINE) ky.push(z);
        }
        if (ky.length === 1 && ky[0] === x) partners.push(y);
      }
      return { partners, support };
    }
    // value === UNKNOWN
    if (known.length >= 2) return { partners: [], support };
    if (known.length === 1) {
      const M = known[0];
      let paired = false;
      for (const z of E.orthNeighbors(N, M)) {
        const v = read(z);
        if (v === undefined) return null;
        if (v === MINE && z !== x) paired = true;
      }
      return { partners: paired ? [] : [M], support };
    }
    const partners = [];
    for (const y of neighbors) {
      if (st[y] !== UNKNOWN) continue;
      const ky = [];
      for (const z of E.orthNeighbors(N, y)) {
        const v = read(z);
        if (v === undefined) return null;
        if (v === MINE) ky.push(z);
      }
      if (ky.length === 0) partners.push(y);
    }
    return { partners, support };
  }

  function feasiblePartners(st, N, x) {
    const info = partnersWithSupport(st, N, x);
    return info ? info.partners.slice() : null;
  }

  function check(ctx, snapshot, request) {
    if (!ctx || ctx.domino !== true || !Number.isInteger(ctx.N) || ctx.N < 1) return false;
    const n = ctx.N * ctx.N;
    const snap = snapshotOf(snapshot);
    if (!snap || snap.st.length !== n) return false;
    const { step, claims, premises } = request || {};
    if (!step || step.kind !== 'operator' || step.op !== OPERATOR) return false;
    if (!emptyArgs(step.args)) return false;
    if (!Array.isArray(step.children) || step.children.length) return false;
    if (!Array.isArray(step.premises) || step.premises.length !== 1) return false;
    if (!Array.isArray(premises) || premises.length !== 1) return false;
    const premise = premises[0], fact = premise && premise.fact;
    if (!fact || !validCells(fact.cells, n)) return false;
    if (!['min', 'exact'].includes(fact.side) || !Number.isInteger(fact.value) ||
        fact.value < 1 || fact.value > fact.cells.length) return false;
    if (!Array.isArray(step.claims) || step.claims.length !== 1 ||
        !Array.isArray(claims) || claims.length !== 1) return false;
    const rawClaim = step.claims[0], resolvedClaim = claims[0];
    if (!rawClaim || !resolvedClaim || rawClaim.id !== resolvedClaim.id) return false;
    const rawProp = rawClaim.prop, q = resolvedClaim.prop;
    if (!plain(rawProp) || rawProp.theory !== 'count' || !plain(rawProp.body)) return false;
    if (!q || q.theory !== 'count' || !plain(q.body)) return false;
    if (rawProp.body.side !== 'min' || rawProp.body.value !== 1) return false;
    if (q.body.side !== 'min' || q.body.value !== 1) return false;
    const A = sorted(fact.cells), B = q.body.cells;
    if (!validCells(A, n) || !validCells(B, n) || !validCells(rawProp.body.cells, n)) return false;
    if (!sameCells(sorted(rawProp.body.cells), sorted(B))) return false;
    const Bset = new Set(B), consulted = new Set();
    for (const x of A) {
      if (Bset.has(x)) continue;
      const info = partnersWithSupport(snap.st, ctx.N, x);
      if (!info) return false;
      for (const cell of info.support) consulted.add(cell);
      if (!info.partners.every(y => Bset.has(y))) return false;
    }
    const reads = [...consulted]
      .filter(cell => snap.st[cell] !== UNKNOWN)
      .sort((a, b) => a - b)
      .map(cell => ({ cell, val: snap.st[cell] }));
    return { reads };
  }

  function factContent(fact) {
    if (!plain(fact)) return null;
    if (fact.kind === 'bound') {
      const body = plain(fact.content) ? fact.content : fact.bound;
      return plain(body) ? body : null;
    }
    if (fact.kind === 'prop') {
      const content = fact.content;
      if (!plain(content) || content.theory !== 'count' || !plain(content.body)) return null;
      return content.body;
    }
    return null;
  }

  function countBody(body, n) {
    if (!plain(body) || !validCells(body.cells, n) ||
        !['min', 'max', 'exact'].includes(body.side) || !Number.isInteger(body.value) ||
        body.value < 0 || body.value > body.cells.length) return null;
    return { cells: sorted(body.cells), side: body.side, value: body.value };
  }

  function positivePremise(fact, n) {
    const body = factContent(fact);
    if (!body) return null;
    const parsed = countBody(body, n);
    if (!parsed || !['min', 'exact'].includes(parsed.side) || parsed.value < 1) return null;
    return parsed;
  }

  function groupOfFact(fact, n) {
    const body = factContent(fact);
    if (!body || !validCells(body.cells, n)) return null;
    return sorted(body.cells);
  }

  function refOf(fact) {
    return { kind: fact.kind || 'prop', scope: fact.scope, id: fact.id };
  }

  function covers(st, N, A, B) {
    const Bset = new Set(B);
    for (const x of A) {
      if (Bset.has(x)) continue;
      const info = partnersWithSupport(st, N, x);
      if (!info) return false;
      if (!info.partners.every(y => Bset.has(y))) return false;
    }
    return true;
  }

  function isSuperset(B, A) {
    const set = new Set(B);
    return A.every(cell => set.has(cell));
  }

  // Project a count source to currently unknown cells (search-layer helper).
  function projectBody(body, st) {
    if (!plain(body) || !Array.isArray(body.cells) || !['min', 'max', 'exact'].includes(body.side) ||
        !Number.isInteger(body.value)) return null;
    const cells = [], known = [];
    for (const cell of body.cells) {
      if (!Number.isInteger(cell) || cell < 0 || cell >= st.length) return null;
      if (st[cell] === UNKNOWN) cells.push(cell);
      else if (st[cell] === MINE) known.push(cell);
      else if (st[cell] !== SAFE) return null;
    }
    let value = body.value - known.length;
    if (body.side === 'exact' && (value < 0 || value > cells.length)) return null;
    if (body.side === 'min') { value = Math.max(0, value); if (value > cells.length) return null; }
    if (body.side === 'max') { value = Math.min(cells.length, value); if (value < 0) return null; }
    if (!cells.length) return null;
    return { cells: sorted(cells), side: body.side, value };
  }

  // Same set condition as bool.unique-intersection, for bounded search bundling.
  function uniqueIntersectionCore(facts, v) {
    if (![0, 1].includes(v) || !Array.isArray(facts) || facts.length < 2 ||
        facts.some(fact => !fact || !Array.isArray(fact.cells) || !fact.cells.length)) return null;
    const [whole, ...parts] = facts;
    if (whole.side !== 'exact' || whole.value !== (v ? 1 : whole.cells.length - 1)) return null;
    const domain = new Set(whole.cells);
    if (parts.some(fact => !fact.cells.every(cell => domain.has(cell)) ||
        !(v ? fact.side !== 'max' && fact.value >= 1 : fact.side !== 'min' && fact.value < fact.cells.length))) return null;
    const common = whole.cells.filter(cell => parts.every(part => part.cells.includes(cell)));
    if (!common.length) return null;
    return {
      common,
      items: whole.cells.flatMap(cell => common.includes(cell) ?
        (common.length === 1 ? [{ cell, val: v }] : []) : [{ cell, val: 1 - v }]),
    };
  }

  function* generate(ctx, value, objective) {
    if (!ctx || ctx.domino !== true || !Number.isInteger(ctx.N) || ctx.N < 1) return;
    const snap = snapshotOf(value);
    const N = ctx.N, n = N * N;
    if (!snap || snap.version !== 2 || !snap.st || snap.st.length !== n) return;
    const st = snap.st;
    const facts = snap.facts || [];
    const currentProps = facts.filter(fact => fact.kind === 'prop' && fact.scope === snap.scope);
    const baseId = 1 + Math.max(0, ...currentProps.map(fact => Number.isInteger(fact.id) ? fact.id : 0));

    const clueGroups = [];
    const factGroups = [];
    for (const fact of facts) {
      const group = groupOfFact(fact, n);
      if (group && group.length) factGroups.push(group);
    }
    const insideAnyGroup = cells => clueGroups.some(group => cells.every(cell => group.includes(cell))) ||
      factGroups.some(group => cells.every(cell => group.includes(cell)));

    // Visible count sources (clues or published facts), projected to unknown cells.
    const sources = [];
    const seenSources = new Set();
    for (const clue of ctx.clues || []) {
      const neighbors = Array.isArray(ctx.adj && ctx.adj[clue.cell]) ? ctx.adj[clue.cell] : [];
      const group = sorted(neighbors.filter(cell => st[cell] === UNKNOWN));
      if (group.length) clueGroups.push(group);
      const knownMines = neighbors.filter(cell => st[cell] === MINE).length;
      const value = clue.value - knownMines;
      if (!Number.isInteger(value) || value < 0 || value > group.length || !group.length) continue;
      const key = 'clue:' + clue.cell;
      if (seenSources.has(key)) continue;
      seenSources.add(key);
      sources.push({ ref: { kind: 'clue', cell: clue.cell }, cells: group, side: 'exact', value, kind: 'clue' });
    }
    for (const fact of facts) {
      const body = factContent(fact);
      if (!body) continue;
      const projected = projectBody(body, st);
      if (!projected) continue;
      const ref = refOf(fact);
      const key = JSON.stringify(ref);
      if (seenSources.has(key)) continue;
      seenSources.add(key);
      sources.push({ ref, ...projected, kind: 'fact' });
    }

    const bcands = (A, isClueGroup) => {
      const partnerInfo = new Map();
      const getPartners = x => {
        if (!partnerInfo.has(x)) partnerInfo.set(x, partnersWithSupport(st, N, x));
        return partnerInfo.get(x);
      };
      const closure = seed => {
        let B = uniqueSorted(seed);
        if (!B.length) return null;
        const maxSize = Math.min(n, A.length + 8);
        for (let step = 0; step <= MAX_CLOSURE_STEPS; step++) {
          let changed = false;
          for (const x of A) {
            if (B.includes(x)) continue;
            const info = getPartners(x);
            if (!info) return null;
            for (const y of info.partners) {
              if (!B.includes(y)) {
                B.push(y);
                changed = true;
              }
            }
            if (B.length > maxSize) return null;
          }
          if (!changed) return uniqueSorted(B);
        }
        return null;
      };
      const local = new Map();
      const add = (B, priority, source) => {
        if (!B || !B.length) return;
        const cellsB = uniqueSorted(B);
        if (!validCells(cellsB, n) || isSuperset(cellsB, A)) return;
        if (!covers(st, N, A, cellsB)) return;
        const inside = insideAnyGroup(cellsB);
        const key = cellsB.join(',');
        const existing = local.get(key);
        if (!existing || existing.priority > priority ||
            (existing.priority === priority && inside && !existing.inside))
          local.set(key, { B: cellsB, priority, source, inside });
      };
      // 0) Clue-neighbourhood intersections.
      for (const group of clueGroups) add(A.filter(cell => group.includes(cell)), 0, 'clue-intersection');
      // 1) P(x) seeds (possibly outside A).
      const seeds = [];
      for (const x of A) {
        const info = getPartners(x);
        if (!info || !info.partners.length) continue;
        const seed = uniqueSorted(info.partners);
        if (!insideAnyGroup(seed) && isClueGroup) continue;
        seeds.push(seed);
        add(seed, 1, 'partner-seed');
      }
      // 2) Published count-group intersections.
      for (const group of factGroups) add(A.filter(cell => group.includes(cell)), 2, 'count-intersection');
      // 3) Existing clue/count groups directly.
      for (const group of clueGroups) add(group, 3, 'clue-group');
      for (const group of factGroups) add(group, 3, 'count-group');
      // 4) Bounded partner closure.
      for (const group of clueGroups) {
        const seed = A.filter(cell => group.includes(cell));
        if (!seed.length) continue;
        const closed = closure(seed);
        if (closed) add(closed, 4, 'closure');
      }
      for (const seed of seeds) {
        const closed = closure(seed);
        if (closed) add(closed, 4, 'closure');
      }
      const localValues = [...local.values()];
      const insideValues = localValues.filter(item => item.inside);
      const chosen = insideValues.length ? insideValues : (isClueGroup ? [] : localValues.slice(0, 2));
      return chosen.sort((a, b) => a.priority - b.priority || a.B.length - b.B.length ||
        a.B.join(',').localeCompare(b.B.join(',')));
    };

    const aCandidates = [];
    const seenA = new Set();
    for (const fact of facts) {
      const premise = positivePremise(fact, n);
      if (!premise) continue;
      const key = 'fact:' + JSON.stringify(refOf(fact));
      if (seenA.has(key)) continue;
      seenA.add(key);
      aCandidates.push({
        A: premise.cells, premiseRef: refOf(fact), prefix: [],
        newId: baseId, derived: false,
      });
    }

    // Search-layer derivation of a count-positive A from visible count sources:
    // whole exact count minus a contained upper/exact count via standard
    // count.remainder.  This only proposes candidate steps; replay checks them.
    const derivedSeen = new Set();
    let derivedCount = 0;
    for (const whole of sources) {
      if (derivedCount >= 8) break;
      if (whole.side !== 'exact' || whole.value < 1) continue;
      for (const part of sources) {
        if (derivedCount >= 8) break;
        if (part === whole || !['max', 'exact'].includes(part.side)) continue;
        if (!part.cells.every(cell => whole.cells.includes(cell))) continue;
        if (part.cells.length >= whole.cells.length) continue;
        const partSet = new Set(part.cells);
        const A = whole.cells.filter(cell => !partSet.has(cell));
        const value = whole.value - part.value;
        if (value < 1 || value > A.length) continue;
        const side = part.side === 'exact' ? 'exact' : 'min';
        const bodyKey = side + ':' + value + ':' + A.join(',');
        if (derivedSeen.has(bodyKey)) continue;
        if (facts.some(fact => {
          const positive = positivePremise(fact, n);
          return positive && positive.side === side && positive.value === value && sameCells(positive.cells, A);
        })) continue;
        derivedSeen.add(bodyKey);
        const remStep = {
          kind: 'operator', op: 'count.remainder', premises: [whole.ref, part.ref], args: {},
          children: [], claims: [{ id: baseId, prop: { theory: 'count', body: { cells: A.slice(), side, value } } }],
        };
        aCandidates.push({
          A, premiseRef: { kind: 'prop', scope: snap.scope, id: baseId },
          prefix: [remStep], newId: baseId + 1, derived: true,
        });
        derivedCount++;
      }
    }

    const bundled = [], plain = [], seenCandidates = new Set();
    for (const a of aCandidates) {
      const A = a.A;
      const isClueGroup = clueGroups.some(group => sameCells(group, A));
      const list = bcands(A, isClueGroup);
      for (const b of list) {
        const B = b.B;
        const newStep = {
          kind: 'operator', op: OPERATOR, premises: [a.premiseRef], args: {},
          claims: [{ id: a.newId, prop: { theory: 'count', body: { cells: B.slice(), side: 'min', value: 1 } } }],
          children: [],
        };
        let foundBundle = false;
        for (const base of sources) {
          if (base.side !== 'exact' || base.value !== 1) continue;
          if (!B.every(cell => base.cells.includes(cell))) continue;
          const result = uniqueIntersectionCore([
            { cells: base.cells, side: 'exact', value: 1 },
            { cells: B, side: 'min', value: 1 },
          ], 1);
          if (!result || !result.items.length) continue;
          const items = result.items.slice().sort((u, v) => u.cell - v.cell || u.val - v.val);
          const uniqueStep = {
            kind: 'operator', op: 'bool.unique-intersection',
            premises: [base.ref, { kind: 'prop', scope: snap.scope, id: a.newId }],
            args: { val: 1 }, children: [],
            claims: items.map((item, i) => ({
              id: a.newId + 1 + i,
              prop: { theory: 'bool', body: { cell: item.cell, val: item.val } },
            })),
          };
          const steps = a.prefix.concat([newStep, uniqueStep]);
          const sig = JSON.stringify(steps);
          if (seenCandidates.has(sig)) continue;
          seenCandidates.add(sig);
          const targetMatch = !!(objective && objective.target &&
            items.some(item => item.cell === objective.target.cell && item.val === objective.target.value));
          bundled.push({ steps, provider: 'count.domino-partner-existence',
            priority: b.priority, targetMatch, size: steps.length, cells: B.join(',') });
          foundBundle = true;
        }
        if (!a.derived) {
          const sig = JSON.stringify([newStep]);
          if (!seenCandidates.has(sig)) {
            seenCandidates.add(sig);
            plain.push({ step: newStep, priority: b.priority, cells: B.join(','), targetMatch: false });
          }
        } else if (!foundBundle) {
          const steps = a.prefix.concat([newStep]);
          const sig = JSON.stringify(steps);
          if (!seenCandidates.has(sig)) {
            seenCandidates.add(sig);
            bundled.push({ steps, provider: 'count.domino-partner-existence',
              priority: b.priority, targetMatch: false, size: steps.length, cells: B.join(',') });
          }
        }
      }
    }

    bundled.sort((a, b) => Number(b.targetMatch) - Number(a.targetMatch) ||
      a.priority - b.priority || a.size - b.size ||
      a.cells.length - b.cells.length || a.cells.localeCompare(b.cells));
    plain.sort((a, b) => a.priority - b.priority ||
      a.cells.length - b.cells.length || a.cells.localeCompare(b.cells));
    let yielded = 0;
    for (const item of bundled) {
      if (yielded >= MAX_CANDIDATES) return;
      yielded++;
      yield { steps: item.steps, provider: item.provider };
    }
    for (const item of plain) {
      if (yielded >= MAX_CANDIDATES) return;
      yielded++;
      yield item.step;
    }
  }

  const operator = Object.freeze({ check, generate });
  const operators = Object.freeze({ [OPERATOR]: operator });

  return Object.freeze({
    OPERATOR,
    partnersWithSupport,
    feasiblePartners,
    check,
    generate,
    operator,
    operators,
  });
});
