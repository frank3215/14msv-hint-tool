/* [B] direct recipes for equal-line-floor certificates.
 *
 * The recipe proposes sequences of existing public atoms. It does not own a
 * checker, mutate a caller state, read a total, or know which clue combination
 * is expected. Each proposed atomic step is replayed through the public
 * inspector on a temporary proof state; only states accepted by that
 * inspector enter the frontier.
 *
 * Budgets below bound discovery work only. The floor theorem and its checker
 * have variable board size, line length, line count, group size, and lower
 * bound b, with no mathematical upper limit.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(
      require('./proof_state.js'),
      require('./proof_composition.js'),
      require('./proof_balance_equal_line_floor.js')
    );
  else
    root.HintProofBalanceEqualLineFloorRecipes = factory(
      root.HintProofState,
      root.HintProofComposition,
      root.HintProofBalanceEqualLineFloor
    );
})(typeof self !== 'undefined' ? self : this, function (State, Composition, Floor) {
  'use strict';

  const VARIANT = 'b-equal-line-floor';
  const UNKNOWN = -1;
  const SAFE = 0;
  const MINE = 1;
  const BUDGETS = Object.freeze({
    states: 640,
    steps: 12,
    work: 65536,
    candidates: 2,
  });

  const clone = value => value === undefined ? undefined : JSON.parse(JSON.stringify(value));
  const sorted = cells => cells.slice().sort((a, b) => a - b);
  const refOf = fact => ({ kind: fact.kind || 'prop', scope: fact.scope, id: fact.id });
  const refKey = ref => JSON.stringify([ref?.kind || 'prop', ref?.scope, ref?.id]);
  const lower = body => body.side === 'min' || body.side === 'exact';
  const upper = body => body.side === 'max' || body.side === 'exact';
  const exact = body => body.side === 'exact';
  const countProp = body => ({ theory: 'count', body: {
    cells: sorted(body.cells), side: body.side, value: body.value,
  } });
  const countKey = body => JSON.stringify(['count', sorted(body.cells), body.side, body.value]);
  const boolProp = (cell, val) => ({ theory: 'bool', body: { cell, val } });

  function validBody(body, n) {
    return !!body && Array.isArray(body.cells) && body.cells.length > 0 &&
      body.cells.length <= n && body.cells.every((cell, i) =>
        Number.isInteger(cell) && cell >= 0 && cell < n &&
        (!i || body.cells[i - 1] < cell)) &&
      ['min', 'max', 'exact'].includes(body.side) &&
      Number.isInteger(body.value) && body.value >= 0 && body.value <= body.cells.length;
  }

  function factBody(fact, n) {
    if (!fact) return null;
    if (fact.kind === 'prop') {
      if (fact.content?.theory !== 'count') return null;
      const body = fact.content.body;
      return validBody(body, n) ? {
        cells: body.cells.slice(), side: body.side, value: body.value,
      } : null;
    }
    if (fact.kind === 'bound') {
      const body = fact.content || fact.bound;
      return validBody(body, n) ? {
        cells: body.cells.slice(), side: body.side, value: body.value,
      } : null;
    }
    return null;
  }

  function countFacts(snapshot) {
    return snapshot.facts.flatMap(fact => {
      const body = factBody(fact, snapshot.st.length);
      return body ? [{ fact, ref: refOf(fact), body }] : [];
    });
  }

  function unionDisjoint(bodies) {
    const seen = new Set(), out = [];
    for (const body of bodies)
      for (const cell of body.cells) {
        if (seen.has(cell)) return null;
        seen.add(cell);
        out.push(cell);
      }
    return sorted(out);
  }

  function sameCells(a, b) {
    return a.length === b.length && a.every((cell, i) => cell === b[i]);
  }

  function nextPropId(state) {
    return State.nextId(state, 'prop');
  }

  function atomStep(state, op, premises, props, args = {}) {
    const id = nextPropId(state);
    return {
      kind: 'operator',
      op,
      premises: clone(premises || []),
      args: clone(args || {}),
      claims: props.map((prop, index) => ({ id: id + index, prop: clone(prop) })),
      children: [],
    };
  }

  function initialSnapshot(ctx, snapshot, options) {
    if (options?.state) {
      if (!State.matchesContext(ctx, options.state)) return null;
      const current = State.snapshot(options.state);
      if (!current || current.version !== 2 || !sameCells(current.st, snapshot.st)) return null;
      return options.state;
    }
    if (snapshot.facts.length) return null;
    return State.createState(ctx, snapshot.st, {
      scope: snapshot.scope || 'root',
      version: snapshot.version || 2,
    });
  }

  function defaultInspector(registry) {
    let Ops = null;
    if (typeof module === 'object' && module.exports)
      Ops = require('./proof_operators.js');
    else if (typeof globalThis !== 'undefined')
      Ops = globalThis.HintProofOperators;
    if (!Ops || typeof Ops.createInspector !== 'function')
      throw new Error('Missing public operator inspector for equal-line-floor recipes');
    return Ops.createInspector(registry || Composition.registry);
  }

  function limitsFrom(options) {
    const limits = { ...BUDGETS, ...(options?.budgets || {}) };
    for (const key of Object.keys(BUDGETS))
      if (!Number.isSafeInteger(limits[key]) || limits[key] < 0)
        throw new Error('Invalid equal-line-floor recipe budget: ' + key);
    return limits;
  }

  function validContext(ctx, snapshot) {
    const mixed = ['multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e', 'snake',
      'domino', 'quad', 'triple', 'conn', 'outside'];
    return Floor.guard(ctx) && !mixed.some(flag => ctx[flag] === true) &&
      !!snapshot && snapshot.version === 2 &&
      Array.isArray(snapshot.st) && snapshot.st.length === ctx.N * ctx.N &&
      snapshot.st.every(value => value === UNKNOWN || value === SAFE || value === MINE) &&
      Array.isArray(snapshot.facts);
  }

  function candidateSteps(ctx, node, objective, limits, stats) {
    const { state, snapshot } = node;
    const n = snapshot.st.length;
    const next = nextPropId(state);
    const facts = countFacts(snapshot);
    const existing = new Set(facts.map(item => countKey(item.body)));
    const out = [];
    const push = (step, kind, rank = 0) => {
      if (out.length >= limits.work - stats.work) return;
      out.push({ step, kind, rank });
    };

    // Only authorized clue evidence enters the search.
    for (const clue of ctx.clues || []) {
      if (!Number.isInteger(clue?.cell) || !Number.isInteger(clue?.value) ||
          snapshot.st[clue.cell] !== SAFE) continue;
      const around = ctx.adj?.[clue.cell] || [];
      const cells = sorted(around.filter(cell => snapshot.st[cell] === UNKNOWN));
      const flags = around.filter(cell => snapshot.st[cell] === MINE).length;
      const value = clue.value - flags;
      const body = { cells, side: 'exact', value };
      if (!validBody(body, n) || existing.has(countKey(body))) continue;
      existing.add(countKey(body));
      push(atomStep(state, 'count.source',
        [{ kind: 'clue', cell: clue.cell, value: clue.value }],
        [countProp(body)]), 'source', 20);
    }

    // Sum any disjoint published count facts with the same direction.
    for (let i = 0; i < facts.length; i++)
      for (let j = i + 1; j < facts.length; j++) {
        const a = facts[i], b = facts[j];
        if (a.body.side !== b.body.side) continue;
        if (a.body.side === 'exact' ? !exact(b.body) :
            a.body.side === 'min' ? !lower(b.body) : !upper(b.body)) continue;
        const cells = unionDisjoint([a.body, b.body]);
        if (!cells) continue;
        const body = { cells, side: a.body.side, value: a.body.value + b.body.value };
        if (!validBody(body, n) || existing.has(countKey(body))) continue;
        existing.add(countKey(body));
        push(atomStep(state, 'count.sum', [a.ref, b.ref], [countProp(body)]),
          'sum', 10);
      }

    // Difference a smaller exact group from a larger published group.
    for (const whole of facts) for (const part of facts) {
      if (whole === part || part.body.cells.length >= whole.body.cells.length ||
          !part.body.cells.every(cell => whole.body.cells.includes(cell))) continue;
      const cells = whole.body.cells.filter(cell => !part.body.cells.includes(cell));
      if (!cells.length) continue;
      const results = [];
      if (exact(whole.body) && exact(part.body))
        results.push({ side: 'exact', value: whole.body.value - part.body.value });
      else {
        if (lower(whole.body) && upper(part.body))
          results.push({ side: 'min', value: whole.body.value - part.body.value });
        if (upper(whole.body) && lower(part.body))
          results.push({ side: 'max', value: whole.body.value - part.body.value });
      }
      for (const result of results) {
        const body = { cells, side: result.side, value: result.value };
        if (!validBody(body, n) || existing.has(countKey(body))) continue;
        existing.add(countKey(body));
        push(atomStep(state, 'count.remainder', [whole.ref, part.ref],
          [countProp(body)]), 'remainder', 5);
      }
    }

    // The independent new atom proposes its own legal cover/line choices.
    const target = objective?.target || ctx.target;
    for (const step of Floor.generate(ctx, snapshot, objective)) {
      const prepared = clone(step);
      prepared.claims[0].id = next;
      const line = prepared.args?.line;
      const containsTarget = Number.isInteger(target?.cell) && line &&
        (line.kind === 'row'
          ? Math.floor(target.cell / ctx.N) === line.index
          : target.cell % ctx.N === line.index);
      // Goal-directed discovery keeps only lines that can publish a fact
      // about the requested unknown cell. The atom/checker itself accepts
      // every board line without this search preference.
      if (containsTarget) push(prepared, 'floor', 0);
    }

    // Existing count.fill atom materializes every fully forced group.
    for (const item of facts) {
      const p = State.projectKnown(item.body, snapshot);
      if (!p || p.conflict || !p.cells.length) continue;
      const val = lower(p) && p.value === p.cells.length ? MINE :
        upper(p) && p.value === 0 ? SAFE : -1;
      if (val === -1) continue;
      push(atomStep(state, 'count.fill', [item.ref],
        p.cells.map(cell => boolProp(cell, val))), 'fill', 1);
    }

    out.sort((a, b) => a.rank - b.rank);
    return out;
  }

  function nodeScore(snapshot, target, steps) {
    if (snapshot.st[target.cell] !== UNKNOWN) return -1e12;
    let score = steps.length * 1000;
    const facts = countFacts(snapshot);
    let progress = 0;
    for (const item of facts) {
      const p = State.projectKnown(item.body, snapshot);
      if (!p || p.conflict) continue;
      if (!p.cells.includes(target.cell)) continue;
      if (p.side !== 'max' && p.value > 0) {
        const ready = p.cells.length === 1 ? 7000 : 0;
        progress = Math.max(progress,
          4000 + ready + 100 * p.value - 20 * p.cells.length);
      } else if (p.side !== 'min' && p.value === 0) {
        progress = Math.max(progress, 7000);
      }
    }
    return score - progress;
  }

  function readerPendingFor(steps, scope = 'root') {
    const bodies = new Map();
    const key = ref => refKey(ref);
    for (const step of steps) for (const claim of step.claims || [])
      if (claim.prop?.theory === 'count')
        bodies.set(key({ kind: 'prop', scope, id: claim.id }), claim.prop.body);
    for (const step of steps) {
      if (step.op !== Floor.OPERATOR) continue;
      const m = step.args?.cover?.length || 0;
      const claim = step.claims?.[0]?.prop?.body;
      if (!claim) continue;
      const premise = bodies.get(key(step.premises?.[0]));
      const b = premise?.value ?? claim.value;
      const floor = premise ? Math.ceil(b / m) : claim.value;
      // Match the deliberately small human diagram budget in the independent
      // view.  The atom and checker remain unbounded; recipes outside this
      // budget still produce certificates and mark a dedicated human view as
      // pending review.
      if (m > 4 || b > 16 || floor > 4) return true;
    }
    return false;
  }

  function minimizeSequence(ctx, initialState, steps, target, inspect) {
    const scope = State.snapshot(initialState)?.scope || 'root';
    const stepKey = ref => JSON.stringify([ref?.kind || 'prop', ref?.scope, ref?.id]);
    const claimRef = claim => ({ kind: 'prop', scope, id: claim.id });
    const producers = new Map();
    for (let index = 0; index < steps.length; index++)
      for (const claim of steps[index].claims || [])
        producers.set(stepKey(claimRef(claim)), index);
    const keep = new Set(), pending = [steps.length - 1];
    while (pending.length) {
      const index = pending.pop();
      if (index < 0 || keep.has(index)) continue;
      keep.add(index);
      for (const premise of steps[index].premises || []) {
        const producer = producers.get(stepKey(premise));
        if (producer !== undefined) pending.push(producer);
      }
    }
    let nextId = State.nextId(initialState, 'prop');
    const remap = new Map(), kept = [];
    for (let index = 0; index < steps.length; index++) {
      if (!keep.has(index)) continue;
      const source = clone(steps[index]);
      source.premises = (source.premises || []).map(premise => {
        const mapped = remap.get(stepKey(premise));
        return mapped ? clone(mapped) : clone(premise);
      });
      source.claims = (source.claims || []).map(claim => {
        const oldRef = claimRef(claim);
        const newRef = { kind: 'prop', scope, id: nextId++ };
        remap.set(stepKey(oldRef), newRef);
        return { ...clone(claim), id: newRef.id };
      });
      kept.push(source);
    }
    let preview = initialState;
    for (const step of kept) {
      const effect = inspect(ctx, preview, clone(step));
      if (!effect) return null;
      preview = State.commitChecked(preview, effect);
      if (!preview) return null;
    }
    return State.snapshot(preview)?.st[target.cell] === UNKNOWN ? null : kept;
  }

  function* generate(ctx, snapshot, objective, options = {}) {
    if (!validContext(ctx, snapshot)) return;
    const targetValue = objective?.target || ctx.target;
    if (!targetValue || !Number.isInteger(targetValue.cell) ||
        snapshot.st[targetValue.cell] !== UNKNOWN) return;
    const target = { cell: targetValue.cell };
    const limits = limitsFrom(options);
    const stats = options.stats || {};
    Object.assign(stats, {
      states: 0, accepted: 0, work: 0, candidates: 0, stopReason: 'running',
    });
    if (!limits.candidates) { stats.stopReason = 'candidate-limit'; return; }
    const registry = options.registry || Composition.registry;
    const inspect = options.inspect || defaultInspector(registry);
    let initial = initialSnapshot(ctx, snapshot, options);
    if (!initial) return;
    const initialSnap = State.snapshot(initial);
    if (!initialSnap || initialSnap.st[target.cell] !== UNKNOWN) return;

    let sequence = 0;
    const queue = [{
      state: initial,
      snapshot: initialSnap,
      steps: [],
      score: nodeScore(initialSnap, target, []),
      sequence: sequence++,
    }];
    const seen = new Map([[State.key(initial), 0]]);

    while (queue.length && stats.states < limits.states &&
        stats.candidates < limits.candidates) {
      queue.sort((a, b) => a.score - b.score || a.sequence - b.sequence);
      const node = queue.shift();
      stats.states++;
      if (node.steps.length >= limits.steps) continue;
      const proposals = candidateSteps(ctx, node, { target }, limits, stats);
      for (const proposal of proposals) {
        if (stats.work >= limits.work) {
          stats.stopReason = 'work-limit';
          break;
        }
        stats.work++;
        const step = clone(proposal.step);
        const effect = inspect(ctx, node.state, step);
        if (!effect) continue;
        const next = State.commitChecked(node.state, effect);
        if (!next) continue;
        stats.accepted++;
        const nextSnapshot = State.snapshot(next);
        const steps = [...node.steps, step];
        if (nextSnapshot.st[target.cell] !== UNKNOWN) {
          const minimized = minimizeSequence(ctx, initial, steps, target, inspect);
          if (!minimized) continue;
          stats.candidates++;
          const result = {
            steps: clone(minimized),
            provider: 'composition',
            trust: 'atomic',
            variant: VARIANT,
            discoveryEffort: minimized.length,
            readerPending: readerPendingFor(minimized, State.snapshot(initial).scope),
          };
          yield result;
          if (stats.candidates >= limits.candidates) {
            stats.stopReason = 'candidate-limit';
            return;
          }
          continue;
        }
        if (steps.length >= limits.steps) {
          stats.stopReason = 'step-limit';
          continue;
        }
        const key = State.key(next);
        if (seen.has(key) && seen.get(key) <= steps.length) continue;
        seen.set(key, steps.length);
        queue.push({
          state: next,
          snapshot: nextSnapshot,
          steps,
          score: nodeScore(nextSnapshot, target, steps),
          sequence: sequence++,
        });
      }
      if (stats.work >= limits.work) break;
    }
    if (stats.stopReason === 'running')
      stats.stopReason = stats.states >= limits.states ? 'state-limit' :
        stats.work >= limits.work ? 'work-limit' : 'done';
  }

  return Object.freeze({
    VARIANT,
    BUDGETS,
    guard: validContext,
    generate,
    propose: generate,
  });
});
