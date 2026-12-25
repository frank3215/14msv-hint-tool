/*
 * Pure [B] row/column line-difference atoms.
 *
 * Under [B], every row and every column has the same number k of mines.
 * k is global and unknown here: this atom never reads a total, never fixes k,
 * and only compares two distinct board lines. Known flags are removed from
 * the two sides and the shared cell of a row-column pair cancels. What
 * remains is an ordinary color-difference relation between two variable-size
 * unknown groups.
 *
 * Certificate inspection belongs to the public operator registry. The
 * candidate recipes compose its existing count and boolean operators;
 * they do not add an acceptance rule for a composite deduction.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_color_difference.js'), require('./proof_balance_difference_recipes.js'),
      require('./proof_balance_parity_recipes.js'),require('./proof_balance_difference_fill_recipes.js'));
  else root.HintProofBalanceCountSource = factory(root.HintProofColorDifference,
    root.HintProofBalanceDifferenceRecipes, root.HintProofBalanceParityRecipes, root.HintProofBalanceDifferenceFillRecipes);
})(typeof self !== 'undefined' ? self : this, function (Difference, DifferenceRecipes, ParityRecipes, DifferenceFillRecipes) {
  'use strict';

  const OP = 'b.line-difference';
  const THEORY = Difference.THEORY;
  const UNK = -1;
  const LINE_PAIR_WORK = 4096;
  const COUNT_COMBINATION_WORK = 4096;
  const MIXED_FLAGS = Object.freeze([
    'multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e', 'snake',
    'domino', 'quad', 'triple', 'conn', 'outside',
  ]);

  const fields = (value, keys) => value && typeof value === 'object' &&
    !Array.isArray(value) && Object.keys(value).every(key => keys.includes(key));
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const stable = value => {
    if (value === null || typeof value !== 'object') return JSON.stringify(value);
    if (Array.isArray(value)) return '[' + value.map(stable).join(',') + ']';
    return '{' + Object.keys(value).sort()
      .map(key => JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  };

  function guard(ctx) {
    return !!ctx && ctx.balance === true && Number.isInteger(ctx.N) && ctx.N >= 1 &&
      Number.isSafeInteger(ctx.N * ctx.N) && !MIXED_FLAGS.some(flag => ctx[flag] === true);
  }

  function boardOK(state, ctx) {
    return Array.isArray(state?.st) && state.st.length === ctx.N * ctx.N &&
      state.st.every(value => value === UNK || value === 0 || value === 1);
  }

  function lineCells(N, kind, index) {
    const cells = [];
    for (let i = 0; i < N; i++) cells.push(kind === 'row' ? index * N + i : i * N + index);
    return cells;
  }

  function lineSpec(N, line) {
    if (!fields(line, ['kind', 'index'])) return null;
    const { kind, index } = line;
    if (!['row', 'column'].includes(kind) || !Number.isInteger(index) ||
        index < 0 || index >= N) return null;
    return { kind, index, cells: lineCells(N, kind, index) };
  }

  function analyze(ctx, state, args) {
    if (!guard(ctx) || !boardOK(state, ctx) || !fields(args, ['a', 'b'])) return null;
    const A = lineSpec(ctx.N, args.a);
    const B = lineSpec(ctx.N, args.b);
    if (!A || !B || (A.kind === B.kind && A.index === B.index)) return null;

    const shared = A.cells.filter(cell => B.cells.includes(cell));
    const sharedSet = new Set(shared);
    const st = state.st;
    let flagsA = 0, flagsB = 0;
    for (const cell of A.cells) if (st[cell] === 1) flagsA++;
    for (const cell of B.cells) if (st[cell] === 1) flagsB++;

    const positive = A.cells
      .filter(cell => st[cell] === UNK && !sharedSet.has(cell))
      .sort((a, b) => a - b);
    const negative = B.cells
      .filter(cell => st[cell] === UNK && !sharedSet.has(cell))
      .sort((a, b) => a - b);
    const value = flagsB - flagsA;
    if ((!positive.length && !negative.length) ||
        value < -negative.length || value > positive.length) return null;
    return { A, B, positive, negative, value, shared };
  }

  function check(ctx, state, { step, claims, premises }) {
    if (!guard(ctx) || !boardOK(state, ctx) || step?.op !== OP ||
        !Array.isArray(premises) || premises.length !== 0 ||
        !Array.isArray(claims) || claims.length !== 1) return false;
    const info = analyze(ctx, state, step.args);
    const prop = claims[0].prop;
    if (!info || prop?.theory !== THEORY) return false;
    const body = Difference.normalizeColorDifference(prop.body, state, ctx);
    if (!body || body.side !== 'exact' || body.value !== info.value ||
        !sameCells(body.positive, info.positive) ||
        !sameCells(body.negative, info.negative)) return false;
    const cells = [...new Set([...info.A.cells, ...info.B.cells])].sort((a, b) => a - b);
    return { reads: cells.map(cell => ({ cell, val: state.st[cell] })) };
  }

  function lineScore(ctx, line, target) {
    let score = 0;
    if (target && Number.isInteger(target.cell)) {
      const row = Math.floor(target.cell / ctx.N);
      const col = target.cell % ctx.N;
      if (line.kind === 'row' && line.index === row) score += 8;
      if (line.kind === 'column' && line.index === col) score += 8;
    }
    for (const clue of ctx.clues || []) {
      if (!Number.isInteger(clue?.cell)) continue;
      const cells = ctx.adj?.[clue.cell] || [];
      for (const cell of cells) {
        const r = Math.floor(cell / ctx.N), c = cell % ctx.N;
        if ((line.kind === 'row' && line.index === r) ||
            (line.kind === 'column' && line.index === c)) score += 1;
      }
    }
    return score;
  }

  function orderedLines(ctx, objective) {
    const lines = [];
    for (let i = 0; i < ctx.N; i++) lines.push({ kind: 'row', index: i });
    for (let i = 0; i < ctx.N; i++) lines.push({ kind: 'column', index: i });
    const target = objective?.target || ctx.target || null;
    return lines
      .map((line, index) => ({ line, index, score: lineScore(ctx, line, target) }))
      .sort((a, b) => b.score - a.score || a.index - b.index)
      .map(item => item.line);
  }

  function orderedPairs(ctx, objective) {
    const lines = orderedLines(ctx, objective);
    const pairs = [];
    for (let i = 0; i < lines.length; i++) {
      for (let j = i + 1; j < lines.length; j++) {
        const a = lines[i], b = lines[j];
        pairs.push({ a, b, rank: i + j, key: [a.kind + a.index, b.kind + b.index].join('|') });
      }
    }
    pairs.sort((x, y) => x.rank - y.rank || x.key.localeCompare(y.key));
    return pairs.slice(0, LINE_PAIR_WORK);
  }

  function nextPropId(snapshot) {
    return 1 + Math.max(0, ...snapshot.facts
      .filter(fact => fact.kind === 'prop' && fact.scope === snapshot.scope)
      .map(fact => fact.id));
  }

  function hasProp(snapshot, prop) {
    const key = stable(prop);
    return snapshot.facts.some(fact =>
      fact.kind === 'prop' && stable(fact.content) === key ||
      fact.kind === 'bound' && prop.theory === 'count' &&
        stable(fact.content) === stable(prop.body));
  }

  function publishedCounts(snapshot) {
    return snapshot.facts.flatMap(fact => {
      const body = fact.kind === 'bound' ? fact.content :
        fact.kind === 'prop' && fact.content?.theory === 'count' ? fact.content.body : null;
      if (!body || !Array.isArray(body.cells) ||
          !body.cells.every(cell => snapshot.st[cell] === UNK)) return [];
      return [{ body, ref: { kind: fact.kind, scope: fact.scope, id: fact.id } }];
    });
  }

  // Propose existing count atoms one at a time. Cases owns the frontier and
  // the public registry checks each proposal before publishing its result.
  function* countCandidates(ctx, snapshot) {
    const id = nextPropId(snapshot), seen = new Set();
    const propose = (op, premises, body) => {
      const prop = { theory: 'count', body }, key = stable(prop);
      if (hasProp(snapshot, prop) || seen.has(key)) return null;
      seen.add(key);
      return {
        steps: [{ kind: 'operator', op, args: {}, premises,
          claims: [{ id, prop }], children: [] }],
        provider: 'composition', variant: op,
      };
    };
    const clueGroups = [];
    for (const clue of ctx.clues || []) {
      const neighbors = ctx.adj[clue.cell];
      const cells = neighbors.filter(cell => snapshot.st[cell] === UNK)
        .sort((a, b) => a - b);
      const value = clue.value - neighbors.filter(cell => snapshot.st[cell] === 1).length;
      if (!cells.length || value < 0 || value > cells.length) continue;
      const body = { cells, side: 'exact', value };
      clueGroups.push(body);
      const out = propose('count.source', [{ kind: 'clue', cell: clue.cell,
        value: clue.value }], body);
      if (out) yield out;
    }
    const counts = publishedCounts(snapshot);
    let work = COUNT_COMBINATION_WORK;
    for (const cap of counts.filter(item => item.body.side !== 'min')) {
      for (const whole of [...clueGroups, ...counts.map(item => item.body)]) {
        if (--work < 0) return;
        const cells = cap.body.cells.filter(cell => whole.cells.includes(cell));
        if (!cells.length || cells.length === cap.body.cells.length) continue;
        const out = propose('count.project', [cap.ref],
          { cells, side: 'max', value: Math.min(cells.length, cap.body.value) });
        if (out) yield out;
      }
    }
    for (const whole of counts) for (const part of counts) {
      if (--work < 0) return;
      if (whole === part || !part.body.cells.every(cell => whole.body.cells.includes(cell))) continue;
      const cells = whole.body.cells.filter(cell => !part.body.cells.includes(cell));
      if (!cells.length) continue;
      const value = whole.body.value - part.body.value;
      if (value < 0 || value > cells.length) continue;
      for (const side of ['min', 'max']) {
        if (side === 'min' && (whole.body.side === 'max' || part.body.side === 'min') ||
            side === 'max' && (whole.body.side === 'min' || part.body.side === 'max')) continue;
        const out = propose('count.remainder', [whole.ref, part.ref], { cells, side, value });
        if (out) yield out;
      }
    }
  }

  // A group known to contain a mine can feed a single-cell equality.
  // This combines existing atoms; it adds no mathematical acceptance rule.
  function* groupCoverCandidates(ctx, snapshot, objective) {
    const target = objective?.target || ctx.target;
    if (target?.value !== 1 || snapshot.st[target.cell] !== UNK) return;
    const refOf = fact => ({ kind: fact.kind, scope: fact.scope, id: fact.id });
    const known = new Map(snapshot.facts.filter(fact => fact.kind === 'prop' || fact.kind === 'bound')
      .map(fact => [stable(fact.kind === 'bound'
        ? { theory: 'count', body: fact.content } : fact.content), fact]));
    const relations = snapshot.facts.filter(fact => fact.kind === 'prop' &&
      fact.content?.theory === THEORY).map(fact =>
      ({ prop: fact.content, ref: refOf(fact) }));
    for (const pair of orderedPairs(ctx, objective)) {
      const args = { a: pair.a, b: pair.b }, info = analyze(ctx, snapshot, args);
      if (!info) continue;
      const prop = { theory: THEORY, body: { positive: info.positive,
        negative: info.negative, side: 'exact', value: info.value } };
      if (!known.has(stable(prop))) relations.push({ prop, args });
    }
    const bases = publishedCounts(snapshot).filter(item => item.body.side !== 'max');
    for (const clue of ctx.clues || []) {
      const neighbors = ctx.adj[clue.cell];
      const cells = neighbors.filter(cell => snapshot.st[cell] === UNK).sort((a, b) => a - b);
      const value = clue.value - neighbors.filter(cell => snapshot.st[cell] === 1).length;
      if (value > 0 && value <= cells.length)
        bases.push({ body: { cells, side: 'exact', value },
          clue: { kind: 'clue', cell: clue.cell, value: clue.value } });
    }
    let work = COUNT_COMBINATION_WORK;
    for (const goal of relations) {
      const g = goal.prop.body;
      if (g.value !== 0) continue;
      const group = g.positive.length === 1 && g.positive[0] === target.cell ? g.negative :
        g.negative.length === 1 && g.negative[0] === target.cell ? g.positive : null;
      if (!group?.length) continue;
      for (const cap of relations) for (const upper of Difference.derivedUpperBounds(cap.prop.body, snapshot.st))
        for (const base of bases) {
          if (--work < 0) return;
          const part = upper.cells.filter(cell => base.body.cells.includes(cell));
          const rest = base.body.cells.filter(cell => !part.includes(cell));
          const partValue = Math.min(part.length, upper.value);
          const need = base.body.value - partValue;
          if (!part.length || !rest.length || need <= 0 || need > rest.length ||
              !rest.every(cell => group.includes(cell))) continue;
          let id = nextPropId(snapshot);
          const steps = [], refs = new Map();
          const published = new Map([...known].map(([key, fact]) => [key, refOf(fact)]));
          const emit = (op, args, premises, props) => {
            const claims = [], outputs = [];
            for (const prop of props) {
              const key = stable(prop);
              if (!published.has(key)) {
                const claim = { id: id++, prop };
                claims.push(claim);
                published.set(key, { kind: 'prop', scope: snapshot.scope, id: claim.id });
              }
              outputs.push(published.get(key));
            }
            if (claims.length)
              steps.push({ kind: 'operator', op, args, premises, claims, children: [] });
            return outputs;
          };
          const count = body => ({ theory: 'count', body });
          const line = relation => {
            if (relation.ref) return relation.ref;
            const key = stable(relation.prop);
            if (!refs.has(key))
              refs.set(key, emit(OP, relation.args, [], [relation.prop])[0]);
            return refs.get(key);
          };
          const wholeRef = base.ref || emit('count.source', {}, [base.clue], [count(base.body)])[0];
          const upperRef = emit('n.difference-upper-bound', {}, [line(cap)], [count(upper)])[0];
          const partRef = sameCells(part, upper.cells) ? upperRef :
            emit('count.project', {}, [upperRef],
              [count({ cells: part, side: 'max', value: partValue })])[0];
          const floor = emit('count.remainder', {}, [wholeRef, partRef],
            [count({ cells: rest, side: 'min', value: need })])[0];
          const routes = emit('bool.difference-implication', {}, [line(goal)],
            rest.map(cell => ({ theory: 'implication',
              body: { when: { cell, val: 1 }, then: { cell: target.cell, val: 1 } } })));
          emit('bool.cover', {}, [floor, ...routes],
            [{ theory: 'bool', body: { cell: target.cell, val: 1 } }]);
          yield { steps, provider: 'composition', variant: 'balance-group-cover' };
        }
    }
  }

  // A line difference can leave a single unknown cell on one side and no
  // unknown cell on the other: either one line is already fully determined,
  // or the lines share an unknown cell that cancels. When that remaining cell
  // is the target with exact count one, existing parity/tight/fill atoms turn
  // the relation into the target mine without reading a total or clue digit.
  // This only proposes existing checked atoms; it adds no geometric operator.
  function* singleSideFillCandidates(ctx, snapshot, objective) {
    const target = objective?.target || ctx.target;
    if (!guard(ctx) || !boardOK(snapshot, ctx) ||
        !Number.isInteger(target?.cell) || target.cell < 0 ||
        target.cell >= snapshot.st.length || target.value !== 1 ||
        snapshot.st[target.cell] !== UNK) return;
    const scope = snapshot.scope;
    const existing = content => {
      const fact = snapshot.facts.find(item =>
        (item.kind === 'prop' && item.scope === scope &&
          stable(item.content) === stable(content)) ||
        (item.kind === 'bound' && item.scope === scope &&
          content?.theory === 'count' &&
          stable({ theory: 'count', body: item.content }) === stable(content)));
      return fact ? { kind: fact.kind, scope: fact.scope, id: fact.id } : null;
    };
    const seen = new Set();
    for (const pair of orderedPairs(ctx, objective)) {
      const args = { a: pair.a, b: pair.b };
      const info = analyze(ctx, snapshot, args);
      if (!info) continue;
      const positive = info.positive, negative = info.negative;
      if (positive.length && negative.length) continue;
      const cells = positive.length ? positive : negative;
      const count = positive.length ? info.value : -info.value;
      if (cells.length !== 1 || cells[0] !== target.cell || count !== 1) continue;
      const lineProp = { theory: THEORY, body: {
        positive: positive.slice(), negative: negative.slice(),
        side: 'exact', value: info.value,
      } };
      const key = stable(lineProp);
      if (seen.has(key)) continue;
      seen.add(key);
      const steps = [];
      let id = nextPropId(snapshot);
      let lineRef = existing(lineProp);
      if (!lineRef) {
        lineRef = { kind: 'prop', scope, id };
        steps.push({ kind: 'operator', op: OP, args, premises: [],
          claims: [{ id: id++, prop: lineProp }], children: [] });
      }
      const parityProp = { theory: 'group-parity', body: {
        cells: [target.cell], value: count & 1,
      } };
      let parityRef = existing(parityProp);
      if (!parityRef) {
        parityRef = { kind: 'prop', scope, id };
        steps.push({ kind: 'operator', op: 'group-parity.combine',
          args: { clues: [] }, premises: [lineRef],
          claims: [{ id: id++, prop: parityProp }], children: [] });
      }
      const countProp = { theory: 'count', body: {
        cells: [target.cell], side: 'exact', value: count,
      } };
      let countRef = existing(countProp);
      if (!countRef) {
        countRef = { kind: 'prop', scope, id };
        steps.push({ kind: 'operator', op: 'group-parity.tight',
          args: {}, premises: [parityRef],
          claims: [{ id: id++, prop: countProp }], children: [] });
      }
      steps.push({ kind: 'operator', op: 'count.fill', args: {},
        premises: [countRef],
        claims: [{ id: id++, prop: { theory: 'bool', body: {
          cell: target.cell, val: 1,
        } } }], children: [] });
      yield { steps, provider: 'composition', variant: 'b-line-single-fill' };
    }
  }

  function* generate(ctx, snapshot, objective) {
    if (!guard(ctx) || !boardOK(snapshot, ctx)) return;
    yield* singleSideFillCandidates(ctx, snapshot, objective);
    if ((objective?.target || ctx.target)?.value === 1) {
      yield* DifferenceFillRecipes.generate(ctx, snapshot, objective, { lineCandidates });
      yield* ParityRecipes.generate(ctx, snapshot, objective, { lineCandidates });
    }
    yield* groupCoverCandidates(ctx, snapshot, objective);
    if ((objective?.target || ctx.target)?.value === 0)
      yield* DifferenceRecipes.generate(ctx, snapshot, objective,
        { lineCandidates, budgets: { candidates: 1 } });
    yield* countCandidates(ctx, snapshot);
    yield* lineCandidates(ctx, snapshot, objective);
  }

  function* lineCandidates(ctx, snapshot, objective) {
    const id = nextPropId(snapshot);
    const pairs = orderedPairs(ctx, objective);
    for (const pair of pairs) {
      if (snapshot.facts.filter(fact => fact.kind === 'prop' &&
          fact.scope === snapshot.scope).length > 512) return;
      const args = { a: pair.a, b: pair.b };
      const info = analyze(ctx, snapshot, args);
      if (!info) continue;
      const prop = { theory: THEORY, body: {
        positive: info.positive.slice(),
        negative: info.negative.slice(),
        side: 'exact',
        value: info.value,
      } };
      if (hasProp(snapshot, prop)) continue;
      yield {
        steps: [{
          kind: 'operator',
          op: OP,
          args,
          premises: [],
          claims: [{ id, prop }],
          children: [],
        }],
        provider: 'composition',
        variant: OP,
      };
    }
  }

  function displayDescriptor(op, prop) {
    if (op !== OP || prop?.theory !== THEORY) return null;
    return {
      kind: 'balance-line-difference',
      args: null,
      positive: prop.body.positive.slice(),
      negative: prop.body.negative.slice(),
      difference: prop.body.value,
    };
  }

  const operators = Object.freeze({
    [OP]: Object.freeze({ check, generate }),
  });

  return Object.freeze({
    OP,
    THEORY,
    MIXED_FLAGS,
    guard,
    lineCells,
    analyze,
    check,
    generate,
    operators,
    extension: Object.freeze({ operators }),
    budgets: Object.freeze({ linePairs: LINE_PAIR_WORK }),
    displayDescriptor,
  });
});
