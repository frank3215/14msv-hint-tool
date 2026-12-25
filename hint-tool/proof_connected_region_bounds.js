/* [S] bridge-range count composition recipe.
 *
 * This module proposes sequences of existing public steps only. It owns no
 * mathematical checker and registers no operator by itself. The only
 * geometric decision is a bridge partition of the current non-safe graph;
 * it never assigns the target or either range a value.
 *
 * For a bridge side G, a variable number of pairwise-disjoint public count
 * upper bounds inside the complementary range is combined with one physical
 * capacity source, then one existing count.sum. An authorized total (or a
 * published whole-board exact count) is reduced by that range upper bound
 * with existing count.remainder. Once both bridge sides have positive lower
 * bounds, existing count.conn-separator and count.fill settle the target.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(
      require('./proof_state.js'),
      require('./engine.js'),
      require('./proof_snake_block_count.js')
    );
  else
    root.HintProofConnectedRegionBounds = factory(
      root.HintProofState,
      root.HintEngine,
      root.HintProofSnakeBlockCount
    );
})(typeof self !== 'undefined' ? self : this, function (State, E, Block) {
  'use strict';

  const VARIANT = 's-connected-region-bounds';
  const RECIPE = 'connected-region-bounds';
  const UNKNOWN = -1;
  const SAFE = 0;
  const MINE = 1;

  // Discovery limits only. None of these bounds appears in a checker or
  // restricts the number of disjoint groups selected for a range.
  const BUDGETS = Object.freeze({
    blockWork: 4096,
    bridgeWork: 4096,
    catalogWork: 4096,
    coverWork: 4096,
    candidates: 8,
  });
  const BUDGET_KEYS = Object.freeze(Object.keys(BUDGETS));
  const MAX_COVER_OPTIONS = 8;

  const int = value => Number.isSafeInteger(value);
  const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const sorted = cells => cells.slice().sort((a, b) => a - b);
  const unique = cells => [...new Set(cells)];
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const sameBody = (a, b) => a && b && a.side === b.side &&
    a.value === b.value && sameCells(a.cells, b.cells);
  const bodyKey = body => JSON.stringify([body.cells, body.side, body.value]);

  const clone = value => value === undefined ? undefined :
    JSON.parse(JSON.stringify(value));
  const countProp = body => ({
    theory: 'count',
    body: { cells: body.cells.slice(), side: body.side, value: body.value },
  });
  const boolProp = (cell, val) => ({
    theory: 'bool',
    body: { cell, val },
  });
  const refKey = ref => JSON.stringify([
    ref?.kind || 'prop', ref?.scope, ref?.id,
  ]);
  const factRef = fact => ({
    kind: fact.kind,
    scope: fact.scope,
    id: fact.id,
  });
  const propRef = (scope, id) => ({ kind: 'prop', scope, id });

  function validBody(body, n) {
    if (!plain(body) || Object.keys(body).some(key =>
      !['cells', 'side', 'value'].includes(key)) ||
        !Array.isArray(body.cells) || !body.cells.length ||
        body.cells.some((cell, index) =>
          !int(cell) || cell < 0 || cell >= n ||
          index > 0 && body.cells[index - 1] >= cell) ||
        !['min', 'max', 'exact'].includes(body.side) ||
        !int(body.value) || body.value < 0 || body.value > body.cells.length)
      return null;
    return { cells: body.cells.slice(), side: body.side, value: body.value };
  }

  function guard(ctx, snapshot) {
    if (!ctx || ctx.snake !== true || !int(ctx.N) || ctx.N < 1 ||
        !int(ctx.N * ctx.N) || !snapshot || snapshot.version !== 2 ||
        !Array.isArray(snapshot.st) || snapshot.st.length !== ctx.N * ctx.N ||
        snapshot.st.some(value =>
          value !== UNKNOWN && value !== SAFE && value !== MINE) ||
        !Array.isArray(snapshot.facts) ||
        typeof snapshot.scope !== 'string' && !int(snapshot.scope))
      return false;
    return true;
  }

  function limitsFrom(options = {}) {
    const supplied = plain(options.budgets) ? options.budgets : {};
    const limits = { ...BUDGETS };
    for (const key of BUDGET_KEYS) {
      const value = supplied[key] !== undefined ? supplied[key] : options[key];
      if (value === undefined) continue;
      if (!int(value) || value < 0)
        throw new Error('Invalid connected-region recipe budget: ' + key);
      limits[key] = value;
    }
    return limits;
  }

  function defaultInspector(registry) {
    let Operators;
    let Composition;
    if (typeof module === 'object' && module.exports) {
      Operators = require('./proof_operators.js');
      Composition = require('./proof_composition.js');
    } else if (typeof globalThis !== 'undefined') {
      Operators = globalThis.HintProofOperators;
      Composition = globalThis.HintProofComposition;
    }
    if (!Operators || typeof Operators.createInspector !== 'function')
      throw new Error('Missing public operator inspector for connected-region recipe');
    return Operators.createInspector(registry || Composition?.registry);
  }

  function initialState(ctx, snapshot, options) {
    if (options && options.state) {
      if (!State.matchesContext(ctx, options.state)) return null;
      const current = State.snapshot(options.state);
      if (!current || current.version !== 2 ||
          !sameCells(current.st, snapshot.st)) return null;
      return options.state;
    }
    if (snapshot.facts.length) return null;
    return State.createState(ctx, snapshot.st, {
      scope: snapshot.scope,
      version: 2,
    });
  }

  function resolveTarget(ctx, snapshot, objective) {
    const value = objective?.target || ctx?.target;
    if (!plain(value) || !int(value.cell) || value.cell < 0 ||
        value.cell >= snapshot.st.length || snapshot.st[value.cell] !== UNKNOWN)
      return null;
    const val = value.value === undefined ? value.val : value.value;
    return val === 1 ? { cell: value.cell, value: 1 } : null;
  }

  function factBody(fact, n) {
    if (!plain(fact) || (typeof fact.scope !== 'string' && !int(fact.scope)) ||
        !int(fact.id) || fact.id < 1) return null;
    if (fact.kind === 'prop') {
      if (fact.content?.theory !== 'count') return null;
      return validBody(fact.content.body, n);
    }
    if (fact.kind === 'bound')
      return validBody(fact.content || fact.bound, n);
    return null;
  }

  function publishedCounts(snapshot, n) {
    const entries = [];
    const byKey = new Map();
    for (const fact of snapshot.facts) {
      const body = factBody(fact, n);
      if (!body) continue;
      const entry = { fact, ref: factRef(fact), body };
      entries.push(entry);
      const key = bodyKey(body);
      if (!byKey.has(key)) byKey.set(key, entry);
    }
    return { entries, byKey };
  }

  function projectKnown(body, st) {
    const cells = sorted(body.cells.filter(cell => st[cell] === UNKNOWN));
    const mines = body.cells.filter(cell => st[cell] === MINE).length;
    const remaining = body.value - mines;
    if (body.side === 'exact' && (remaining < 0 || remaining > cells.length))
      return null;
    if (body.side === 'min' && remaining > cells.length) return null;
    if (body.side === 'max' && remaining < 0) return null;
    if (!cells.length) return null;
    const value = body.side === 'min' ? Math.max(0, remaining)
      : body.side === 'max' ? Math.min(cells.length, remaining)
        : remaining;
    return { cells, side: body.side, value };
  }

  function adjacency(ctx, st) {
    const out = Array.from({ length: st.length }, () => []);
    for (let cell = 0; cell < st.length; cell++) {
      if (st[cell] === SAFE) continue;
      const neighbors = E.orthNeighbors(ctx.N, cell)
        .filter(next => next >= 0 && next < st.length && st[next] !== SAFE)
        .sort((a, b) => a - b);
      out[cell] = neighbors;
    }
    return out;
  }

  function bridgeEdges(ctx, snapshot, workLimit, stats) {
    if (!guard(ctx, snapshot)) return [];
    const adj = adjacency(ctx, snapshot.st);
    const tin = new Map();
    const low = new Map();
    const parent = new Map();
    const edges = [];
    let timer = 0;
    let work = 0;
    const exhausted = () => {
      if (work >= workLimit) {
        if (stats) stats.stopReason = 'bridge-work-limit';
        return true;
      }
      work++;
      if (stats) stats.bridgeWork++;
      return false;
    };

    for (let start = 0; start < snapshot.st.length; start++) {
      if (snapshot.st[start] === SAFE || tin.has(start)) continue;
      tin.set(start, timer);
      low.set(start, timer++);
      const stack = [{ cell: start, next: 0 }];
      while (stack.length) {
        const frame = stack[stack.length - 1];
        const cell = frame.cell;
        if (frame.next >= adj[cell].length) {
          stack.pop();
          const up = parent.get(cell);
          if (up !== undefined) {
            low.set(up, Math.min(low.get(up), low.get(cell)));
            if (low.get(cell) > tin.get(up))
              edges.push([Math.min(up, cell), Math.max(up, cell)]);
          }
          continue;
        }
        const next = adj[cell][frame.next++];
        if (exhausted()) return edges;
        if (next === parent.get(cell)) continue;
        if (!tin.has(next)) {
          parent.set(next, cell);
          tin.set(next, timer);
          low.set(next, timer++);
          stack.push({ cell: next, next: 0 });
        } else {
          low.set(cell, Math.min(low.get(cell), tin.get(next)));
        }
      }
    }
    return edges;
  }

  function partitionAfterBridge(ctx, snapshot, edge, workLimit, stats) {
    const [left, right] = edge;
    const adj = adjacency(ctx, snapshot.st);
    function side(start, avoidA, avoidB) {
      const seen = new Set([start]);
      const queue = [start];
      for (let at = 0; at < queue.length; at++) {
        const cell = queue[at];
        for (const next of adj[cell]) {
          if (stats) {
            if (stats.bridgeWork >= workLimit) {
              stats.stopReason = 'bridge-work-limit';
              return null;
            }
            stats.bridgeWork++;
          }
          if (cell === avoidA && next === avoidB ||
              cell === avoidB && next === avoidA) continue;
          if (seen.has(next)) continue;
          seen.add(next);
          queue.push(next);
        }
      }
      return [...seen].sort((a, b) => a - b);
    }
    const first = side(left, left, right);
    const second = side(right, left, right);
    if (!first || !second || !first.length || !second.length ||
        first.some(cell => second.includes(cell))) return null;
    return [first, second];
  }

  function bridges(ctx, snapshot, options = {}) {
    const limits = limitsFrom(options);
    const stats = {};
    const edges = bridgeEdges(ctx, snapshot, limits.bridgeWork, stats);
    return edges.map(edge => ({
      edge: edge.slice(),
      ranges: partitionAfterBridge(ctx, snapshot, edge,
        limits.bridgeWork, stats),
    })).filter(item => item.ranges);
  }

  function makeExistingNode(entry) {
    return { kind: 'existing', entry, body: entry.body };
  }

  function makeProjectedNode(rawNode, rawBody, projected) {
    if (sameBody(rawBody, projected)) return rawNode;
    return {
      kind: 'new',
      op: 'count.reduce-known',
      args: {},
      deps: [rawNode],
      body: projected,
    };
  }

  function capacityNode(cells) {
    const body = { cells: sorted(cells), side: 'max', value: cells.length };
    return {
      kind: 'new',
      op: 'count.source',
      args: {},
      deps: [],
      rawPremises: [{ kind: 'capacity', cells: body.cells.slice() }],
      body,
    };
  }

  function totalNode(body) {
    return {
      kind: 'new',
      op: 'count.source',
      args: {},
      deps: [],
      rawPremises: [{ kind: 'total' }],
      body,
    };
  }

  function sumNode(cells, pieces) {
    const body = {
      cells: sorted(cells),
      side: 'max',
      value: pieces.reduce((sum, piece) => sum + piece.body.value, 0),
    };
    return {
      kind: 'new',
      op: 'count.sum',
      args: {},
      deps: pieces.slice(),
      body,
    };
  }

  function remainderNode(base, cap, resultCells) {
    const result = base.body.cells.filter(cell =>
      !cap.body.cells.includes(cell));
    const value = base.body.value - cap.body.value;
    if (value < 1 || !sameCells(result, resultCells)) return null;
    return {
      kind: 'new',
      op: 'count.remainder',
      args: {},
      deps: [base, cap],
      body: { cells: result.slice(), side: 'min', value },
    };
  }

  function separatorNode(target, firstLower, secondLower) {
    return {
      kind: 'new',
      op: 'count.conn-separator',
      args: {},
      deps: [firstLower, secondLower],
      body: { cells: [target.cell], side: 'min', value: 1 },
    };
  }

  function fillNode(target, separator) {
    return {
      kind: 'new',
      op: 'count.fill',
      args: {},
      deps: [separator],
      theory: 'bool',
      boolBody: { cell: target.cell, val: 1 },
    };
  }

  function baseNodes(ctx, snapshot, published) {
    const unknown = sorted(snapshot.st.flatMap((value, cell) =>
      value === UNKNOWN ? [cell] : []));
    if (!unknown.length) return { unknown, nodes: [] };
    const nodes = [];
    const seen = new Set();
    function add(node) {
      const key = bodyKey(node.body);
      if (!seen.has(key)) {
        seen.add(key);
        nodes.push(node);
      }
    }
    if (int(ctx.total)) {
      const flags = snapshot.st.filter(value => value === MINE).length;
      const value = ctx.total - flags;
      if (value >= 0 && value <= unknown.length)
        add(totalNode({ cells: unknown.slice(), side: 'exact', value }));
    }
    for (const entry of published.entries) {
      if (entry.body.side !== 'exact') continue;
      const projected = projectKnown(entry.body, snapshot.st);
      if (!projected || projected.side !== 'exact' ||
          !sameCells(projected.cells, unknown)) continue;
      add(makeProjectedNode(makeExistingNode(entry), entry.body, projected));
    }
    return { unknown, nodes };
  }

  function projectedCost(rawNode, rawBody, projected, published) {
    if (published.byKey.has(bodyKey(projected))) return 0;
    if (sameBody(rawBody, projected)) return 0;
    return 1;
  }

  function catalogCaps(ctx, snapshot, published, limits, stats) {
    const candidates = [];
    const seen = new Set();
    const n = ctx.N * ctx.N;
    let catalogWork = 0;

    function addCandidate(body, node, cost, order, source) {
      const key = JSON.stringify([body.cells, body.value, source]);
      if (seen.has(key)) return;
      seen.add(key);
      const savings = body.cells.length - body.value;
      candidates.push({
        body: { cells: body.cells.slice(), side: body.side, value: body.value },
        node,
        cost,
        savings,
        order,
        signature: JSON.stringify([body.cells, body.value, source]),
      });
    }

    let order = 0;
    for (const entry of published.entries) {
      if (catalogWork >= limits.catalogWork) {
        if (stats) stats.stopReason = 'catalog-work-limit';
        break;
      }
      catalogWork++;
      if (stats) stats.catalogWork++;
      if (entry.body.side !== 'max' && entry.body.side !== 'exact') continue;
      const projected = projectKnown(entry.body, snapshot.st);
      if (!projected || projected.cells.some(cell =>
        snapshot.st[cell] !== UNKNOWN)) continue;
      const rawNode = makeExistingNode(entry);
      const node = makeProjectedNode(rawNode, entry.body, projected);
      addCandidate(projected, node,
        projectedCost(rawNode, entry.body, projected, published),
        order++, 'public:' + refKey(entry.ref));
    }

    if (!Block || typeof Block.generate !== 'function') return candidates;
    const blockWork = limits.blockWork;
    let blocksSeen = 0;
    for (const step of Block.generate(ctx, snapshot, null, { workLimit: blockWork })) {
      if (catalogWork >= limits.catalogWork) {
        if (stats) stats.stopReason = 'catalog-work-limit';
        break;
      }
      catalogWork++;
      if (stats) stats.catalogWork++;
      blocksSeen++;
      const rawBody = validBody(step?.claims?.[0]?.prop?.body, n);
      const top = step?.args?.top;
      if (!rawBody || step?.op !== Block.OPERATOR || !int(top)) continue;
      if (Block.blockAt && !Block.blockAt(ctx.N, top)) continue;
      const projected = projectKnown(rawBody, snapshot.st);
      if (!projected || projected.cells.some(cell =>
        snapshot.st[cell] !== UNKNOWN)) continue;
      const rawNode = {
        kind: 'new',
        op: Block.OPERATOR,
        args: { top },
        deps: [],
        body: rawBody,
      };
      const node = makeProjectedNode(rawNode, rawBody, projected);
      addCandidate(projected, node,
        published.byKey.has(bodyKey(projected)) ? 0 : 1,
        order++, 'block:' + top);
    }
    if (stats) stats.blocksSeen = (stats.blocksSeen || 0) + blocksSeen;
    return candidates;
  }

  function capOptions(scope, caps, baseValue, limits, stats) {
    const inScope = new Set(scope);
    const candidates = caps
      .filter(cap => cap.body.cells.every(cell => inScope.has(cell)) &&
        cap.body.value <= cap.body.cells.length)
      .sort((a, b) =>
        b.savings - a.savings ||
        a.cost - b.cost ||
        a.order - b.order ||
        a.signature.localeCompare(b.signature));
    const results = [];
    const best = new Map();
    let work = 0;
    const signature = (chosen, rest) => JSON.stringify([
      chosen.map(cap => cap.signature),
      rest,
    ]);

    function offer(chosen, used, savings, cost) {
      const rest = scope.filter(cell => !used.has(cell));
      const capValue = scope.length - savings;
      if (!(capValue < baseValue)) return;
      const pieces = chosen.length + (rest.length ? 1 : 0);
      const estimate = cost + (rest.length ? 1 : 0) + (pieces > 1 ? 1 : 0);
      const key = signature(chosen, rest);
      const model = {
        chosen: chosen.slice(),
        rest,
        capValue,
        estimate,
        signature: key,
      };
      const score = [estimate, chosen.length, capValue, key];
      if (!best.has(key)) best.set(key, { model, score });
      else if (score.join('\u0000') < best.get(key).score.join('\u0000'))
        best.set(key, { model, score });
      if (stats) stats.coversSeen = (stats.coversSeen || 0) + 1;
    }

    function visit(index, used, chosen, savings, cost) {
      if (work++ >= limits.coverWork) {
        if (stats) stats.stopReason = 'cover-work-limit';
        return false;
      }
      if (stats) stats.coverWork++;
      offer(chosen, used, savings, cost);
      if (index >= candidates.length) return true;
      const cap = candidates[index];
      if (cap.body.cells.every(cell => !used.has(cell))) {
        for (const cell of cap.body.cells) used.add(cell);
        chosen.push(cap);
        if (!visit(index + 1, used, chosen,
          savings + cap.savings, cost + cap.cost)) return false;
        chosen.pop();
        for (const cell of cap.body.cells) used.delete(cell);
      }
      return visit(index + 1, used, chosen, savings, cost);
    }

    visit(0, new Set(), [], 0, 0);
    for (const { model } of best.values()) results.push(model);
    results.sort((a, b) => {
      const left = [a.estimate, a.chosen.length, a.capValue, a.signature];
      const right = [b.estimate, b.chosen.length, b.capValue, b.signature];
      for (let i = 0; i < left.length; i++) {
        if (left[i] < right[i]) return -1;
        if (left[i] > right[i]) return 1;
      }
      return 0;
    });
    return results.slice(0, MAX_COVER_OPTIONS);
  }

  function capNodeFor(scope, option) {
    const pieces = option.chosen.map(cap => cap.node);
    if (option.rest.length) pieces.push(capacityNode(option.rest));
    if (!pieces.length) return null;
    if (pieces.length === 1) {
      if (!sameCells(pieces[0].body.cells, scope)) return null;
      return pieces[0];
    }
    return sumNode(scope, pieces);
  }

  function compile(ctx, snapshot, published, root) {
    const scope = snapshot.scope;
    let nextId = 1 + snapshot.facts.filter(fact =>
      fact.kind === 'prop' && fact.scope === scope && int(fact.id))
      .reduce((max, fact) => Math.max(max, fact.id), 0);
    const available = new Map();
    for (const entry of published.entries) {
      const key = bodyKey(entry.body);
      if (!available.has(key)) available.set(key, entry);
    }
    const nodes = new Map();
    const steps = [];

    function emit(node) {
      if (!node) return null;
      if (nodes.has(node)) return nodes.get(node);
      if (node.kind === 'existing') {
        const publishedEntry = {
          ref: factRef(node.entry.fact),
          body: node.body,
        };
        nodes.set(node, publishedEntry);
        return publishedEntry;
      }
      if (node.theory !== 'bool') {
        const key = bodyKey(node.body);
        if (available.has(key)) {
          const reused = {
            ref: node.kind === 'existing' ? node.ref : available.get(key).ref,
            body: available.get(key).body,
          };
          nodes.set(node, reused);
          return reused;
        }
      }
      const deps = node.deps.map(dep => emit(dep));
      if (deps.some(dep => !dep)) return null;
      if (node.theory !== 'bool') {
        const key = bodyKey(node.body);
        if (available.has(key)) {
          const reused = { ref: available.get(key).ref, body: available.get(key).body };
          nodes.set(node, reused);
          return reused;
        }
      }
      const id = nextId++;
      const ref = propRef(scope, id);
      const premises = node.rawPremises
        ? clone(node.rawPremises)
        : deps.map(dep => clone(dep.ref));
      const prop = node.theory === 'bool'
        ? boolProp(node.boolBody.cell, node.boolBody.val)
        : countProp(node.body);
      const step = {
        kind: 'operator',
        op: node.op,
        premises,
        args: clone(node.args || {}),
        claims: [{ id, prop }],
        children: [],
      };
      steps.push(step);
      const result = {
        ref,
        body: node.theory === 'bool' ? null : node.body,
      };
      nodes.set(node, result);
      if (node.theory !== 'bool')
        available.set(bodyKey(node.body), result);
      return result;
    }

    const output = emit(root);
    return output ? steps : null;
  }

  function validateSequence(ctx, initial, steps, inspect) {
    let state = initial;
    if (!state || !Array.isArray(steps)) return { ok: false, error: 'invalid-input' };
    for (let index = 0; index < steps.length; index++) {
      const step = steps[index];
      const effect = inspect(ctx, state, step);
      if (!effect) return {
        ok: false,
        error: 'rejected-step:' + index + ':' + (step?.op || step?.rule?.type),
      };
      const next = State.commitChecked(state, effect);
      if (!next) return {
        ok: false,
        error: 'commit-failed-step:' + index + ':' + (step?.op || step?.rule?.type),
      };
      state = next;
    }
    return { ok: true, state };
  }

  function stepScore(steps) {
    const blocks = steps.filter(step => step.op === Block.OPERATOR).length;
    const sources = steps.filter(step =>
      step.op === 'count.source').length;
    return [steps.length, blocks, sources, JSON.stringify(steps)];
  }

  function compareScore(a, b) {
    for (let index = 0; index < a.length; index++) {
      if (a[index] < b[index]) return -1;
      if (a[index] > b[index]) return 1;
    }
    return 0;
  }

  function* generate(ctx, snapshot, objective, options = {}) {
    if (!guard(ctx, snapshot) || !Block ||
        typeof Block.generate !== 'function' || typeof Block.OPERATOR !== 'string')
      return;
    const target = resolveTarget(ctx, snapshot, objective);
    if (!target) return;
    const limits = limitsFrom(options);
    const stats = options.stats || null;
    const initial = initialState(ctx, snapshot, options);
    if (stats) Object.assign(stats, {
      bridgeWork: 0,
      catalogWork: 0,
      coverWork: 0,
      coversSeen: 0,
      blocksSeen: 0,
      plans: 0,
      candidates: 0,
      stopReason: 'running',
    });
    if (!initial) return;
    const inspect = options.inspect || defaultInspector(options.registry);

    const published = publishedCounts(snapshot, ctx.N * ctx.N);
    const bases = baseNodes(ctx, snapshot, published);
    if (!bases.nodes.length) {
      if (stats) stats.stopReason = 'no-whole-board-count';
      return;
    }
    const caps = catalogCaps(ctx, snapshot, published, limits, stats);
    if (stats?.stopReason === 'running' && !caps.length) {
      stats.stopReason = 'no-upper-bounds';
      return;
    }

    const bridgeWork = stats || {};
    const edges = bridgeEdges(ctx, snapshot, limits.bridgeWork, bridgeWork);
    const partitionWork = stats || { bridgeWork: 0 };
    const candidates = [];
    const seenSteps = new Set();

    for (const edge of edges) {
      if (candidates.length >= limits.candidates) break;
      if (edge[0] !== target.cell && edge[1] !== target.cell) continue;
      const ranges = partitionAfterBridge(ctx, snapshot, edge,
        limits.bridgeWork, partitionWork);
      if (!ranges) continue;
      const unknownSides = ranges.map(range =>
        range.filter(cell => snapshot.st[cell] === UNKNOWN));
      const targetIndex = unknownSides.findIndex(side =>
        side.includes(target.cell));
      if (targetIndex < 0) continue;
      const otherIndex = 1 - targetIndex;
      const targetSide = unknownSides[targetIndex];
      const otherSide = unknownSides[otherIndex];
      if (targetSide.length < 2 || !otherSide.length) continue;

      for (const base of bases.nodes) {
        if (candidates.length >= limits.candidates) break;
        const complementForTarget = bases.unknown.filter(cell =>
          !targetSide.includes(cell));
        const complementForOther = bases.unknown.filter(cell =>
          !otherSide.includes(cell));
        if (!complementForTarget.length || !complementForOther.length)
          continue;
        const targetCaps = capOptions(complementForTarget, caps,
          base.body.value, limits, stats);
        const otherCaps = capOptions(complementForOther, caps,
          base.body.value, limits, stats);
        if (!targetCaps.length || !otherCaps.length) continue;
        for (const targetCapOption of targetCaps) {
          if (candidates.length >= limits.candidates) break;
          const targetCapNode = capNodeFor(complementForTarget, targetCapOption);
          if (!targetCapNode) continue;
          const targetLower = remainderNode(base, targetCapNode, targetSide);
          if (!targetLower) continue;
          for (const otherCapOption of otherCaps) {
            if (candidates.length >= limits.candidates) break;
            const otherCapNode = capNodeFor(complementForOther, otherCapOption);
            if (!otherCapNode) continue;
            const otherLower = remainderNode(base, otherCapNode, otherSide);
            if (!otherLower) continue;
            const separator = separatorNode(target, targetLower, otherLower);
            const root = fillNode(target, separator);
            const steps = compile(ctx, snapshot, published, root);
            if (!steps || !steps.length) continue;
            if (stats) stats.plans++;
            const key = JSON.stringify(steps);
            if (seenSteps.has(key)) continue;
            const checked = validateSequence(ctx, initial, steps, inspect);
            if (!checked.ok) continue;
            const after = State.snapshot(checked.state);
            if (!after || after.st[target.cell] !== target.value) continue;
            seenSteps.add(key);
            candidates.push({
              steps,
              score: stepScore(steps),
            });
          }
        }
      }
    }

    candidates.sort((a, b) => compareScore(a.score, b.score));
    for (const item of candidates.slice(0, limits.candidates)) {
      if (stats) {
        stats.candidates++;
        stats.stopReason = 'done';
      }
      yield {
        steps: item.steps,
        provider: 'composition',
        trust: 'atomic',
        variant: VARIANT,
        discoveryEffort: item.steps.length,
      };
    }
    if (stats && stats.stopReason === 'running')
      stats.stopReason = candidates.length ? 'done' : 'no-candidate';
  }

  const recipe = Object.freeze({
    id: RECIPE,
    guard,
    generate,
    propose: generate,
  });
  const extension = Object.freeze({
    recipes: Object.freeze({ [RECIPE]: recipe }),
  });

  return Object.freeze({
    VARIANT,
    RECIPE,
    budgets: BUDGETS,
    guard,
    bridges,
    generate,
    propose: generate,
    validateSequence,
    recipe,
    extension,
  });
});
