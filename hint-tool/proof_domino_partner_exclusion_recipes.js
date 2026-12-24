/* [D] direct recipes for partner contact, exclusion, and count-derived partners.
 *
 * This module proposes complete sequences of already registered atoms. It
 * never mutates the supplied snapshot, publishes a private intermediate fact,
 * or uses a model enumeration. Local relation nodes only carry dependencies
 * needed to compile a candidate. Before a sequence is yielded, every step is
 * replayed from the caller's opaque proof state through the public operator
 * inspector; the temporary replayed state is discarded and is never used as
 * discovery input for another candidate.
 *
 * Discovery bounds below limit work only. The atoms and the relation algebra
 * do not fix the number of clues in a comparison chain or the board layout.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(
      require('./engine.js'),
      require('./proof_state.js'),
      require('./proof_composition.js'),
      require('./proof_count_difference.js'),
      require('./proof_domino_known_mine_contact.js'),
      require('./proof_domino_partner_exclusion.js'),
      require('./proof_domino_implication.js'),
      require('./proof_domino_partner_cover.js')
    );
  else
    root.HintProofDominoPartnerExclusionRecipes = factory(
      root.HintEngine,
      root.HintProofState,
      root.HintProofComposition,
      root.HintProofCountDifference,
      root.HintProofDominoKnownMineContact,
      root.HintProofDominoPartnerExclusion,
      root.HintProofDominoImplication,
      root.HintProofDominoPartnerCover
    );
})(typeof self !== 'undefined' ? self : this, function (
  E, State, Composition, CountDiff, Contact, Exclusion, DominoImplication, DominoCover
) {
  'use strict';

  const VARIANT = 'domino-partner-exclusion';
  const UNKNOWN = -1;
  const SAFE = 0;
  const MINE = 1;
  const BUDGETS = Object.freeze({
    nodes: 384,
    relations: 128,
    comparisons: 768,
    implications: 384,
    transitivity: 1536,
    candidates: 12,
  });

  const clone = value => value === undefined ? undefined : JSON.parse(JSON.stringify(value));
  const sorted = cells => cells.slice().sort((a, b) => a - b);
  const unique = cells => [...new Set(cells)];
  const refOf = object => ({ kind: object.kind || 'prop', scope: object.scope, id: object.id });
  const refKey = ref => JSON.stringify([ref?.kind || 'prop', ref?.scope, ref?.id]);
  const same = (a, b) => stable(a) === stable(b);
  const countProp = body => ({ theory: 'count', body: {
    cells: sorted(body.cells), side: body.side, value: body.value,
  } });
  const boolProp = (cell, val) => ({ theory: 'bool', body: { cell, val } });
  const implicationProp = (when, then) => ({
    theory: 'implication', body: { when: { ...when }, then: { ...then } },
  });
  const literal = (cell, val) => ({ cell, val });

  function stable(value) {
    if (value === null || typeof value !== 'object') return JSON.stringify(value);
    if (Array.isArray(value))
      return '[' + value.map(stable).join(',') + ']';
    return '{' + Object.keys(value).sort().map(key =>
      JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  }

  function guard(ctx, snapshot) {
    return !!ctx && ctx.domino === true && Number.isInteger(ctx.N) && ctx.N > 0 &&
      !!snapshot && snapshot.version === 2 &&
      Array.isArray(snapshot.st) && snapshot.st.length === ctx.N * ctx.N &&
      snapshot.st.every(value => value === UNKNOWN || value === SAFE || value === MINE) &&
      Array.isArray(snapshot.facts);
  }

  function propOfFact(fact) {
    if (!fact || !Number.isInteger(fact.id) || typeof fact.scope !== 'string')
      return null;
    if (fact.kind === 'prop') return fact.content || null;
    if (fact.kind === 'bound') return countProp(fact.content || fact.bound);
    return null;
  }

  function nextId(snapshot) {
    return 1 + Math.max(0, ...snapshot.facts.filter(fact =>
      fact && fact.kind === 'prop' && fact.scope === snapshot.scope &&
      Number.isSafeInteger(fact.id)).map(fact => fact.id));
  }

  function neighborSet(ctx, cell) {
    const adj = ctx.adj && ctx.adj[cell];
    if (Array.isArray(adj)) return adj.slice();
    const r = Math.floor(cell / ctx.N), c = cell % ctx.N, out = [];
    for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
      if (!dr && !dc) continue;
      const rr = r + dr, cc = c + dc;
      if (rr >= 0 && rr < ctx.N && cc >= 0 && cc < ctx.N)
        out.push(rr * ctx.N + cc);
    }
    return out;
  }

  function orthNeighbors(ctx, cell) {
    return E.orthNeighbors(ctx.N, cell).slice().sort((a, b) => a - b);
  }

  function isImplication(node) {
    return node.prop?.theory === 'implication';
  }

  function isCount(node) {
    return node.prop?.theory === 'count' && node.prop.body &&
      Array.isArray(node.prop.body.cells) &&
      ['min', 'max', 'exact'].includes(node.prop.body.side) &&
      Number.isInteger(node.prop.body.value);
  }

  function isExactRelation(node) {
    const prop = node.prop;
    if (prop?.theory === 'count')
      return prop.body?.side === 'exact' && Array.isArray(prop.body.cells) &&
        prop.body.cells.length > 0;
    return prop?.theory === 'color-difference' && prop.body?.side === 'exact' &&
      Array.isArray(prop.body.positive) && Array.isArray(prop.body.negative);
  }

  function relationOf(prop, snapshot) {
    if (!prop) return null;
    let positive, negative, value;
    if (prop.theory === 'count' && prop.body?.side === 'exact') {
      if (!Array.isArray(prop.body.cells)) return null;
      positive = prop.body.cells;
      negative = [];
      value = prop.body.value;
    } else if (prop.theory === 'color-difference' && prop.body?.side === 'exact') {
      if (!Array.isArray(prop.body.positive) || !Array.isArray(prop.body.negative) ||
          !Number.isInteger(prop.body.value)) return null;
      positive = prop.body.positive;
      negative = prop.body.negative;
      value = prop.body.value;
    } else return null;
    if (positive.some(cell => !Number.isInteger(cell) || cell < 0 || cell >= snapshot.st.length) ||
        negative.some(cell => !Number.isInteger(cell) || cell < 0 || cell >= snapshot.st.length))
      return null;
    value -= positive.filter(cell => snapshot.st[cell] === MINE).length;
    value += negative.filter(cell => snapshot.st[cell] === MINE).length;
    positive = sorted(unique(positive.filter(cell => snapshot.st[cell] === UNKNOWN)));
    negative = sorted(unique(negative.filter(cell => snapshot.st[cell] === UNKNOWN)));
    if ((!positive.length && !negative.length) ||
        value < -negative.length || value > positive.length) return null;
    return { positive, negative, value };
  }

  function combineRelations(a, b, signA, signB) {
    if (!a || !b) return null;
    const weights = new Map();
    const add = (cell, weight) => weights.set(cell, (weights.get(cell) || 0) + weight);
    for (const cell of a.positive) add(cell, signA);
    for (const cell of a.negative) add(cell, -signA);
    for (const cell of b.positive) add(cell, signB);
    for (const cell of b.negative) add(cell, -signB);
    if ([...weights.values()].some(weight => weight < -1 || weight > 1)) return null;
    const positive = sorted([...weights].filter(([, weight]) => weight === 1).map(([cell]) => cell));
    const negative = sorted([...weights].filter(([, weight]) => weight === -1).map(([cell]) => cell));
    const value = signA * a.value + signB * b.value;
    if ((!positive.length && !negative.length) ||
        value < -negative.length || value > positive.length) return null;
    return { positive, negative, value };
  }

  function nodeKey(prop) {
    if (prop?.theory === 'color-difference' && prop.body?.side === 'exact') {
      const forward = stable([
        sorted(prop.body.positive || []),
        sorted(prop.body.negative || []),
        prop.body.value,
      ]);
      const reverse = stable([
        sorted(prop.body.negative || []),
        sorted(prop.body.positive || []),
        -prop.body.value,
      ]);
      return 'difference:' + (forward < reverse ? forward : reverse);
    }
    return 'prop:' + stable(prop);
  }

  function limitsFrom(options) {
    const limits = { ...BUDGETS, ...(options?.budgets || {}) };
    for (const key of Object.keys(BUDGETS))
      if (!Number.isSafeInteger(limits[key]) || limits[key] < 0)
        throw new Error('Invalid partner-exclusion recipe budget: ' + key);
    return limits;
  }

  function defaultInspector(registry) {
    let Ops = null;
    if (typeof module === 'object' && module.exports)
      Ops = require('./proof_operators.js');
    else if (typeof globalThis !== 'undefined')
      Ops = globalThis.HintProofOperators;
    if (!Ops || typeof Ops.createInspector !== 'function')
      throw new Error('Missing public operator inspector for partner-exclusion recipes');
    return Ops.createInspector(registry || Composition.registry);
  }

  function initialState(ctx, snapshot, options) {
    if (options?.state) return options.state;
    if (snapshot.facts.length) return null;
    return State.createState(ctx, snapshot.st, {
      scope: snapshot.scope || 'root', version: snapshot.version || 2,
    });
  }

  /* Validate a complete proposed sequence without mutating the caller's state.
   * Every step goes through the same public inspector the certificate replay
   * uses. The resulting preview state is returned only for the final goal
   * check and is never read as a fact source by the recipe.
   */
  function validateSequence(ctx, snapshot, steps, options = {}) {
    const registry = options.registry || Composition.registry;
    const inspect = options.inspect || defaultInspector(registry);
    let preview = initialState(ctx, snapshot, options);
    if (!preview) return { ok: false, error: 'state-required-for-visible-facts' };
    for (let index = 0; index < steps.length; index++) {
      const step = clone(steps[index]);
      const effect = inspect(ctx, preview, step);
      if (!effect) return { ok: false, error: 'rejected-step:' + index + ':' + step.op };
      const next = State.commitChecked(preview, effect);
      if (!next) return { ok: false, error: 'commit-failed-step:' + index + ':' + step.op };
      preview = next;
    }
    return { ok: true, state: preview };
  }

  function compactTarget(value) {
    if (!value || !Number.isInteger(value.cell)) return null;
    const val = value.value === undefined ? value.val : value.value;
    return val === 0 || val === 1 ? { cell: value.cell, value: val } : null;
  }

  function compile(snapshot, terminal) {
    const steps = [], mapped = new Map(), visited = new Set();
    let id = nextId(snapshot);
    function visit(node) {
      if (visited.has(node)) return;
      visited.add(node);
      for (const parent of node.parents) visit(parent);
      if (!node.step) return;
      const step = clone(node.step), newRef = {
        kind: 'prop', scope: snapshot.scope || 'root', id: id++,
      };
      mapped.set(refKey(node.ref), newRef);
      step.premises = (step.premises || []).map(ref =>
        clone(mapped.get(refKey(ref)) || ref));
      step.claims = (step.claims || []).map(claim => {
        const oldRef = { kind: 'prop', scope: node.ref.scope, id: claim.id };
        mapped.set(refKey(oldRef), newRef);
        return { ...claim, id: newRef.id, prop: clone(claim.prop) };
      });
      step.children = [];
      step.args = step.args || {};
      steps.push(step);
    }
    visit(terminal);
    return steps;
  }

  function buildCandidates(ctx, snapshot, objective, options, limits, stats) {
    const scope = snapshot.scope || 'root';
    const target = compactTarget(objective?.target || ctx.target);
    if (!target || snapshot.st[target.cell] !== UNKNOWN) return [];
    if (Composition.holds(boolProp(target.cell, target.value),
        snapshot, ctx, options.registry || Composition.registry)) return [];

    const nodes = [], byKey = new Map(), relationNodes = [];
    const differenceDone = new Set(), countImplicationDone = new Set();
    const pendingImplications = [];
    const byWhen = new Map(), byThen = new Map();
    let virtualId = nextId(snapshot), order = 0;

    function addNode(prop, settings = {}) {
      const key = nodeKey(prop);
      if (byKey.has(key)) return byKey.get(key);
      if (nodes.length >= limits.nodes) return null;
      let ref, fact;
      if (settings.existingFact) {
        const original = clone(settings.existingFact);
        ref = refOf(original);
        fact = original;
      } else {
        ref = { kind: 'prop', scope, id: virtualId++ };
        fact = { ...clone(ref), content: clone(prop) };
      }
      let step = null;
      if (settings.step) {
        step = clone(settings.step);
        step.kind = 'operator';
        step.premises = step.premises || [];
        step.args = step.args || {};
        step.children = [];
        step.claims = [{ id: ref.id, prop: clone(prop) }];
      }
      const parents = unique(settings.parents || []);
      const node = {
        order: order++, prop: clone(prop), ref, fact, step, parents,
        depth: parents.length ? 1 + Math.max(...parents.map(parent => parent.depth)) : 0,
      };
      nodes.push(node);
      byKey.set(key, node);
      if (isExactRelation(node)) relationNodes.push(node);
      if (isImplication(node)) pendingImplications.push(node);
      return node;
    }

    function addTerminal(prop, step, parents) {
      const ref = { kind: 'prop', scope, id: virtualId++ };
      const prepared = clone(step);
      prepared.kind = 'operator';
      prepared.premises = prepared.premises || [];
      prepared.args = prepared.args || {};
      prepared.children = [];
      prepared.claims = [{ id: ref.id, prop: clone(prop) }];
      const uniqueParents = unique(parents || []);
      return {
        order: order++, prop: clone(prop), ref,
        fact: { ...clone(ref), content: clone(prop) },
        step: prepared, parents: uniqueParents,
        depth: uniqueParents.length
          ? 1 + Math.max(...uniqueParents.map(parent => parent.depth)) : 0,
      };
    }

    // Already published ancestor/current facts remain real references and are
    // never re-published into a private scope.
    for (const fact of snapshot.facts) {
      const prop = propOfFact(fact);
      if (prop) addNode(prop, { existingFact: fact });
    }

    // Authorized clue sources only. Other clue values are never consulted.
    for (const clue of ctx.clues || []) {
      if (!Number.isInteger(clue?.cell) || !Number.isInteger(clue?.value) ||
          snapshot.st[clue.cell] !== SAFE) continue;
      const around = neighborSet(ctx, clue.cell);
      const unknown = sorted(around.filter(cell => snapshot.st[cell] === UNKNOWN));
      const flags = around.filter(cell => snapshot.st[cell] === MINE).length;
      const value = clue.value - flags;
      if (!unknown.length || value < 0 || value > unknown.length) continue;
      addNode(countProp({ cells: unknown, side: 'exact', value }), {
        step: { op: 'count.source', premises: [{ kind: 'clue', cell: clue.cell }], args: {} },
      });
    }

    // Contact capacities from fixed flags in the current board state.
    for (const item of Contact.candidates(ctx, snapshot)) {
      if (nodes.length >= limits.nodes) break;
      const before = nodes.length;
      addNode(clone(item.prop), {
        step: { op: Contact.OPERATOR, premises: [], args: {} },
      });
      if (nodes.length > before) stats.contact++;
    }

    // Existing geometry-only partner implications, e.g. x mine => its sole
    // viable orthogonal neighbour is also a mine.
    for (const item of DominoImplication.candidates(ctx, snapshot)) {
      if (nodes.length >= limits.nodes) break;
      const before = nodes.length;
      addNode(DominoImplication.proposition(item.when.cell, item.then.cell), {
        step: { op: DominoImplication.OPERATOR, premises: [], args: {} },
      });
      if (nodes.length > before) stats.partnerImplications++;
    }

    // Algebraic closure of exact count/difference comparisons. Each new
    // relation is formed from two explicit premises through count.compare, so
    // an arbitrary-length chain remains a sequence of independently checked
    // atoms rather than a private propagated fact.
    function compareClosure() {
      let cursor = 0;
      while (cursor < relationNodes.length && stats.comparisons < limits.comparisons) {
        const a = relationNodes[cursor++];
        for (let j = 0; j < cursor - 1 && stats.comparisons < limits.comparisons; j++) {
          const b = relationNodes[j];
          if (a === b || refKey(a.ref) === refKey(b.ref)) continue;
          stats.comparisons++;
          const ra = relationOf(a.prop, snapshot), rb = relationOf(b.prop, snapshot);
          const pairSnapshot = {
            ...snapshot,
            facts: [clone(a.fact), clone(b.fact)],
          };
          // Reversing both signs negates the same algebraic relation, so one
          // orientation for each relative sign choice is enough.
          for (const signs of [[1, -1], [1, 1]]) {
            const relation = combineRelations(ra, rb, signs[0], signs[1]);
            if (!relation) continue;
            const prop = {
              theory: CountDiff.THEORY,
              body: { ...relation, side: 'exact' },
            };
            const key = nodeKey(prop);
            if (!byKey.has(key) && relationNodes.length >= limits.relations) return;
            const id = virtualId;
            const step = {
              op: CountDiff.OP_COMPARE,
              premises: [clone(a.ref), clone(b.ref)],
              args: { signs: signs.slice() },
              claims: [{ id, prop: clone(prop) }],
            };
            if (!CountDiff.checkCompare(ctx, pairSnapshot, {
              step, claims: step.claims,
              premises: [
                { ref: clone(a.ref), prop: clone(a.prop) },
                { ref: clone(b.ref), prop: clone(b.prop) },
              ],
            })) continue;
            addNode(prop, { step, parents: [a, b] });
            if (nodes.length >= limits.nodes) return;
          }
        }
      }
    }

    function addDifferenceImplications() {
      for (const node of nodes.slice()) {
        if (differenceDone.has(node.order) ||
            node.prop?.theory !== 'color-difference' ||
            node.prop.body?.side !== 'exact' || node.prop.body.value !== 0) continue;
        differenceDone.add(node.order);
        const singleSnapshot = { ...snapshot, facts: [clone(node.fact)] };
        for (const proposal of CountDiff.generateImplications(ctx, singleSnapshot)) {
          const generated = clone(proposal.steps?.[0] || proposal);
          if (generated.op !== CountDiff.OP_IMPLICATION) continue;
          for (const claim of generated.claims || []) {
            if (stats.implications >= limits.implications) return;
            const step = {
              op: CountDiff.OP_IMPLICATION,
              premises: [clone(node.ref)],
              args: {},
              claims: [{ id: virtualId, prop: clone(claim.prop) }],
            };
            if (!CountDiff.checkImplication(ctx, singleSnapshot, {
              step, claims: step.claims,
              premises: [{ ref: clone(node.ref), prop: node.prop }],
            })) continue;
            const before = nodes.length;
            const added = addNode(claim.prop, { step, parents: [node] });
            if (!added) return;
            if (nodes.length > before) stats.implications++;
          }
        }
      }
    }

    function addCountImplications(includeExact = false) {
      for (const node of nodes.slice()) {
        if (countImplicationDone.has(node.order) || !isCount(node)) continue;
        if (!includeExact && node.prop.body.side === 'exact') continue;
        countImplicationDone.add(node.order);
        const body = node.prop.body, cells = sorted(unique(body.cells));
        for (const a of cells) for (const b of cells) {
          if (a === b || stats.implications >= limits.implications) continue;
          const props = [];
          if (body.side !== 'min' && body.value <= 1)
            props.push(implicationProp(literal(a, MINE), literal(b, SAFE)));
          if (body.side !== 'max' && body.value >= cells.length - 1)
            props.push(implicationProp(literal(a, SAFE), literal(b, MINE)));
          for (const prop of props) {
            if (stats.implications >= limits.implications) return;
            const step = {
              op: 'bool.count-implication', premises: [clone(node.ref)], args: {},
              claims: [{ id: virtualId, prop: clone(prop) }],
            };
            const before = nodes.length;
            const added = addNode(prop, { step, parents: [node] });
            if (!added) return;
            if (nodes.length > before) stats.implications++;
          }
        }
      }
    }

    function closeTransitive() {
      const key = literalValue => literalValue.cell + ':' + literalValue.val;
      while (pendingImplications.length && stats.transitivity < limits.transitivity) {
        const fresh = pendingImplications.shift();
        const pairs = [];
        for (const other of byThen.get(key(fresh.prop.body.when)) || [])
          pairs.push([other, fresh]);
        for (const other of byWhen.get(key(fresh.prop.body.then)) || [])
          pairs.push([fresh, other]);
        for (const [first, second] of pairs) {
          if (stats.transitivity >= limits.transitivity) break;
          stats.transitivity++;
          if (same(first.prop.body.when, second.prop.body.then)) continue;
          const prop = implicationProp(first.prop.body.when, second.prop.body.then);
          addNode(prop, {
            step: {
              op: 'bool.transitive',
              premises: [clone(first.ref), clone(second.ref)], args: {},
            },
            parents: [first, second],
          });
        }
        const whenKey = key(fresh.prop.body.when);
        const thenKey = key(fresh.prop.body.then);
        if (!byWhen.has(whenKey)) byWhen.set(whenKey, []);
        if (!byThen.has(thenKey)) byThen.set(thenKey, []);
        byWhen.get(whenKey).push(fresh);
        byThen.get(thenKey).push(fresh);
      }
    }

    function addExclusions() {
      for (const node of nodes.slice()) {
        if (!isImplication(node) || node.prop.body.when.val !== MINE ||
            node.prop.body.then.val !== MINE) continue;
        const x = node.prop.body.when.cell, y = node.prop.body.then.cell;
        if (snapshot.st[x] !== UNKNOWN || snapshot.st[y] !== UNKNOWN ||
            x === y || !orthNeighbors(ctx, x).includes(y)) continue;
        const around = unique([...orthNeighbors(ctx, x), ...orthNeighbors(ctx, y)])
          .filter(cell => cell !== x && cell !== y && snapshot.st[cell] === UNKNOWN)
          .sort((a, b) => a - b);
        for (const z of around) {
          const prop = countProp({ cells: [x, z], side: 'max', value: 1 });
          addNode(prop, {
            step: {
              op: Exclusion.OPERATOR, premises: [clone(node.ref)], args: {},
            },
            parents: [node],
          });
        }
      }
    }

    function addRemainders() {
      const exacts = nodes.filter(node => isCount(node) &&
        node.prop.body.side === 'exact' && node.prop.body.value > 0);
      const uppers = nodes.filter(node => isCount(node) &&
        node.prop.body.side !== 'min');
      for (const whole of exacts) {
        const wholeCells = new Set(whole.prop.body.cells);
        for (const part of uppers) {
          if (whole === part || !part.prop.body.cells.length) continue;
          const partCells = new Set(part.prop.body.cells);
          if (partCells.size >= wholeCells.size ||
              [...partCells].some(cell => !wholeCells.has(cell))) continue;
          const rest = sorted([...wholeCells].filter(cell => !partCells.has(cell)));
          const value = whole.prop.body.value - part.prop.body.value;
          if (!rest.length || value <= 0 || value > rest.length) continue;
          addNode(countProp({ cells: rest, side: 'min', value }), {
            step: {
              op: 'count.remainder',
              premises: [clone(whole.ref), clone(part.ref)], args: {},
            },
            parents: [whole, part],
          });
        }
      }
    }

    function routeTo(cell, destination) {
      const matches = nodes.filter(node => isImplication(node) &&
        node.prop.body.when.cell === cell && node.prop.body.when.val === MINE &&
        node.prop.body.then.cell === destination.cell &&
        node.prop.body.then.val === destination.value);
      if (!matches.length) return null;
      matches.sort((a, b) => a.depth - b.depth || a.order - b.order);
      return matches[0];
    }

    function partnerCoverPlan() {
      if (target.value !== SAFE) return null;
      const orth = orthNeighbors(ctx, target.cell);
      if (orth.some(cell => snapshot.st[cell] === MINE)) return null;
      const partners = orth.filter(cell => snapshot.st[cell] === UNKNOWN);
      if (!partners.length) return null;
      const sources = nodes.filter(node => isCount(node) &&
        node.ref.scope === scope &&
        node.prop.body.side !== 'min' &&
        node.prop.body.cells.includes(target.cell));
      const covers = [];
      for (const partner of partners) {
        const source = sources.find(node => {
          const body = node.prop.body;
          if (!body.cells.includes(partner)) return false;
          const known = body.cells.filter(cell => snapshot.st[cell] === MINE).length;
          const remaining = body.value - known;
          return remaining >= 0 && remaining <= 1;
        });
        if (!source) return null;
        covers.push(source);
      }
      const uniqueCovers = unique(covers);
      const prop = boolProp(target.cell, SAFE);
      const step = {
        op: DominoCover.OPERATOR,
        premises: uniqueCovers.map(node => clone(node.ref)),
        args: {}, claims: [{ id: virtualId, prop: clone(prop) }],
      };
      return addTerminal(prop, step, uniqueCovers);
    }

    function coverPlans() {
      const floors = nodes.filter(node => isCount(node) &&
        node.prop.body.side !== 'max' && node.prop.body.value > 0);
      const plans = [];
      for (const floor of floors) {
        const routes = [];
        for (const cell of floor.prop.body.cells) {
          const route = routeTo(cell, target);
          if (route) routes.push(route);
        }
        const uncovered = floor.prop.body.cells.length -
          new Set(routes.map(route => route.prop.body.when.cell)).size;
        if (uncovered >= floor.prop.body.value) continue;
        const uniqueRoutes = unique(routes);
        if (!uniqueRoutes.length) continue;
        const prop = boolProp(target.cell, target.value);
        const step = {
          op: 'bool.cover',
          premises: [
            clone(floor.ref),
            ...uniqueRoutes.map(node => clone(node.ref)),
          ],
          args: {}, claims: [{ id: virtualId, prop: clone(prop) }],
        };
        plans.push(addTerminal(prop, step, [floor, ...uniqueRoutes]));
      }
      return plans;
    }

    function closeLocalAtoms() {
      addCountImplications();
      // Partner exclusion can feed a new safe-cell implication, which can feed
      // another transitive implication; keep this algebraic closure bounded.
      for (let round = 0; round < 3; round++) {
        const before = nodes.length;
        closeTransitive();
        addExclusions();
        addCountImplications();
        if (nodes.length === before) break;
      }
      addRemainders();
    }

    function collectCandidates() {
      const terminals = [];
      const directCover = partnerCoverPlan();
      if (directCover?.step) terminals.push(directCover);
      terminals.push(...coverPlans());

      const registry = options.registry || Composition.registry;
      const inspect = options.inspect || defaultInspector(registry);
      const output = [], seenSequences = new Set();
      terminals.sort((a, b) =>
        Number(b === directCover) - Number(a === directCover) ||
        a.depth - b.depth || a.order - b.order);
      for (const terminal of terminals) {
        if (output.length >= limits.candidates) break;
        const steps = compile(snapshot, terminal);
        if (!steps.length) continue;
        const signature = stable(steps);
        if (seenSequences.has(signature)) continue;
        seenSequences.add(signature);
        const checked = validateSequence(ctx, snapshot, steps, {
          state: options.state, registry, inspect,
        });
        if (!checked.ok) continue;
        if (!Composition.holds(boolProp(target.cell, target.value),
            State.snapshot(checked.state), ctx, registry)) continue;
        output.push({
          steps,
          provider: 'composition',
          trust: 'atomic',
          variant: VARIANT,
          discoveryEffort: steps.length,
        });
      }
      return output;
    }

    // Geometry/contact/remainder alone often completes a proof. Try that
    // cheap route before any count-comparison chain work.
    closeLocalAtoms();
    const direct = collectCandidates();
    if (direct.length) return direct;

    compareClosure();
    addDifferenceImplications();
    addCountImplications();
    for (let round = 0; round < 3; round++) {
      const before = nodes.length;
      closeTransitive();
      addExclusions();
      addCountImplications();
      if (nodes.length === before) break;
    }
    addRemainders();
    const compared = collectCandidates();
    if (compared.length) return compared;
    // Exact-count implications are a valid fallback, but kept after the
    // comparison path so a count-derived partner chain is not hidden by a
    // longer direct reloading of the same single clue.
    addCountImplications(true);
    for (let round = 0; round < 2; round++) {
      const before = nodes.length;
      closeTransitive();
      addExclusions();
      if (nodes.length === before) break;
    }
    addRemainders();
    return collectCandidates();
  }

  function* generate(ctx, snapshot, objective, options = {}) {
    if (!guard(ctx, snapshot)) return;
    const target = compactTarget(objective?.target || ctx.target);
    if (!target || snapshot.st[target.cell] !== UNKNOWN) return;
    const limits = limitsFrom(options);
    if (!limits.candidates) return;
    const stats = options.stats || {};
    Object.assign(stats, {
      contact: 0, partnerImplications: 0, comparisons: 0,
      implications: 0, transitivity: 0, candidates: 0,
    });

    const candidates = buildCandidates(ctx, snapshot, objective, options, limits, stats);
    for (const candidate of candidates) {
      stats.candidates++;
      yield candidate;
    }
  }

  return Object.freeze({
    VARIANT,
    budgets: BUDGETS,
    guard,
    generate,
    propose: generate,
    validateSequence,
  });
});
