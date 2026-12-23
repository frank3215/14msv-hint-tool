/* Opaque proof states and revision-bound, independently checked effects. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.HintProofState = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';
  const states = new WeakMap(), effects = new WeakMap();
  const capabilities = new Set();
  const clone = value => {
    if (value == null || typeof value !== 'object') return value;
    if (ArrayBuffer.isView(value)) return Array.from(value);
    if (value instanceof ArrayBuffer) return value.slice(0);
    if (Array.isArray(value)) return value.map(clone);
    if (value instanceof Map) return new Map([...value].map(([k, v]) => [clone(k), clone(v)]));
    if (value instanceof Set) return new Set([...value].map(clone));
    return Object.fromEntries(Object.entries(value).map(([k, v]) => [k, clone(v)]));
  };
  const refKey = r => JSON.stringify([r.kind || 'prop', r.scope, r.id]);
  const contentKey = (kind, content) => JSON.stringify(kind === 'bound'
    ? ['count', content.cells, content.side, content.value] : kind==='prop'&&content.theory==='count'
      ? ['count',content.body.cells,content.body.side,content.body.value] : [kind, content]);
  const validScope = scope => (typeof scope === 'string' && scope.length > 0) ||
    (Number.isSafeInteger(scope) && scope >= 0);
  const validRef = r => r && (r.kind === undefined || typeof r.kind === 'string') && validScope(r.scope) &&
    Number.isSafeInteger(r.id) && r.id > 0;
  const cellsOK = (cells, n) => Array.isArray(cells) && cells.length > 0 &&
    cells.every((c, i) => Number.isInteger(c) && c >= 0 && c < n && (!i || cells[i - 1] < c));
  const boundOK = (b, n) => b && cellsOK(b.cells, n) && ['min', 'max', 'exact'].includes(b.side) &&
    Number.isInteger(b.value) && b.value >= 0 && b.value <= b.cells.length;
  const propOK = p => p && typeof p.theory === 'string' && p.theory.length > 0 && p.body && typeof p.body === 'object';
  const get = state => states.get(state);
  function handle(data) {
    const state = Object.freeze({});
    states.set(state, data);
    return state;
  }
  function createState(ctx, st, options = {}) {
    const scope = options.scope === undefined ? 'root' : options.scope;
    const version = options.version === undefined ? 2 : options.version;
    if (!ctx || !st || !Number.isSafeInteger(st.length) || st.length < 1 ||
        !Array.from(st).every(v => v === -1 || v === 0 || v === 1) ||
        !validScope(scope) || ![1, 2].includes(version)) return null;
    return handle({ ctx: clone(ctx), originalCtx: ctx, st: Array.from(st), scope, version, revision: 0,
      facts: new Map(), next: new Map(), assumptions: [], assumeConflicts: [],
      scopes: new Set([scope]), ancestry: [] });
  }
  function snapshot(state) {
    const d = get(state);
    return d ? { st: d.st.slice(), facts: clone([...d.facts.values()]), scope: d.scope,
      version: d.version, revision: d.revision, assumptions: clone(d.assumptions),
      assumeConflicts: clone(d.assumeConflicts) } : null;
  }
  function readFact(state, ref) {
    const d = get(state);
    return d && validRef(ref) ? clone(d.facts.get(refKey(ref)) || null) : null;
  }
  function listFacts(state) { return snapshot(state)?.facts || []; }
  function nextId(state, kind = 'bound') {
    const d = get(state);
    return d && typeof kind === 'string' ? (d.next.get(kind) || 1) : null;
  }
  function record(d, definition, step, refs, reads, revision) {
    const content = clone(definition.content || definition.bound);
    const fact = { kind: definition.kind, scope: d.scope, id: definition.id, content,
      ...(definition.kind === 'bound' ? { bound: clone(content) } : {}),
      step: clone(step), revision, refs: clone(refs || []), reads: clone(reads || []) };
    d.facts.set(refKey(fact), fact);
    d.next.set(fact.kind, fact.id + 1);
  }
  function forkState(parent, assumptions = [], options = {}) {
    const p = get(parent), scope = options.scope;
    if (!p || !validScope(scope) || p.scopes.has(scope) && scope !== p.scope || !Array.isArray(assumptions) ||
        !Array.isArray(options.imports === undefined ? [] : options.imports)) return null;
    const imports = options.imports || [], facts = new Map(), seen = new Set();
    for (const ref of imports) {
      if (!validRef(ref) || seen.has(refKey(ref)) || !p.facts.has(refKey(ref))) return null;
      seen.add(refKey(ref)); facts.set(refKey(ref), clone(p.facts.get(refKey(ref))));
    }
    const d = { ctx: p.ctx, originalCtx: p.originalCtx, st: p.st.slice(), scope, version: p.version,
      revision: 0, facts, next: new Map(), assumptions: clone(p.assumptions),
      assumeConflicts: clone(p.assumeConflicts), scopes: new Set([...p.scopes, scope]),
      ancestry: scope === p.scope ? p.ancestry.slice() : [...p.ancestry, p.scope] };
    if (scope === p.scope) for (const f of facts.values())
      if (f.scope === scope) d.next.set(f.kind, Math.max(d.next.get(f.kind) || 1, f.id + 1));
    const cells = new Set(), localBounds = [], boundAssumptions = new Set();
    for (const a of assumptions) {
      if (!a || typeof a !== 'object') return null;
      if (a.kind === 'prop') {
        const id=d.next.get('prop')||1;
        if(!propOK(a.prop)||boundAssumptions.has(contentKey('prop',a.prop)))return null;
        boundAssumptions.add(contentKey('prop',a.prop));
        record(d,{kind:'prop',id,content:a.prop},{kind:'assumption',assumption:clone(a)},[],[],1);
      } else if (a.kind === 'bound' || a.kind === 'count') {
        const b = a.content || a.bound || { cells: a.cells, side: a.side || 'exact', value: a.value };
        const id = a.id === undefined ? (d.next.get('bound') || 1) + localBounds.length : a.id;
        const contentKey = JSON.stringify([b.cells, b.side, b.value]);
        if (!boundOK(b, d.st.length) || boundAssumptions.has(contentKey) ||
            id !== (d.next.get('bound') || 1) + localBounds.length) return null;
        boundAssumptions.add(contentKey);
        localBounds.push({ kind: 'bound', id, content: b });
      } else {
        if (a.kind !== undefined && a.kind !== 'cell') return null;
        const { cell, val } = a;
        if (!Number.isInteger(cell) || cell < 0 || cell >= d.st.length ||
            (val !== 0 && val !== 1) || cells.has(cell)) return null;
        cells.add(cell);
        if (d.st[cell] !== -1 && d.st[cell] !== val)
          d.assumeConflicts.push({ type: 'assume-conflict', cell, expected: d.st[cell], val, scope });
        else d.st[cell] = val;
      }
    }
    d.assumptions.push(...clone(assumptions));
    d.revision = assumptions.length ? 1 : 0;
    for (const b of localBounds) record(d, b, { kind: 'assumption', assumption: clone(b) }, [], [], d.revision);
    return handle(d);
  }
  function key(state) {
    const d = get(state);
    if (!d) return null;
    const contents = [...new Set([...d.facts.values()].map(f => contentKey(f.kind, f.content)))].sort();
    const assumptions = d.assumptions.map(a => {
      const b = a.content || a.bound;
      return JSON.stringify(a.kind==='prop'?['prop',a.prop]:b ? ['bound', b.cells, b.side, b.value] : a.kind === 'bound' || a.kind === 'count'
        ? ['bound', a.cells, a.side || 'exact', a.value] : ['cell', a.cell, a.val]);
    }).sort();
    return JSON.stringify([d.version, d.st, contents, assumptions,
      ['conn', 'outside', 'triple', 'quad', 'wall', 'multi', 'liar'].map(k => !!d.ctx[k]), d.ctx.total]);
  }
  function projectKnown(fact, snap) {
    const b = fact?.content || fact?.bound || fact, st = snap?.st;
    if (!st || !boundOK(b, st.length)) return null;
    const cells = b.cells.filter(c => st[c] === -1), known = b.cells.filter(c => st[c] === 1).length;
    const remaining = b.value - known;
    const conflict = b.side === 'exact' ? remaining < 0 || remaining > cells.length
      : b.side === 'min' ? remaining > cells.length : remaining < 0;
    const value = b.side === 'min' ? Math.max(0, remaining)
      : b.side === 'max' ? Math.min(cells.length, remaining) : remaining;
    return { cells, side: b.side, value, known, remaining, conflict };
  }
  // The trusted Operators module takes this capability once at bootstrap.
  // Afterwards neither a checker registry nor a public effect mint is available.
  function claimCapability(role) {
    if (capabilities.has(role)) return null;
    capabilities.add(role);
    return function bindInspector(checker) {
      if (typeof checker !== 'function') throw new Error('Invalid proof inspector');
      return (ctx, state, step) => inspectChecked(checker, ctx, state, step);
    };
  }
  function claimOperatorCapability() { return claimCapability('operators'); }
  function claimCertificateCapability() { return claimCapability('certificate'); }
  function matchesContext(ctx, state) { return get(state)?.originalCtx === ctx; }
  function context(state) { return clone(get(state)?.ctx || null); }
  function prepare(d, payload) {
    if (!payload || !Array.isArray(payload.facts) || !Array.isArray(payload.assignments)) return null;
    const next = new Map(d.next), cells = new Set(), existing = new Set([...d.facts.values()].map(f => contentKey(f.kind, f.content)));
    for (const f of payload.facts) {
      if (!f || typeof f.kind !== 'string' || f.scope !== undefined && f.scope !== d.scope ||
          f.id !== (next.get(f.kind) || 1) ||
          (f.kind === 'prop' ? !propOK(f.content) : f.kind === 'bound' ? !boundOK(f.content || f.bound, d.st.length)
            : !['weighted-count', 'weighted-parity', 'linear-bound', 'mine-fact', 'liar-fact'].includes(f.kind) ||
              !f.content || typeof f.content !== 'object')) return null;
      next.set(f.kind, f.id + 1);
      const key = contentKey(f.kind, f.content || f.bound);
      if (d.version === 2 && existing.has(key)) return null;
      existing.add(key);
    }
    const after = d.st.slice();
    for (const a of payload.assignments) {
      if (!a || !Number.isInteger(a.cell) || a.cell < 0 || a.cell >= after.length ||
          (a.val !== 0 && a.val !== 1) || cells.has(a.cell) || after[a.cell] !== -1) return null;
      cells.add(a.cell); after[a.cell] = a.val;
    }
    if (!payload.facts.length && !payload.assignments.length) return null;
    return after;
  }
  function inspectChecked(checker, ctx, state, step) {
    const d = get(state);
    if (!d || d.originalCtx !== ctx) return null;
    try {
      const input = clone(step), payload = checker(clone(d.ctx), snapshot(state), input);
      const after = prepare(d, payload);
      if (!after) return null;
      const data = clone({ ...payload, step: input, before: d.st, after,
        scope: d.scope, version: d.version, revision: d.revision });
      const effect = Object.freeze(clone(data));
      effects.set(effect, { state, revision: d.revision, data });
      return effect;
    } catch (_) { return null; }
  }
  function commitChecked(state, effect) {
    const d = get(state), e = effects.get(effect);
    if (!d || !e || e.state !== state || e.revision !== d.revision) return null;
    const after = prepare(d, e.data);
    if (!after) return null;
    const revision = d.revision + 1, next = { ...d, facts: new Map(d.facts), next: new Map(d.next), st: after, revision };
    for (const f of e.data.facts) record(next, f, e.data.step, e.data.refs, e.data.reads, revision);
    effects.delete(effect);
    return handle(next);
  }
  return Object.freeze({ createState, snapshot, forkState, readFact, listFacts, nextId, key,
    projectKnown, commitChecked, commitEffect: commitChecked,
    claimOperatorCapability, claimCertificateCapability, matchesContext, context });
});
