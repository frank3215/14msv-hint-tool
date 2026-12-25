/* Human-readable small local enumeration view for existing [W] wall-chain
 * certificates.
 *
 * The certificate remains the mathematical object. This view picks a small
 * visible focus (the target plus unknown cells seen by at least two
 * authorized clues and orthogonally adjacent to a known flag), lists every
 * mine/empty combination of that focus, explains each certificate relation
 * with local ring/flag-block geometry, filters the focus schemes step by step
 * through the certificate's own clues and premises, and checks every original
 * step fact against the schemes left after that step. It never treats cells
 * outside the focus as empty and never claims the remaining local schemes are
 * full-board solutions.
 *
 * Every public entry freshly calls the public Certificate.verifyProof. A
 * supplied trace is compared field-for-field with that fresh replay; it can
 * never bypass verification. Raw deep claims are rejected.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(
      require('./engine.js'),
      require('./proof_core.js'),
      require('./proof_view.js'),
      () => require('./proof_unique_intersection_chain_view.js')
    );
  else
    root.HintWallProjectedEnumerationView = factory(
      root.HintEngine,
      root.HintProofCore,
      root.HintProofView,
      () => root.HintProofUniqueIntersectionChainView
    );
})(typeof self !== 'undefined' ? self : this, function (E, Core, View, getChainView) {
  'use strict';

  const { SAFE, MINE, UNK } = Core;
  const DEFAULTS = Object.freeze({
    maxFocus: 4,
    maxModels: 16,
    maxFinalSchemes: 4,
  });
  const MAX_OPS = 24;
  const NON_WALL_FLAGS = [
    'multi', 'liar', 'cancellation', 'cross', 'domino', 'snake',
    'conn', 'outside', 'quad', 'triple', 'p', 'e', 'balance',
  ];

  let cachedCertificate = null;

  function publicCertificate() {
    if (cachedCertificate && typeof cachedCertificate.verifyProof === 'function')
      return cachedCertificate;
    if (typeof module === 'object' && module.exports) {
      try { cachedCertificate = require('./proof_certificate.js'); }
      catch (_) { cachedCertificate = null; }
    } else {
      const scope = typeof self !== 'undefined' ? self
        : typeof globalThis !== 'undefined' ? globalThis : null;
      cachedCertificate = scope && scope.HintProofCertificate || null;
    }
    return cachedCertificate && typeof cachedCertificate.verifyProof === 'function'
      ? cachedCertificate : null;
  }

  const isPlain = value => Boolean(value) && typeof value === 'object' &&
    !Array.isArray(value) && !ArrayBuffer.isView(value);
  const ownStringKeys = value => Reflect.ownKeys(value)
    .filter(key => typeof key === 'string');
  const hasSymbolKeys = value => Reflect.ownKeys(value)
    .some(key => typeof key !== 'string');

  function exactKeys(value, keys) {
    if (!isPlain(value) || hasSymbolKeys(value)) return false;
    const own = ownStringKeys(value);
    if (own.length !== keys.length) return false;
    for (const key of keys)
      if (!Object.prototype.hasOwnProperty.call(value, key)) return false;
    return true;
  }

  function cloneData(value, seen = new Map()) {
    if (value === null || typeof value !== 'object') {
      if (typeof value === 'function' || typeof value === 'symbol' ||
          typeof value === 'bigint')
        throw new Error('不可克隆的值');
      return value;
    }
    if (ArrayBuffer.isView(value)) return Array.from(value);
    if (seen.has(value)) throw new Error('循环引用');
    seen.set(value, true);
    let result;
    if (Array.isArray(value)) {
      result = value.map(item => cloneData(item, seen));
    } else {
      if (!isPlain(value) || hasSymbolKeys(value)) throw new Error('不可克隆的对象');
      result = {};
      for (const key of ownStringKeys(value))
        result[key] = cloneData(value[key], seen);
    }
    seen.delete(value);
    return result;
  }

  function sameValue(left, right) {
    if (left === right) return true;
    if (typeof left === 'number' && typeof right === 'number' &&
        Number.isNaN(left) && Number.isNaN(right)) return true;
    if (left === null || right === null ||
        typeof left !== 'object' || typeof right !== 'object') return false;
    if (ArrayBuffer.isView(left) || ArrayBuffer.isView(right)) {
      if (!ArrayBuffer.isView(left) || !ArrayBuffer.isView(right) ||
          left.length !== right.length) return false;
      for (let i = 0; i < left.length; i++)
        if (left[i] !== right[i]) return false;
      return true;
    }
    if (Array.isArray(left) || Array.isArray(right)) {
      if (!Array.isArray(left) || !Array.isArray(right) ||
          left.length !== right.length) return false;
      for (let i = 0; i < left.length; i++)
        if (!sameValue(left[i], right[i])) return false;
      return true;
    }
    if (!isPlain(left) || !isPlain(right) ||
        hasSymbolKeys(left) || hasSymbolKeys(right)) return false;
    const leftKeys = ownStringKeys(left).sort();
    const rightKeys = ownStringKeys(right).sort();
    if (leftKeys.length !== rightKeys.length ||
        leftKeys.some((key, index) => key !== rightKeys[index])) return false;
    for (const key of leftKeys)
      if (!sameValue(left[key], right[key])) return false;
    return true;
  }

  // Reject any claims key anywhere, including nested raw objects and cycles.
  function hasIllegalClaims(value, seen = new WeakSet(), depth = 0) {
    if (depth > 64) return true;
    if (value === null || typeof value !== 'object') return false;
    if (seen.has(value)) return true;
    seen.add(value);
    let keys;
    try { keys = Reflect.ownKeys(value); }
    catch (_) { return true; }
    if (!Array.isArray(value)) {
      for (const key of keys) if (key === 'claims') return true;
    }
    for (const key of keys) {
      if (typeof key !== 'string') continue;
      let child;
      try { child = value[key]; }
      catch (_) { return true; }
      if (hasIllegalClaims(child, seen, depth + 1)) return true;
    }
    return false;
  }

  function validStateArray(value, n) {
    if ((!Array.isArray(value) && !ArrayBuffer.isView(value)) ||
        value.length !== n) return null;
    const out = Array.from(value);
    for (const item of out)
      if (item !== UNK && item !== SAFE && item !== MINE) return null;
    return out;
  }

  function stateEquals(left, right) {
    if (!left || !right || left.length !== right.length) return false;
    for (let i = 0; i < left.length; i++)
      if (left[i] !== right[i]) return false;
    return true;
  }

  function validCells(cells, n, maxLength = 8) {
    if (!Array.isArray(cells) || !cells.length || cells.length > maxLength)
      return false;
    for (let i = 0; i < cells.length; i++) {
      const cell = cells[i];
      if (!Number.isInteger(cell) || cell < 0 || cell >= n) return false;
      if (i && cells[i - 1] >= cell) return false;
    }
    return true;
  }

  function validFactShape(fact, n) {
    if (!isPlain(fact) || hasSymbolKeys(fact)) return false;
    if (fact.kind === 'count') {
      if (!exactKeys(fact, ['cells', 'kind', 'lo', 'hi']) ||
          !validCells(fact.cells, n, 6) ||
          !Number.isInteger(fact.lo) || !Number.isInteger(fact.hi) ||
          fact.lo < 0 || fact.lo > fact.hi || fact.hi > fact.cells.length ||
          (fact.lo === 0 && fact.hi === fact.cells.length)) return false;
      return true;
    }
    if (fact.kind === 'same') {
      return exactKeys(fact, ['cells', 'kind']) &&
        Array.isArray(fact.cells) && fact.cells.length === 2 &&
        validCells(fact.cells, n, 2);
    }
    if (fact.kind === 'exclude') {
      return exactKeys(fact, ['cells', 'kind', 'mask']) &&
        validCells(fact.cells, n, 6) &&
        Number.isInteger(fact.mask) && fact.mask >= 0 &&
        fact.mask < 2 ** fact.cells.length;
    }
    return false;
  }

  function cloneFact(fact) {
    if (fact.kind === 'count')
      return { cells: fact.cells.slice(), kind: 'count', lo: fact.lo, hi: fact.hi };
    if (fact.kind === 'same')
      return { cells: fact.cells.slice(), kind: 'same' };
    return { cells: fact.cells.slice(), kind: 'exclude', mask: fact.mask };
  }

  function popcount(mask) {
    let count = 0;
    for (; mask; mask &= mask - 1) count++;
    return count;
  }

  function relationAllowsMask(fact, mask) {
    if (fact.kind === 'count') {
      const count = popcount(mask);
      return count >= fact.lo && count <= fact.hi;
    }
    if (fact.kind === 'same') return mask === 0 || mask === 3;
    if (fact.kind === 'exclude') return mask !== fact.mask;
    return false;
  }

  function allowedLengths(value) {
    if (value === 0) return [];
    if (value === 8) return [8];
    const text = String(value);
    if (!/^[1-8]+$/.test(text)) return null;
    return [...text].map(Number);
  }

  function domainNecessary(ring, domain, fact) {
    const positions = fact.cells.map(cell => ring.indexOf(cell));
    if (positions.some(index => index < 0)) return false;
    for (const domainMask of domain) {
      let mask = 0;
      for (let i = 0; i < positions.length; i++)
        if (domainMask & (1 << positions[i])) mask |= 1 << i;
      if (!relationAllowsMask(fact, mask)) return false;
    }
    return true;
  }

  // The three positive ring/flag-block properties requested by the view.
  // They are found from the actual ring, known flags, actual blocking ends,
  // and the clue's allowed segment lengths; no fixed coordinates are used.
  function generateReadableCandidates(base, clue, focusSet) {
    const ring = E.wallRing(base.N, base.N, clue.cell);
    const lengths = allowedLengths(clue.value);
    if (!lengths) return [];
    const domain = E.wallDomain(ring, clue.value, base.before);
    if (!domain.length) return [];
    const stateAt = index => {
      const cell = ring[index];
      return cell < 0 ? SAFE : base.before[cell];
    };
    const unknownEligible = cell => cell >= 0 &&
      base.before[cell] === UNK && (!focusSet || focusSet.has(cell));
    const candidates = [];
    const seen = new Set();
    const add = candidate => {
      if (!candidate.fact.cells.every(unknownEligible)) return;
      if (!domainNecessary(ring, domain, candidate.fact)) return;
      const key = JSON.stringify([
        candidate.type, candidate.fact, candidate.flag,
        candidate.left, candidate.right, candidate.side, candidate.other,
        candidate.outer, candidate.leftOuter, candidate.rightOuter,
      ]);
      if (seen.has(key)) return;
      seen.add(key);
      candidates.push(candidate);
    };

    for (let flagIndex = 0; flagIndex < 8; flagIndex++) {
      if (stateAt(flagIndex) !== MINE) continue;
      const flagCell = ring[flagIndex];
      if (flagCell < 0) continue;

      // (2,3)-style reading without a 1-cell segment: a lone flag is invalid,
      // so its two ring flanks cannot both be empty.
      if (lengths.length && !lengths.includes(1)) {
        const leftIndex = (flagIndex + 7) & 7;
        const rightIndex = (flagIndex + 1) & 7;
        const leftCell = ring[leftIndex];
        const rightCell = ring[rightIndex];
        const leftState = stateAt(leftIndex);
        const rightState = stateAt(rightIndex);
        if (unknownEligible(leftCell) && unknownEligible(rightCell)) {
          const cells = [leftCell, rightCell].sort((a, b) => a - b);
          add({
            type: 'flag-no-single', clue: clue.cell, value: clue.value,
            lengths: lengths.slice(), flag: flagCell,
            left: leftCell, right: rightCell, flanks: [leftCell, rightCell],
            fact: { kind: 'count', cells, lo: 1, hi: 2 },
          });
        } else if (unknownEligible(leftCell) && rightState === SAFE) {
          add({
            type: 'flag-no-single', clue: clue.cell, value: clue.value,
            lengths: lengths.slice(), flag: flagCell,
            left: leftCell, right: rightCell, flanks: [leftCell, rightCell],
            forced: leftCell, blockedOther: rightCell,
            fact: { kind: 'count', cells: [leftCell], lo: 1, hi: 1 },
          });
        } else if (unknownEligible(rightCell) && leftState === SAFE) {
          add({
            type: 'flag-no-single', clue: clue.cell, value: clue.value,
            lengths: lengths.slice(), flag: flagCell,
            left: leftCell, right: rightCell, flanks: [leftCell, rightCell],
            forced: rightCell, blockedOther: leftCell,
            fact: { kind: 'count', cells: [rightCell], lo: 1, hi: 1 },
          });
        }
      }

      // (1,3)-style reading without a 2-cell segment: if one side plus the
      // flag are mines and the side's outer end is known empty/off-board, the
      // run cannot stop at length 2 and must extend through the other side.
      if (!lengths.includes(2) && lengths.some(length => length >= 3)) {
        const targetLength = lengths.includes(3)
          ? 3 : Math.min(...lengths.filter(length => length >= 3));
        for (const direction of [1, -1]) {
          const sideIndex = (flagIndex + direction + 8) & 7;
          const outerIndex = (flagIndex + 2 * direction + 16) & 7;
          const otherIndex = (flagIndex - direction + 8) & 7;
          const sideCell = ring[sideIndex];
          const otherCell = ring[otherIndex];
          const outerCell = ring[outerIndex];
          if (!unknownEligible(sideCell) || !unknownEligible(otherCell)) continue;
          if (stateAt(outerIndex) !== SAFE) continue;
          const cells = [sideCell, otherCell].sort((a, b) => a - b);
          const mask = 1 << cells.indexOf(sideCell);
          add({
            type: 'flag-blocked-extension', clue: clue.cell, value: clue.value,
            lengths: lengths.slice(), flag: flagCell,
            side: sideCell, other: otherCell, outer: outerCell,
            outerOffboard: outerCell < 0, targetLength,
            fact: { kind: 'exclude', cells, mask },
          });
        }
      }

      // With both outer ends known empty/off-board and a (1,3)-style reading,
      // the flag's two flanks are either both empty (1-run) or both mines
      // (3-run); one mine and one empty would make a forbidden 2-run.
      if (lengths.includes(1) && lengths.includes(3) &&
          !lengths.includes(2)) {
        const leftIndex = (flagIndex + 7) & 7;
        const rightIndex = (flagIndex + 1) & 7;
        const leftOuterIndex = (flagIndex + 6) & 7;
        const rightOuterIndex = (flagIndex + 2) & 7;
        const leftCell = ring[leftIndex];
        const rightCell = ring[rightIndex];
        if (unknownEligible(leftCell) && unknownEligible(rightCell) &&
            stateAt(leftOuterIndex) === SAFE &&
            stateAt(rightOuterIndex) === SAFE) {
          const cells = [leftCell, rightCell].sort((a, b) => a - b);
          add({
            type: 'flag-flanks-same', clue: clue.cell, value: clue.value,
            lengths: lengths.slice(), flag: flagCell,
            left: leftCell, right: rightCell,
            leftOuter: ring[leftOuterIndex], rightOuter: ring[rightOuterIndex],
            fact: { kind: 'same', cells },
          });
        }
      }
    }
    return candidates;
  }

  function buildReadableBase(proof, before) {
    if (!isPlain(proof) || proof.wall !== true) return null;
    const N = proof.N;
    if (!Number.isInteger(N) || N < 1) return null;
    const n = N * N;
    const state = validStateArray(before, n);
    if (!state) return null;
    if (!Array.isArray(proof.clues) || !proof.clues.length) return null;
    const clues = [];
    const seen = new Set();
    for (const clue of proof.clues) {
      if (!isPlain(clue) || !Number.isInteger(clue.cell) ||
          !Number.isInteger(clue.value) || clue.cell < 0 || clue.cell >= n ||
          !E.WALL_VALUES.includes(clue.value) || seen.has(clue.cell)) return null;
      seen.add(clue.cell);
      clues.push({ cell: clue.cell, value: clue.value });
    }
    return {
      N, n,
      rows: Array.isArray(proof.rows) ? proof.rows.slice() : null,
      before: state, clues,
      clueMap: new Map(clues.map(clue => [clue.cell, clue])),
    };
  }

  function readableRelations(proof, before, clueCell, options = {}) {
    const base = buildReadableBase(proof, before);
    if (!base) return [];
    const clue = base.clueMap.get(clueCell);
    if (!clue) return [];
    const focusSet = options && Array.isArray(options.focus)
      ? new Set(options.focus) : null;
    return generateReadableCandidates(base, clue, focusSet).map(cleanRelation);
  }

  function cleanRelation(relation) {
    const out = {
      type: relation.type,
      clue: relation.clue,
      clueValue: relation.value,
      lengths: relation.lengths.slice(),
      fact: cloneFact(relation.fact),
      flag: relation.flag,
    };
    if (relation.flanks) out.flanks = relation.flanks.slice();
    if (relation.left !== undefined) out.left = relation.left;
    if (relation.right !== undefined) out.right = relation.right;
    if (relation.forced !== undefined) {
      out.forced = relation.forced;
      out.blockedOther = relation.blockedOther;
    }
    if (relation.side !== undefined) {
      out.side = relation.side;
      out.other = relation.other;
      out.outer = relation.outer;
      out.outerOffboard = relation.outerOffboard;
      out.targetLength = relation.targetLength;
    }
    if (relation.leftOuter !== undefined) {
      out.leftOuter = relation.leftOuter;
      out.rightOuter = relation.rightOuter;
    }
    return out;
  }

  function normalizeOptions(options) {
    if (options === undefined || options === null) return {};
    if (!isPlain(options)) return null;
    return options;
  }

  function budgetOf(options) {
    const maxFocus = options.maxFocus !== undefined ? options.maxFocus
      : options.maxFocusCells !== undefined ? options.maxFocusCells
        : DEFAULTS.maxFocus;
    const maxModels = options.maxModels !== undefined ? options.maxModels
      : options.maxInitialSchemes !== undefined ? options.maxInitialSchemes
        : options.maxCombinations !== undefined ? options.maxCombinations
          : DEFAULTS.maxModels;
    const maxFinalSchemes = options.maxFinalSchemes === undefined
      ? DEFAULTS.maxFinalSchemes : options.maxFinalSchemes;
    if (!Number.isInteger(maxFocus) || maxFocus < 1 ||
        !Number.isInteger(maxModels) || maxModels < 1 ||
        !Number.isInteger(maxFinalSchemes) || maxFinalSchemes < 1) return null;
    return { maxFocus, maxModels, maxFinalSchemes };
  }

  function fail(code, reason) {
    return { ok: false, code, reason };
  }

  function bindInput(proof, input) {
    if (!isPlain(input)) return fail('invalid-input', '原 input 格式无效');
    if (hasIllegalClaims(input))
      return fail('illegal-claims', '原 input 深层含非法 claims 字段');
    if (input.N !== proof.N || input.wall !== true)
      return fail('input-mismatch', '原 input 的盘面尺寸或 [W] 规则不符');
    if (!Array.isArray(input.rows) || input.rows.length !== proof.rows.length ||
        input.rows.some((row, index) => row !== proof.rows[index]))
      return fail('input-mismatch', '原 input 的盘面行不符');
    if (!isPlain(input.target) || input.target.cell !== proof.target.cell ||
        input.target.value !== proof.target.value)
      return fail('input-mismatch', '原 input 的目标不符');
    if (!Array.isArray(input.evidence))
      return fail('input-mismatch', '原 input 缺少证据表');
    const clueEvidence = [];
    for (const item of input.evidence) {
      if (!isPlain(item) || typeof item.kind !== 'string')
        return fail('input-mismatch', '原 input 证据项无效');
      if (item.kind === 'clue') {
        if (!Number.isInteger(item.cell) || !Number.isInteger(item.value))
          return fail('input-mismatch', '原 input 线索证据无效');
        clueEvidence.push({ cell: item.cell, value: item.value });
      } else if (item.kind === 'total' || item.kind === 'wall') {
        // Do not read or use total/rule metadata here.
        continue;
      } else {
        return fail('input-mismatch', '原 input 含本视图不支持使用的证据类型');
      }
    }
    if (clueEvidence.length !== proof.clues.length)
      return fail('input-mismatch', '原 input 线索数量与证明不符');
    for (let i = 0; i < clueEvidence.length; i++) {
      const supplied = clueEvidence[i], proofClue = proof.clues[i];
      if (!proofClue || supplied.cell !== proofClue.cell ||
          supplied.value !== proofClue.value)
        return fail('input-mismatch', '原 input 线索与证明不一致');
    }
    return null;
  }

  function validateFreshTrace(proof, rootStep, trace) {
    const N = proof.N, n = N * N;
    const initial = Array.from(Core.parseRows(N, proof.rows, true));
    if (!isPlain(trace))
      return fail('invalid-trace', '公共 trace 不是完整对象');
    const required = [
      'scope', 'version', 'before', 'imports', 'assumptions', 'assumed',
      'steps', 'finish', 'status', 'target', 'after',
    ];
    const allowed = new Set([...required, 'children']);
    if (hasSymbolKeys(trace))
      return fail('invalid-trace', 'trace 含非法符号键');
    const keys = ownStringKeys(trace);
    if (!required.every(key => Object.prototype.hasOwnProperty.call(trace, key)))
      return fail('invalid-trace', 'trace 缺少必需字段');
    if (keys.some(key => !allowed.has(key)))
      return fail('invalid-trace', 'trace 含未知字段');
    if (trace.children !== undefined &&
        (!Array.isArray(trace.children) || trace.children.length))
      return fail('invalid-trace', 'trace 含未覆盖分支');
    if (trace.scope !== 'root' || trace.version !== 1 ||
        trace.status !== 'proved')
      return fail('invalid-trace', 'trace 不是 root v1 proved');
    if (!Array.isArray(trace.imports) || trace.imports.length ||
        !Array.isArray(trace.assumptions) || trace.assumptions.length)
      return fail('invalid-trace', 'trace 含导入或假设');
    if (!exactKeys(trace.finish, ['type']) || trace.finish.type !== 'goal')
      return fail('invalid-trace', 'trace 终点不是 goal');
    if (!isPlain(trace.target) ||
        trace.target.cell !== proof.target.cell ||
        trace.target.value !== proof.target.value)
      return fail('invalid-trace', 'trace 目标与证明不一致');
    const before = validStateArray(trace.before, n);
    const assumed = validStateArray(trace.assumed, n);
    const after = validStateArray(trace.after, n);
    if (!before || !assumed || !after)
      return fail('invalid-trace', 'trace 状态向量无效');
    if (!stateEquals(before, initial) || !stateEquals(assumed, initial))
      return fail('invalid-trace', 'trace 起始状态与盘面不符');
    const expectedAfter = initial.slice();
    expectedAfter[proof.target.cell] = proof.target.value;
    if (!stateEquals(after, expectedAfter))
      return fail('invalid-trace', 'trace 终态与结论不符');
    if (!Array.isArray(trace.steps) || trace.steps.length !== 1)
      return fail('invalid-trace', 'trace 必须恰好覆盖一条根步骤');
    const entry = trace.steps[0];
    if (!isPlain(entry) || hasSymbolKeys(entry))
      return fail('invalid-trace', 'trace 步骤格式无效');
    const entryRequired = [
      'index', 'step', 'scope', 'version', 'before', 'after',
      'premises', 'reads', 'refs', 'facts', 'provider', 'variant',
      'trust', 'children',
    ];
    const entryKeys = ownStringKeys(entry);
    if (!entryRequired.every(key =>
      Object.prototype.hasOwnProperty.call(entry, key)) ||
        entryKeys.some(key => !entryRequired.includes(key)))
      return fail('invalid-trace', 'trace 步骤字段不完整或含额外字段');
    if (entry.index !== 0 || entry.scope !== 'root' || entry.version !== 1)
      return fail('invalid-trace', 'trace 步骤索引/作用域/版本不符');
    if (!sameValue(entry.step, rootStep))
      return fail('invalid-trace', 'trace 步骤未覆盖原证书步骤');
    const entryBefore = validStateArray(entry.before, n);
    const entryAfter = validStateArray(entry.after, n);
    if (!entryBefore || !stateEquals(entryBefore, initial))
      return fail('invalid-trace', 'trace 步骤前状态不符');
    if (!entryAfter || !stateEquals(entryAfter, expectedAfter))
      return fail('invalid-trace', 'trace 步骤后状态不符');
    if (!Array.isArray(entry.premises) || entry.premises.length)
      return fail('invalid-trace', 'trace 步骤 premises 非空');
    if (!Array.isArray(entry.refs) || entry.refs.length)
      return fail('invalid-trace', 'trace 步骤 refs 非空');
    if (!Array.isArray(entry.facts) || entry.facts.length)
      return fail('invalid-trace', 'trace 步骤 facts 非空');
    if (!Array.isArray(entry.children) || entry.children.length)
      return fail('invalid-trace', 'trace 步骤含分支');
    if (entry.provider !== 'legacy-rules' ||
        entry.variant !== 'wall-chain' || entry.trust !== 'legacy')
      return fail('invalid-trace', 'trace 步骤 provider/variant/trust 不符');
    if (!Array.isArray(entry.reads) || entry.reads.length !== n)
      return fail('invalid-trace', 'trace 步骤 reads 未完整覆盖盘面');
    for (let cell = 0; cell < n; cell++) {
      const read = entry.reads[cell];
      if (!exactKeys(read, ['cell', 'val']) ||
          read.cell !== cell || read.val !== initial[cell])
        return fail('invalid-trace', 'trace 步骤 reads 与盘面不一致');
    }
    return null;
  }

  function validateProof(proof, before, step, options) {
    if (!isPlain(proof))
      return fail('invalid-proof', '证明格式无效');
    try {
      const guard = getChainView();
      if (!guard || typeof guard.validateClaimsContainers !== 'function')
        return fail('invalid-proof', '公共 claims 检查接口不可用');
      guard.validateClaimsContainers(proof, { directChain: true });
    } catch (error) {
      return fail('illegal-claims', error.message || '原始证明数据无效');
    }
    if (hasIllegalClaims(proof))
      return fail('illegal-claims', '证明深层含非法 claims 字段');
    if (hasIllegalClaims(step))
      return fail('illegal-claims', '步骤含非法 claims 字段');
    if (proof.wall !== true)
      return fail('unsupported-rule', '只支持 [W] 数墙证书');
    for (const flag of NON_WALL_FLAGS)
      if (proof[flag])
        return fail('unsupported-rule', '只支持纯 [W] 数墙证书，不支持同时启用其他规则');
    if (proof.version !== 1)
      return fail('unsupported-version', '只支持 v1 直接 wall-chain 证书');
    if (proof.mode !== 'direct')
      return fail('unsupported-mode', '只支持直接证明');
    const N = proof.N;
    if (!Number.isInteger(N) || N < 1)
      return fail('invalid-board', '盘面尺寸无效');
    if (!Core.validRows(N, proof.rows, true))
      return fail('invalid-board', '盘面行格式无效');
    const n = N * N;
    const initial = Array.from(Core.parseRows(N, proof.rows, true));
    const state = validStateArray(before, n);
    if (!state)
      return fail('invalid-before', '传入的盘面前状态无效');
    if (!stateEquals(state, initial))
      return fail('before-mismatch', '传入的盘面前状态与证明初始盘面不一致');
    if (!proof.facts || !stateEquals(Array.from(proof.facts), initial))
      return fail('facts-mismatch', '证明事实与盘面不一致');
    if (!exactKeys(proof.target, ['cell', 'value']) ||
        !Core.validTarget(proof.target, n) ||
        initial[proof.target.cell] !== UNK)
      return fail('invalid-target', '目标格无效');
    if (!Array.isArray(proof.clues) || !proof.clues.length)
      return fail('invalid-clues', '缺少授权线索');
    const clues = [];
    const clueSeen = new Set();
    for (const clue of proof.clues) {
      if (!exactKeys(clue, ['cell', 'value']) ||
          !Number.isInteger(clue.cell) || clue.cell < 0 || clue.cell >= n ||
          !Number.isInteger(clue.value) || !E.WALL_VALUES.includes(clue.value) ||
          clueSeen.has(clue.cell))
        return fail('invalid-clues', '授权线索格式无效');
      clueSeen.add(clue.cell);
      clues.push({ cell: clue.cell, value: clue.value });
    }
    const clueError = Core.clueEvidenceError(
      N, proof.rows, initial, clues, false, false, true);
    if (clueError)
      return fail('invalid-clues', '授权线索与盘面不符：' + clueError);
    if (!isPlain(proof.root) ||
        !exactKeys(proof.root, ['assume', 'direct', 'steps']) ||
        proof.root.assume !== null || proof.root.direct !== true ||
        !Array.isArray(proof.root.steps) || proof.root.steps.length !== 1)
      return fail('unsupported-shape', '只支持单步根直接 wall-chain 证书');
    const rootStep = proof.root.steps[0];
    if (!exactKeys(rootStep, ['kind', 'rule', 'conclusions']) ||
        rootStep.kind !== 'derive')
      return fail('unsupported-shape', '根步骤格式无效');
    if (!isPlain(rootStep.rule) ||
        !exactKeys(rootStep.rule, ['type', 'ops']) ||
        rootStep.rule.type !== 'wall-chain')
      return fail('unsupported-shape', '根步骤不是 wall-chain');
    const ops = rootStep.rule.ops;
    if (!Array.isArray(ops) || !ops.length || ops.length > MAX_OPS)
      return fail('unsupported-shape', 'wall-chain 子步骤数量超出范围');
    for (let index = 0; index < ops.length; index++) {
      const op = ops[index];
      if (!exactKeys(op, ['clues', 'from', 'fact']))
        return fail('unsupported-shape', 'wall-chain 子步骤格式无效');
      if (!Array.isArray(op.clues) || !op.clues.length || op.clues.length > 2)
        return fail('unsupported-relation', '只支持每条子步骤引用一到两条线索');
      if (new Set(op.clues).size !== op.clues.length ||
          op.clues.some(cell => !Number.isInteger(cell) || !clueSeen.has(cell)))
        return fail('invalid-clues', '子步骤引用了未授权线索');
      if (!Array.isArray(op.from) || new Set(op.from).size !== op.from.length ||
          op.from.some(j => !Number.isInteger(j) || j < 0 || j >= index))
        return fail('unsupported-shape', '子步骤前提引用无效');
      if (!validFactShape(op.fact, n))
        return fail('unsupported-shape', '子步骤事实格式无效');
    }
    if (!Array.isArray(rootStep.conclusions) || rootStep.conclusions.length !== 1)
      return fail('unsupported-shape', '根步骤必须恰好给出一个目标结论');
    const conclusion = rootStep.conclusions[0];
    if (!exactKeys(conclusion, ['cell', 'val']) ||
        conclusion.cell !== proof.target.cell ||
        conclusion.val !== proof.target.value)
      return fail('unsupported-shape', '根步骤结论与目标不一致');
    if (!step || !sameValue(step, rootStep))
      return fail('step-mismatch', '传入步骤与证明根步骤不一致');
    if (options.input !== undefined) {
      const inputError = bindInput(proof, options.input);
      if (inputError) return inputError;
    }
    return {
      ok: true,
      base: {
        N, n, rows: proof.rows.slice(), before: state, initial,
        clues,
        clueMap: new Map(clues.map(clue => [clue.cell, clue])),
        clueCells: new Set(clues.map(clue => clue.cell)),
        target: { cell: proof.target.cell, value: proof.target.value },
        proof,
      },
      rootStep,
      ops,
    };
  }

  function freshPublicReplay(proof, rootStep, options) {
    const Certificate = publicCertificate();
    if (!Certificate)
      return fail('public-certificate-unavailable', '公共 Certificate.verifyProof 不可用');
    let clone;
    try { clone = cloneData(proof); }
    catch (_) { return fail('invalid-proof', '证明含不可克隆字段'); }
    let checked;
    try { checked = Certificate.verifyProof(clone); }
    catch (error) {
      return fail('public-verify-failed',
        '公共 Certificate.verifyProof 异常：' + (error && error.message || error));
    }
    if (!checked || !checked.ok)
      return fail('public-verify-failed',
        '公共 Certificate.verifyProof 失败：' +
        ((checked && checked.errors) || []).join('；'));
    const trace = checked.trace;
    const traceError = validateFreshTrace(proof, rootStep, trace);
    if (traceError) return traceError;
    if (hasIllegalClaims(trace))
      return fail('illegal-claims', '公共 trace 深层含非法 claims 字段');
    const supplied = options.trace;
    if (supplied !== undefined && supplied !== null) {
      if (!isPlain(supplied))
        return fail('invalid-trace', '传入 trace 必须是完整对象');
      if (hasIllegalClaims(supplied))
        return fail('illegal-claims', '传入 trace 深层含非法 claims 字段');
      if (!sameValue(supplied, trace))
        return fail('trace-mismatch',
          '传入 trace 与新鲜公共 Certificate.verifyProof 的完整字段不一致');
    }
    return { ok: true, trace, suppliedTrace: supplied != null };
  }

  function validateReading(base, rootStep) {
    const ctx = {
      N: base.N, wall: true, clues: base.clues,
      target: base.target, total: null, // total is deliberately not read/used
    };
    const reading = Core.inspectWallChainReading(ctx, base.before, rootStep.rule);
    if (!reading)
      return fail('invalid-reading', 'Core.inspectWallChainReading 未通过');
    const log = reading.checked && reading.checked.log;
    if (!Array.isArray(log) || log.length !== rootStep.rule.ops.length)
      return fail('invalid-reading', 'Core 读取的步骤数与证书不符');
    if (!Array.isArray(reading.reasons) || reading.reasons.length !== log.length)
      return fail('unsupported-reading', 'Core 未给出逐线索可读前提');
    if (reading.runQuota)
      return fail('unsupported-reading', '本视图不支持 run-quota 子步骤');
    for (let index = 0; index < log.length; index++) {
      const entry = log[index], op = rootStep.rule.ops[index];
      if (!sameValue(entry.fact, op.fact) ||
          !sameValue(entry.clues, op.clues) ||
          !sameValue(entry.from, op.from))
        return fail('invalid-reading', 'Core 读取与证书子步骤不一致');
      if (entry.structure || entry.window || entry.contact || entry.run)
        return fail('unsupported-reading',
          '本视图只解释普通 ring/flag-block 关系，不支持特殊 wall-chain 子结构');
      if (!Array.isArray(reading.reasons[index]))
        return fail('unsupported-reading', 'Core 未给出该步可读理由');
    }
    if (!sameValue(reading.checked.conclusions, rootStep.conclusions))
      return fail('invalid-reading', 'Core 读取结论与证书不一致');
    return { ok: true, reading };
  }

  function analyzeFocus(base, budget) {
    const { N, n, before, clues, target } = base;
    const rings = new Map(clues.map(clue =>
      [clue.cell, E.wallRing(N, N, clue.cell)]));
    const flags = [];
    for (let cell = 0; cell < n; cell++)
      if (before[cell] === MINE) flags.push(cell);
    const scores = [];
    for (let cell = 0; cell < n; cell++) {
      if (before[cell] !== UNK) continue;
      const sharedClues = clues
        .filter(clue => rings.get(clue.cell).includes(cell))
        .map(clue => clue.cell)
        .sort((a, b) => a - b);
      const flagNeighbors = flags.filter(flag =>
        Math.abs(Math.floor(flag / N) - Math.floor(cell / N)) +
        Math.abs(flag % N - cell % N) === 1)
        .sort((a, b) => a - b);
      const isTarget = cell === target.cell;
      const qualifies = isTarget ||
        (sharedClues.length >= 2 && flagNeighbors.length >= 1);
      scores.push({
        cell, sharedClues, flagNeighbors, isTarget, qualifies,
        score: {
          sharedClueCount: sharedClues.length,
          flagNeighborCount: flagNeighbors.length,
          isTarget,
        },
      });
    }
    const qualifying = scores.filter(entry => entry.qualifies)
      .map(entry => entry.cell);
    const focus = [
      target.cell,
      ...qualifying.filter(cell => cell !== target.cell)
        .sort((a, b) => a - b),
    ];
    const selectedSet = new Set(focus);
    const selected = scores.filter(entry => selectedSet.has(entry.cell));
    const others = scores.filter(entry => !selectedSet.has(entry.cell));
    const sameSharedNotSelected = others
      .filter(entry => entry.sharedClues.length >= 2);
    const flagAdjacentNotSelected = others
      .filter(entry => entry.flagNeighbors.length > 0 &&
        entry.sharedClues.length < 2);
    const restNotSelected = others
      .filter(entry => entry.sharedClues.length < 2 &&
        entry.flagNeighbors.length === 0);
    if (focus.length > budget.maxFocus)
      return fail('focus-budget-exceeded',
        `焦点格数 ${focus.length} 超出预算 ${budget.maxFocus}`);
    if (focus.length > 30 || 2 ** focus.length > budget.maxModels)
      return fail('model-budget-exceeded',
        `初始雷空组合数超出预算 ${budget.maxModels}`);
    return {
      ok: true,
      focus,
      focusIndex: new Map(focus.map((cell, index) => [cell, index])),
      scores,
      selected,
      others,
      sameSharedNotSelected,
      flagAdjacentNotSelected,
      restNotSelected,
      initialCount: 2 ** focus.length,
    };
  }

  function resolveOpRelations(base, reading, op, opIndex, focusSet) {
    const reasonLists = reading.reasons[opIndex];
    if (!Array.isArray(reasonLists) || reasonLists.length !== op.clues.length)
      return fail('unsupported-reading', '该步线索理由数量与线索不符');
    const relations = [];
    for (let clueIndex = 0; clueIndex < op.clues.length; clueIndex++) {
      const clueCell = op.clues[clueIndex];
      const clue = base.clueMap.get(clueCell);
      const reasonFacts = reasonLists[clueIndex];
      if (!Array.isArray(reasonFacts))
        return fail('unsupported-reading', '该步缺少逐线索可读理由');
      if (!reasonFacts.length) continue;
      const candidates = generateReadableCandidates(base, clue, focusSet);
      for (const fact of reasonFacts) {
        if (!validFactShape(fact, base.n))
          return fail('unsupported-reading', 'Core 理由事实格式无效');
        if (!fact.cells.every(cell => focusSet.has(cell)))
          return fail('fact-outside-focus',
            '可读关系涉及焦点外的未知格，不能只在焦点表上核对');
        const match = candidates.find(candidate =>
          sameValue(candidate.fact, fact));
        if (!match)
          return fail('no-readable-relation',
            `找不到线索 ${clueCell} 的旗/阻断端可读关系：` +
            JSON.stringify(fact));
        if (!relations.some(relation =>
          relation.clue === clueCell && sameValue(relation.fact, fact)))
          relations.push(match);
      }
    }
    return { ok: true, relations };
  }

  function factHoldsOnScheme(fact, mask, focusIndex) {
    let projected = 0, count = 0;
    for (let i = 0; i < fact.cells.length; i++) {
      const index = focusIndex.get(fact.cells[i]);
      if (index === undefined) return null;
      if ((mask >> index) & 1) {
        projected |= 1 << i;
        count++;
      }
    }
    if (fact.kind === 'count')
      return count >= fact.lo && count <= fact.hi;
    if (fact.kind === 'same')
      return projected === 0 || projected === 3;
    if (fact.kind === 'exclude')
      return projected !== fact.mask;
    return false;
  }

  function factProjectionMask(fact, mask, focusIndex) {
    let projected = 0;
    for (let i = 0; i < fact.cells.length; i++) {
      const index = focusIndex.get(fact.cells[i]);
      if (index === undefined) return null;
      if ((mask >> index) & 1) projected |= 1 << i;
    }
    return projected;
  }

  function enumerateAndFilter(base, reading, focusInfo, rootStep, budget) {
    const { focus, focusIndex } = focusInfo;
    const focusSet = new Set(focus);
    const k = focus.length;
    const allSchemes = [];
    for (let mask = 0; mask < (1 << k); mask++)
      allSchemes.push({ mask, number: mask + 1 });
    let survivors = allSchemes.slice();
    const opRecords = [];
    for (let opIndex = 0; opIndex < rootStep.rule.ops.length; opIndex++) {
      const op = rootStep.rule.ops[opIndex];
      if (!op.fact.cells.every(cell => focusIndex.has(cell)))
        return fail('fact-outside-focus', '子步骤事实涉及焦点外未知格');
      for (const prior of op.from) {
        const fact = rootStep.rule.ops[prior].fact;
        if (!fact.cells.every(cell => focusIndex.has(cell)))
          return fail('premise-outside-focus', '子步骤前提涉及焦点外未知格');
      }
      const resolved = resolveOpRelations(
        base, reading, op, opIndex, focusSet);
      if (!resolved.ok) return resolved;
      const conditions = [];
      for (const prior of op.from)
        conditions.push({
          kind: 'premise', from: prior,
          fact: cloneFact(rootStep.rule.ops[prior].fact),
        });
      for (const relation of resolved.relations)
        conditions.push({
          kind: 'relation', clue: relation.clue,
          relation, fact: cloneFact(relation.fact),
        });
      const before = survivors.slice();
      let current = before;
      const eliminations = [];
      for (let conditionIndex = 0;
        conditionIndex < conditions.length; conditionIndex++) {
        const condition = conditions[conditionIndex];
        const next = [];
        for (const scheme of current) {
          const holds = factHoldsOnScheme(
            condition.fact, scheme.mask, focusIndex);
          if (holds === true) next.push(scheme);
          else if (holds === false) {
            eliminations.push({
              mask: scheme.mask,
              initialNumber: scheme.number,
              conditionIndex,
              conditionKind: condition.kind,
              clue: condition.kind === 'relation' ? condition.clue : null,
              from: condition.kind === 'premise' ? condition.from : null,
            });
          } else {
            return fail('fact-outside-focus', '筛选条件涉及焦点外未知格');
          }
        }
        current = next;
      }
      if (!current.length)
        return fail('empty-enumeration', '可读条件排除了全部焦点方案');
      for (const scheme of current) {
        if (factHoldsOnScheme(op.fact, scheme.mask, focusIndex) !== true)
          return fail('op-fact-unverified',
            '可读关系留下的方案不足以验证该步事实');
      }
      // Auxiliary validation only: the readable filtering must agree with the
      // projection recorded by Core reading; this projection is never quoted
      // as a machine-enumeration reason in the card text.
      const actualAfter = new Set(reading.checked.log[opIndex].after || []);
      const ours = new Set(current.map(scheme =>
        factProjectionMask(op.fact, scheme.mask, focusIndex)));
      if (ours.size !== actualAfter.size ||
          [...ours].some(mask => !actualAfter.has(mask)))
        return fail('projection-mismatch',
          '可读关系筛选与 Core 实际投影不一致');
      const cleanRelations = resolved.relations.map(cleanRelation);
      opRecords.push({
        index: opIndex,
        clues: op.clues.slice(),
        from: op.from.slice(),
        fact: cloneFact(op.fact),
        relations: cleanRelations,
        premises: op.from.map(prior => ({
          op: prior,
          fact: cloneFact(rootStep.rule.ops[prior].fact),
        })),
        conditions: conditions.map(condition => ({
          kind: condition.kind,
          fact: cloneFact(condition.fact),
          ...(condition.kind === 'relation'
            ? { clue: condition.clue, relation: cleanRelation(condition.relation) }
            : { from: condition.from }),
        })),
        beforeMasks: before.map(scheme => scheme.mask),
        afterMasks: current.map(scheme => scheme.mask),
        eliminations,
        factHolds: true,
        factChecks: current.map(scheme => ({
          mask: scheme.mask, initialNumber: scheme.number, holds: true,
        })),
        projectionVerified: true,
      });
      survivors = current;
    }
    for (const scheme of survivors) {
      for (const conclusion of rootStep.conclusions) {
        const index = focusIndex.get(conclusion.cell);
        if (index === undefined)
          return fail('conclusion-outside-focus', '结论格不在枚举焦点内');
        if (((scheme.mask >> index) & 1) !== conclusion.val)
          return fail('conclusion-unverified', '留下的方案未推出目标结论');
      }
    }
    if (survivors.length > budget.maxFinalSchemes)
      return fail('final-budget-exceeded',
        `留下的方案数 ${survivors.length} 超出显示预算 ${budget.maxFinalSchemes}`);
    return { ok: true, allSchemes, survivors, opRecords };
  }

  function cleanFocusEntry(entry) {
    return {
      cell: entry.cell,
      sharedClues: entry.sharedClues.slice(),
      flagNeighbors: entry.flagNeighbors.slice(),
      isTarget: entry.isTarget,
      qualifies: entry.qualifies,
      score: { ...entry.score },
    };
  }

  function analyzeDetailed(proof, before, step, options) {
    const opts = normalizeOptions(options);
    if (!opts) return fail('invalid-options', '选项格式无效');
    const budget = budgetOf(opts);
    if (!budget) return fail('invalid-budget', '预算必须为正整数');
    const validated = validateProof(proof, before, step, opts);
    if (!validated.ok) return validated;
    const replayed = freshPublicReplay(proof, validated.rootStep, opts);
    if (!replayed.ok) return replayed;
    const readingResult = validateReading(validated.base, validated.rootStep);
    if (!readingResult.ok) return readingResult;
    const focusInfo = analyzeFocus(validated.base, budget);
    if (!focusInfo.ok) return focusInfo;
    const filtered = enumerateAndFilter(
      validated.base, readingResult.reading, focusInfo,
      validated.rootStep, budget);
    if (!filtered.ok) return filtered;

    const { base, rootStep } = validated;
    const { focus, focusIndex } = focusInfo;
    const focusSet = new Set(focus);
    const outsideFocusUnknown = [];
    for (let cell = 0; cell < base.n; cell++)
      if (base.before[cell] === UNK && !focusSet.has(cell))
        outsideFocusUnknown.push(cell);
    const initialSchemes = filtered.allSchemes.map(scheme => ({
      number: scheme.number,
      mask: scheme.mask,
      values: focus.map((cell, index) => ({
        cell, mine: (scheme.mask >> index) & 1,
      })),
    }));
    const finalSchemes = filtered.survivors.map((scheme, index) => {
      const values = focus.map((cell, bit) => ({
        cell, mine: (scheme.mask >> bit) & 1,
      }));
      return {
        number: index + 1,
        initialNumber: scheme.number,
        mask: scheme.mask,
        values,
        mines: values.filter(item => item.mine).map(item => item.cell),
      };
    });
    const analysis = {
      production: true,
      mode: 'projected-enumeration',
      classification: 'small-enumeration-candidate',
      flags: ['explicit-small-enumeration', 'projected-wall-enumeration'],
      uses: ['wall-chain'],
      hasImplications: readingResult.reading.hasImplications === true,
      implications: cloneData(readingResult.reading.implications || []),
      target: { ...base.target },
      conclusions: rootStep.conclusions.map(item =>
        ({ cell: item.cell, val: item.val })),
      evidence: base.clues.map(clue => ({ kind: 'clue', ...clue })),
      focus: focus.slice(),
      focusScores: focusInfo.scores.map(cleanFocusEntry),
      focusSelection: {
        rule: '目标格，加上同时被至少两条授权线索看到且与已知旗正交相邻的未知格',
        selected: focusInfo.selected.map(cleanFocusEntry),
        sameSharedNotSelected: focusInfo.sameSharedNotSelected.map(cleanFocusEntry),
        flagAdjacentNotSelected: focusInfo.flagAdjacentNotSelected.map(cleanFocusEntry),
        restNotSelectedCount: focusInfo.restNotSelected.length,
        budget: {
          maxFocus: budget.maxFocus,
          maxModels: budget.maxModels,
          maxFinalSchemes: budget.maxFinalSchemes,
          focusCount: focus.length,
          initialCount: filtered.allSchemes.length,
          configurable: true,
          mathematicalUpperBound: false,
        },
      },
      outsideFocusUnknown,
      outsideFocusAssumedSafe: false,
      initialCount: filtered.allSchemes.length,
      initialSchemes,
      ops: filtered.opRecords,
      finalCount: finalSchemes.length,
      finalSchemes,
      cardCount: 1 + filtered.opRecords.length,
      traceCoverage: {
        freshPublicReplay: true,
        suppliedTraceMatched: replayed.suppliedTrace,
        rootSteps: 1,
        traceSteps: 1,
        opsCovered: filtered.opRecords.length,
        opFactsCovered: filtered.opRecords.every(record =>
          record.factHolds === true),
        conclusionsCovered: true,
        goalCovered: true,
        claimsFound: 0,
        inputBound: opts.input !== undefined,
      },
      inputBinding: opts.input === undefined
        ? { bound: false }
        : {
          bound: true,
          N: opts.input.N,
          rows: opts.input.rows.slice(),
          target: { ...opts.input.target },
          clues: base.clues.map(clue => ({ ...clue })),
        },
    };
    return { ok: true, analysis };
  }

  function analyze(proof, before, step, options) {
    try { return analyzeDetailed(proof, before, step, options); }
    catch (error) {
      return fail('analysis-error',
        '分析异常：' + (error && error.message || error));
    }
  }

  function traceLike(value) {
    return Boolean(value) && isPlain(value) && Array.isArray(value.steps) &&
      (Object.prototype.hasOwnProperty.call(value, 'scope') ||
        Object.prototype.hasOwnProperty.call(value, 'status') ||
        Object.prototype.hasOwnProperty.call(value, 'finish'));
  }

  function inspect(proof, before, step, arg4, arg5) {
    let options = arg4;
    if (arguments.length === 2 && traceLike(before)) {
      const supplied = before;
      before = proof && proof.facts ? Array.from(proof.facts) : undefined;
      step = proof && proof.root && Array.isArray(proof.root.steps)
        ? proof.root.steps[0] : undefined;
      options = { trace: supplied };
    } else if (traceLike(arg4) && arg5 === undefined) {
      options = { trace: arg4 };
    }
    const result = analyze(proof, before, step, options);
    return result.ok ? result.analysis : null;
  }

  function explain(proof, before, step, arg4, arg5) {
    let options = arg4;
    if (arguments.length === 2 && traceLike(before)) {
      const supplied = before;
      before = proof && proof.facts ? Array.from(proof.facts) : undefined;
      step = proof && proof.root && Array.isArray(proof.root.steps)
        ? proof.root.steps[0] : undefined;
      options = { trace: supplied };
    } else if (traceLike(arg4) && arg5 === undefined) {
      options = { trace: arg4 };
    }
    return analyze(proof, before, step, options);
  }

  function factText(fact, api) {
    const names = cells => cells.map(cell => api.letter(cell)).join('、');
    if (fact.kind === 'same') {
      return `${api.letter(fact.cells[0])}与${api.letter(fact.cells[1])}同雷同空`;
    }
    if (fact.kind === 'count') {
      if (fact.cells.length === 1) {
        if (fact.lo === fact.hi)
          return `${names(fact.cells)}是${fact.lo ? '雷' : '空'}`;
        return `${names(fact.cells)}${fact.lo > 0 ? '是雷' : '是空'}`;
      }
      if (fact.lo === 1 && fact.hi === fact.cells.length)
        return `${names(fact.cells)}至少一格是雷`;
      if (fact.lo === 0 && fact.hi === fact.cells.length - 1)
        return `${names(fact.cells)}至少一格是空`;
      if (fact.lo === fact.hi)
        return `${names(fact.cells)}恰有 ${fact.lo} 颗雷`;
      if (fact.lo > 0 && fact.hi === fact.cells.length)
        return `${names(fact.cells)}至少 ${fact.lo} 颗雷`;
      if (fact.lo === 0)
        return `${names(fact.cells)}至多 ${fact.hi} 颗雷`;
      return `${names(fact.cells)}有 ${fact.lo} 至 ${fact.hi} 颗雷`;
    }
    if (fact.kind === 'exclude') {
      const pattern = fact.cells.map((cell, index) =>
        `${api.letter(cell)}${(fact.mask >> index) & 1 ? '雷' : '空'}`)
        .join('、');
      return `${pattern} 不可能`;
    }
    return '关系成立';
  }

  function relationLabel(relation, api) {
    if (relation.type === 'flag-no-single') {
      if (relation.fact.cells.length === 1)
        return `${api.letter(relation.fact.cells[0])}是雷`;
      const cells = relation.fact.cells;
      return `${api.letter(cells[0])}、${api.letter(cells[1])}至少一格是雷`;
    }
    if (relation.type === 'flag-blocked-extension')
      return `${api.letter(relation.side)}有雷时${api.letter(relation.other)}也有雷`;
    if (relation.type === 'flag-flanks-same')
      return `${api.letter(relation.left)}与${api.letter(relation.right)}同雷同空`;
    return factText(relation.fact, api);
  }

  function safeCellPhrase(cell, api) {
    return cell < 0
      ? '棋盘外（算空）'
      : `${api.letter(cell)} 已翻开、不能放雷`;
  }

  function relationText(relation, api) {
    const lengths = relation.lengths.join('、');
    const clue = api.clue(relation.clue);
    const flag = api.letter(relation.flag);
    if (relation.type === 'flag-no-single') {
      if (relation.fact.cells.length === 2) {
        const left = api.letter(relation.left);
        const right = api.letter(relation.right);
        return `${clue}的读数是 ${lengths}，没有长 1 的雷段。旗 ${flag} 的环上两侧是 ` +
          `${left}、${right}；如果两侧都空，旗 ${flag} 就独自成为 1 格雷段，` +
          `不符合读数，所以 ${left}、${right} 至少一格是雷。`;
      }
      const forced = api.letter(relation.forced);
      return `${clue}的读数是 ${lengths}，没有长 1 的雷段。旗 ${flag} 的一侧是 ` +
        `${forced}，另一侧是 ${safeCellPhrase(relation.blockedOther, api)}；` +
        `如果 ${forced} 也空，旗 ${flag} 就独自成为 1 格雷段，不符合读数，` +
        `所以 ${forced} 必为雷。`;
    }
    if (relation.type === 'flag-blocked-extension') {
      const side = api.letter(relation.side);
      const other = api.letter(relation.other);
      const outer = relation.outer < 0
        ? `${side} 外侧是棋盘外（算空）`
        : `${side} 外侧的 ${safeCellPhrase(relation.outer, api)}`;
      return `${clue}的读数是 ${lengths}，没有长 2 的雷段。旗 ${flag} 的一侧是 ` +
        `${side}，${outer}；如果 ${side} 是雷，旗 ${flag} 与 ${side} 就连成 ` +
        `2 格雷段，不能在外侧停住，只能通过旗另一侧的 ${other} 延长到长 ` +
        `${relation.targetLength} 的雷段，所以 ${other} 也必须是雷：` +
        `不允许 ${side} 有雷而 ${other} 为空。`;
    }
    if (relation.type === 'flag-flanks-same') {
      const left = api.letter(relation.left);
      const right = api.letter(relation.right);
      const leftOuter = relation.leftOuter < 0
        ? `${left} 外侧是棋盘外（算空）`
        : `${left} 外侧的 ${safeCellPhrase(relation.leftOuter, api)}`;
      const rightOuter = relation.rightOuter < 0
        ? `${right} 外侧是棋盘外（算空）`
        : `${right} 外侧的 ${safeCellPhrase(relation.rightOuter, api)}`;
      return `${clue}的读数是 ${lengths}。旗 ${flag} 两侧是 ${left}、${right}，` +
        `而 ${leftOuter}，${rightOuter}。如果 ${left}、${right} 都空，旗 ${flag} ` +
        `独自成为 1 格雷段；如果都雷，${left}–${flag}–${right} 连成 3 格雷段；` +
        `如果一雷一空，就会形成 2 格雷段，而读数里没有 2。因此 ${left}、${right} ` +
        `只能同雷同空。`;
    }
    return relationLabel(relation, api);
  }

  function schemeTable(schemes, focus, api, labelOf = scheme => scheme.number) {
    const baseCell = 'padding:2px 9px;text-align:center;';
    const cellStyle = baseCell +
      'border-bottom:1px solid rgba(255,255,255,.12)';
    const headStyle = baseCell +
      'border-bottom:1px solid rgba(255,255,255,.32);font-weight:700';
    const header = [
      `<th style="${headStyle}">方案</th>`,
      ...focus.map(cell => `<th style="${headStyle}">${api.letter(cell)}</th>`),
    ].join('  ');
    const rows = [`<tr>${header}</tr>`];
    for (const scheme of schemes) {
      const cells = [
        `<td style="${cellStyle}">${labelOf(scheme)}</td>`,
        ...focus.map((cell, index) =>
          `<td style="${cellStyle}">${((scheme.mask >> index) & 1) ? '雷' : '空'}</td>`),
      ].join('  ');
      rows.push(`<tr>${cells}</tr>`);
    }
    return '<table class="pwall-proj-table" style="border-collapse:collapse;' +
      'font:600 14px/1.5 ui-monospace,SFMono-Regular,Menlo,monospace;' +
      `margin:2px 0 4px">\n${rows.join('\n')}\n</table>`;
  }

  function eliminationSummary(condition, api) {
    if (condition.kind === 'premise')
      return '与前面的事实不符';
    const relation = condition.relation;
    if (relation.type === 'flag-no-single') {
      if (relation.fact.cells.length === 1)
        return `${api.letter(relation.fact.cells[0])}为空`;
      return `${api.letter(relation.fact.cells[0])}、` +
        `${api.letter(relation.fact.cells[1])}都空`;
    }
    if (relation.type === 'flag-blocked-extension')
      return `${api.letter(relation.side)}有雷而${api.letter(relation.other)}为空`;
    if (relation.type === 'flag-flanks-same')
      return `${api.letter(relation.left)}、${api.letter(relation.right)}一雷一空`;
    return '不满足该条件';
  }

  function numberList(numbers) {
    return numbers.join('、');
  }

  function writerContext(base, analysis) {
    return {
      N: base.N,
      clues: base.clues.map(clue => ({ cell: clue.cell })),
      target: { cell: analysis.target.cell, value: analysis.target.value },
    };
  }

  function render(proof, before, step, arg4, arg5) {
    let options = arg4;
    if (arguments.length === 2 &&
        before && isPlain(before) && Array.isArray(before.steps) &&
        (Object.prototype.hasOwnProperty.call(before, 'scope') ||
          Object.prototype.hasOwnProperty.call(before, 'status') ||
          Object.prototype.hasOwnProperty.call(before, 'finish'))) {
      const suppliedTrace = before;
      const rootStep = proof && proof.root && Array.isArray(proof.root.steps)
        ? proof.root.steps[0] : undefined;
      before = proof && proof.facts ? Array.from(proof.facts) : undefined;
      step = rootStep;
      options = { trace: suppliedTrace };
    } else if (arg4 && isPlain(arg4) && Array.isArray(arg4.steps) &&
        (Object.prototype.hasOwnProperty.call(arg4, 'scope') ||
          Object.prototype.hasOwnProperty.call(arg4, 'status') ||
          Object.prototype.hasOwnProperty.call(arg4, 'finish')) &&
        arg5 === undefined) {
      options = { trace: arg4 };
    }
    const normalized = normalizeOptions(options);
    if (!normalized) return null;
    const result = analyze(proof, before, step, normalized);
    if (!result.ok) return null;
    const analysis = result.analysis;
    const base = buildReadableBase(proof, before);
    if (!base) return null;
    const focus = analysis.focus;
    const writer = normalized.writer || View.createProofWriter(
      writerContext(base, analysis));
    const number = Number.isInteger(normalized.first)
      ? normalized.first
      : Number.isInteger(normalized.number) ? normalized.number : 1;
    const beforeState = base.before.slice();
    const cards = [];
    const focusEntries = new Map(
      analysis.focusScores.map(entry => [entry.cell, entry]));

    // Card 1: why this focus + compact complete table of 2^focus schemes.
    const firstCard = writer.card({
      number,
      before: beforeState,
      conclusions: [],
      css: 'pwall-projected-enumeration',
      describe(api) {
        const focusLetters = focus.map(cell => api.letter(cell)).join('、');
        const targetLetter = api.letter(analysis.target.cell);
        const title = `焦点 ${focusLetters} 共有 ` +
          `${analysis.initialCount} 种雷空组合`;
        const lines = [];
        const targetEntry = focusEntries.get(analysis.target.cell);
        const focusEntryList = focus.map(cell => focusEntries.get(cell));
        const commonFlags = focusEntryList.reduce((common, entry) => {
          if (common === null) return entry.flagNeighbors.slice();
          return common.filter(flag => entry.flagNeighbors.includes(flag));
        }, null) || [];
        const targetClueText = targetEntry.sharedClues.length
          ? `被${targetEntry.sharedClues.map(clue => api.clue(clue)).join('、')}看到`
          : '';
        const targetFlagText = targetEntry.flagNeighbors.length
          ? `邻旗 ${targetEntry.flagNeighbors.map(flag => api.letter(flag)).join('、')}`
          : '';
        const targetRelation = [targetClueText, targetFlagText]
          .filter(Boolean).join('并');
        const otherParts = focus
          .filter(cell => cell !== analysis.target.cell)
          .map(cell => {
            const entry = focusEntries.get(cell);
            const clues = entry.sharedClues.map(clue => api.clue(clue)).join('、');
            return clues
              ? `${api.letter(cell)} 连${clues}`
              : `${api.letter(cell)}`;
          });
        const commonFlagText = commonFlags
          .map(flag => api.letter(flag)).join('、');
        if (commonFlagText) {
          const othersText = otherParts.length
            ? `；${otherParts.join('，')}，也都邻旗 ${commonFlagText}` : '';
          lines.push(`目标 ${targetLetter} ${targetRelation || '是待定格'}` +
            `${othersText}。它们都受围绕旗 ${commonFlagText} 的雷段约束，` +
            `所以把 ${focusLetters} 一起列出，就能看清目标 ${targetLetter} ` +
            `是否总${analysis.target.value ? '为雷' : '为空'}。`);
        } else {
          const othersText = otherParts.length
            ? `；${otherParts.join('，')}` : '';
          lines.push(`目标 ${targetLetter} ${targetRelation || '是待定格'}` +
            `${othersText}。这些格受相关雷段约束，把它们一起列出就能看清目标 ` +
            `${targetLetter} 是否总${analysis.target.value ? '为雷' : '为空'}。`);
        }
        const sameShared = analysis.focusSelection.sameSharedNotSelected;
        if (sameShared.length) {
          const shown = sameShared.slice(0, 2).map(entry =>
            `${api.letter(entry.cell)} 也被` +
            `${entry.sharedClues.map(clue => api.clue(clue)).join('、')}看到，` +
            `但不邻已知旗`).join('；');
          lines.push(`${shown}，所以不列入${sameShared.length > 2 ? '等' : ''}。`);
        }
        if (analysis.focusSelection.flagAdjacentNotSelected.length ||
            analysis.focusSelection.restNotSelectedCount) {
          lines.push(`其余未知格不同时满足“被至少两条线索看到”和“邻已知旗”。`);
        }
        lines.push(`焦点格的全部雷空组合：`);
        lines.push(schemeTable(analysis.initialSchemes, focus, api));
        return { title, text: lines };
      },
    });
    firstCard.opts.focusCells = new Set(focus);
    firstCard.opts.insetClueBadges = true;
    cards.push(firstCard);

    // One card per certificate op: actual flag/length/end relations, grouped
    // eliminations, and a compact table of the schemes left.
    for (let opIndex = 0; opIndex < analysis.ops.length; opIndex++) {
      const record = analysis.ops[opIndex];
      const isLast = opIndex === analysis.ops.length - 1;
      const remaining = analysis.initialSchemes
        .filter(scheme => record.afterMasks.includes(scheme.mask));
      const cardNumber = number + opIndex + 1;
      const card = writer.card({
        number: cardNumber,
        before: beforeState,
        conclusions: isLast ? analysis.conclusions.map(item =>
          ({ cell: item.cell, val: item.val })) : [],
        css: 'pwall-projected-enumeration',
        describe(api) {
          const title = isLast
            ? factText({
              kind: 'count',
              cells: [analysis.target.cell],
              lo: analysis.target.value,
              hi: analysis.target.value,
            }, api)
            : factText(record.fact, api);
          const lines = [];
          if (record.premises.length) {
            const premiseText = record.premises
              .map(premise => factText(premise.fact, api)).join('；');
            lines.push(`前面留下的 ${record.beforeMasks.length} 种已满足` +
              ` ${premiseText}。`);
          }
          for (const relation of record.relations)
            lines.push(relationText(relation, api));
          for (let ci = 0; ci < record.conditions.length; ci++) {
            const condition = record.conditions[ci];
            const eliminated = record.eliminations.filter(item =>
              item.conditionIndex === ci);
            if (condition.kind === 'premise') {
              if (eliminated.length) {
                lines.push(`与前面的事实不符，排除第 ` +
                  `${numberList(eliminated.map(item => item.initialNumber))} 种。`);
              }
              continue;
            }
            if (!eliminated.length) {
              lines.push(`按${api.clue(condition.clue)}，没有排除新方案。`);
              continue;
            }
            const numbers = numberList(eliminated.map(item =>
              item.initialNumber));
            lines.push(`按${api.clue(condition.clue)}，排除第 ${numbers} 种（` +
              eliminationSummary(condition, api) + `）。`);
          }
          lines.push(`这些局部雷段的长度关系见${api.wiki('w-local-flag-runs', '旗两旁的雷段')}。`);
          if (!isLast) {
            lines.push(`剩下 ${remaining.length} 种：`);
            lines.push(schemeTable(remaining, focus, api));
            lines.push(`这 ${remaining.length} 种里，` +
              `${factText(record.fact, api)}。`);
          } else {
            lines.push(`留下 ${analysis.finalCount} 种：`);
            lines.push(schemeTable(analysis.finalSchemes, focus, api));
            lines.push(`分别对应初始第 ` +
              `${analysis.finalSchemes.map(scheme => scheme.initialNumber).join('、')} 种。`);
            lines.push(`这 ${analysis.finalCount} 种里，目标 ` +
              `${api.letter(analysis.target.cell)} 都是` +
              `${analysis.target.value ? '雷' : '空'}，所以 ` +
              `${api.letter(analysis.target.cell)} 必` +
              `${analysis.target.value ? '为雷' : '为空'}。`);
            lines.push(`它们只是焦点格上的局部方案，不是整盘完整解。`);
            lines.push(`圆点只标在焦点 ${focus.map(cell => api.letter(cell)).join('、')} 上，表示对应方案在该格有雷` +
              `（目标 ${api.letter(analysis.target.cell)} 已确定为${analysis.target.value ? '雷' : '空'}，直接显示）；` +
              `焦点外未枚举的未知格没有画点，不能当作空格。`);
          }
          return { title, text: lines };
        },
      });
      card.opts.focusCells = new Set(focus);
      card.opts.insetClueBadges = true;
      if (isLast) {
        card.opts.scenarioOnly = true;
        card.opts.scenarioMines = analysis.finalSchemes.map(scheme => scheme.mines.slice());
        card.opts.scenarioDots = {
          labels: analysis.finalSchemes.map((_, index) => `方案${index + 1}`),
          caption: '',
        };
      }
      cards.push(card);
    }
    const cardTextStyle = 'flex:1 1 800px;max-width:800px;min-width:0;';
    for (const card of cards) card.textStyle = cardTextStyle;

    const htmlProof = {
      N: base.N,
      rows: base.rows.slice(),
      wall: true,
      clues: base.clues.map(clue => ({ cell: clue.cell })),
      target: { cell: analysis.target.cell, value: analysis.target.value },
    };
    const html = writer.html(htmlProof, cards);
    const text = writer.text(cards);
    return {
      production: true,
      mode: 'projected-enumeration',
      classification: 'small-enumeration-candidate',
      flags: ['explicit-small-enumeration', 'projected-wall-enumeration'],
      analysis,
      witness: analysis,
      step: cloneData(proof.root.steps[0]),
      refs: null,
      evidence: analysis.evidence,
      cards,
      html,
      text,
      cardCount: cards.length,
    };
  }

  function cards(arg1, arg2, arg3, arg4) {
    if (arg1 && isPlain(arg1) && Object.prototype.hasOwnProperty.call(arg1, 'proof') &&
        arg2 === undefined)
      return render(arg1.proof, arg1.before, arg1.step, arg1);
    return render(arg1, arg2, arg3, arg4);
  }

  function html(proof, before, step, options) {
    return render(proof, before, step, options)?.html || '';
  }

  function text(proof, before, step, options) {
    return render(proof, before, step, options)?.text || '';
  }

  function cardCount(proof, before, step, options) {
    const analysis = inspect(proof, before, step, options);
    return analysis ? analysis.cardCount : 0;
  }

  function handles(arg1, arg2, arg3) {
    if (arguments.length === 1) {
      const value = arg1;
      return Boolean(value && (
        value.kind === 'derive' && value.rule?.type === 'wall-chain' ||
        value.type === 'wall-chain'));
    }
    return Boolean(inspect(arg1, arg2, arg3));
  }

  return {
    production: true,
    DEFAULT_BUDGET: DEFAULTS,
    mode: 'projected-enumeration',
    classification: 'small-enumeration-candidate',
    handles,
    explain,
    inspect,
    readableRelations,
    cards,
    render,
    html,
    text,
    cardCount,
  };
});
