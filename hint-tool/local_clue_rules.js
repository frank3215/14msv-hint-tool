/*
 * Per-clue V/X local rule normalization and compilation.
 *
 * This module deliberately depends only on Engine and Core. It owns identity,
 * reading range and initial board-known validation, and exposes the single
 * mathematical source used by the public proof operator: an exact ordinary
 * mine count over the clue's currently unknown cells. It contains no DP, no
 * boolean/forced-cell publication and no proof search.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'), require('./proof_core.js'));
  else root.HintLocalClueRules = factory(root.HintEngine, root.HintProofCore);
})(typeof self !== 'undefined' ? self : this, function (E, Core) {
  'use strict';

  const SAFE = 0, MINE = 1, UNKNOWN = -1;
  const SUPPORTED = Object.freeze(['V', 'X']);
  const RAW_GLYPHS = Object.freeze({
    o: 'V', O: 'V',
    z: 'X', Z: 'X',
    m: 'M', M: 'M', n: 'N', N: 'N',
    g: 'L', G: 'L', l: 'L', L: 'L',
    s: 'P', S: 'P', t: 'W', T: 'W', i: 'E', I: 'E',
  });
  const GLOBAL_CLUE_KEYS = Object.freeze([
    'multi', 'liar', 'wall', 'cross', 'cancellation', 'p', 'e',
  ]);
  const GLOBAL_PROOF_KEYS = Object.freeze([
    ...GLOBAL_CLUE_KEYS, 'conn', 'outside', 'quad', 'triple', 'domino', 'snake', 'balance',
  ]);
  const HIDDEN_KEYS = Object.freeze([
    'truth', 'solution', 'solutionSummary', 'clueRows', 'proofBoard',
  ]);

  function fail(code, message, extra = {}) {
    const error = new Error(`[${code}] ${message}`);
    error.code = code;
    Object.assign(error, extra);
    return error;
  }

  const owns = (value, key) => Object.prototype.hasOwnProperty.call(value, key);
  const isPlain = value => value !== null && typeof value === 'object' &&
    !Array.isArray(value) && (Object.getPrototypeOf(value) === Object.prototype ||
      Object.getPrototypeOf(value) === null);

  function canonicalValue(value, active = new WeakSet()) {
    if (value === null) return null;
    if (typeof value === 'string' || typeof value === 'boolean') return value;
    if (typeof value === 'number') {
      if (!Number.isFinite(value) || Object.is(value, -0)) throw new Error('non-finite number');
      return value;
    }
    if (typeof value !== 'object' || active.has(value)) throw new Error('non-canonical value');
    active.add(value);
    let out;
    if (Array.isArray(value)) {
      out = value.map(item => canonicalValue(item, active));
    } else if (isPlain(value)) {
      out = {};
      for (const key of Object.keys(value).sort()) {
        if (value[key] === undefined) continue;
        out[key] = canonicalValue(value[key], active);
      }
    } else {
      active.delete(value);
      throw new Error('non-plain object');
    }
    active.delete(value);
    return out;
  }

  function cloneJson(value, label = 'value') {
    try {
      return canonicalValue(value);
    } catch (_) {
      throw fail('INVALID_EVIDENCE', `${label} 必须是可比较的普通 JSON 值`);
    }
  }

  function stableKey(value) {
    if (value === null || typeof value !== 'object') return JSON.stringify(value);
    if (Array.isArray(value)) return '[' + value.map(stableKey).join(',') + ']';
    return '{' + Object.keys(value).sort().filter(key => value[key] !== undefined)
      .map(key => JSON.stringify(key) + ':' + stableKey(value[key])).join(',') + '}';
  }

  function sameCanonical(a, b) {
    return stableKey(a) === stableKey(b);
  }

  function containsHiddenField(value, active = new WeakSet()) {
    if (value === null || typeof value !== 'object') return false;
    if (active.has(value)) return false;
    active.add(value);
    if (Array.isArray(value)) {
      const hit = value.some(item => containsHiddenField(item, active));
      active.delete(value);
      return hit;
    }
    if (!isPlain(value)) { active.delete(value); return false; }
    const hit = Object.keys(value).some(key =>
      HIDDEN_KEYS.includes(key) || containsHiddenField(value[key], active));
    active.delete(value);
    return hit;
  }

  function rejectHiddenFields(value, label) {
    if (containsHiddenField(value)) {
      throw fail('HIDDEN_FIELD_REJECTED',
        `${label} 不得包含隐藏解法或盘面字段（truth/solution/solutionSummary/clueRows/proofBoard）`);
    }
  }

  function normalizeLocalRule(rawRule) {
    if (rawRule === undefined || rawRule === null) {
      throw fail('LOCAL_RULE_MISSING', '证据线索缺少自己的局部规则 rule');
    }
    if (!isPlain(rawRule)) {
      throw fail('LOCAL_RULE_INVALID', '局部规则 rule 必须是带 scope:"clue" 的对象');
    }
    if (!owns(rawRule, 'scope')) {
      throw fail('LOCAL_RULE_SCOPE_MISSING', '局部规则对象必须显式写明 scope:"clue"');
    }
    if (rawRule.scope !== 'clue') {
      throw fail('LOCAL_RULE_SCOPE_CONFLICT',
        `局部规则只能作用于单条线索（scope:"clue"），收到 ${JSON.stringify(rawRule.scope)}`);
    }
    const code = rawRule.code;
    if (typeof code !== 'string' || !SUPPORTED.includes(code)) {
      throw fail('LOCAL_RULE_UNSUPPORTED',
        `当前只支持逐线索普通雷数规则 V/X，收到 ${JSON.stringify(code)}；不退回普通 V`);
    }
    const allowed = code === 'X'
      ? new Set(['scope', 'code', 'rawGlyph', 'reach'])
      : new Set(['scope', 'code', 'rawGlyph']);
    for (const key of Object.keys(rawRule)) {
      if (allowed.has(key)) continue;
      if (GLOBAL_CLUE_KEYS.includes(key) || ['coloring', 'board', 'global', 'conn', 'outside', 'quad',
        'triple', 'domino', 'snake', 'balance'].includes(key)) {
        throw fail('LOCAL_RULE_SCOPE_CONFLICT',
          `局部规则混入全盘开关或全盘参数 ${key}；不能用全盘开关代替逐线索 rule`);
      }
      throw fail('LOCAL_RULE_INVALID', `局部规则 ${code} 含有不允许的字段 ${key}`);
    }
    let rawGlyph;
    if (owns(rawRule, 'rawGlyph')) {
      const glyph = rawRule.rawGlyph;
      if (typeof glyph !== 'string' || glyph.length !== 1 || !owns(RAW_GLYPHS, glyph)) {
        throw fail('LOCAL_RULE_ENCODING_UNSUPPORTED',
          `原始字形 ${JSON.stringify(glyph)} 不属于已确认的局部规则编码`);
      }
      const mapped = RAW_GLYPHS[glyph];
      if (!SUPPORTED.includes(mapped)) {
        throw fail('LOCAL_RULE_UNSUPPORTED',
          `原始字形 ${glyph} 属于未支持的局部规则 ${mapped}；首版只接 V/X`);
      }
      if (mapped !== code) {
        throw fail('LOCAL_RULE_ENCODING_CONFLICT',
          `原始字形 ${glyph} 对应 ${mapped}，与局部规则 ${code} 不符`);
      }
      rawGlyph = glyph;
    }
    if (code === 'X') {
      if (!owns(rawRule, 'reach')) {
        throw fail('LOCAL_RULE_PARAM_MISSING', '大十字局部规则 X 必须写明 reach:2');
      }
      if (rawRule.reach !== 2) {
        throw fail('LOCAL_RULE_PARAM_INVALID',
          `当前只支持大十字局部规则 X 的 reach:2，收到 ${JSON.stringify(rawRule.reach)}`);
      }
      const out = { scope: 'clue', code: 'X' };
      if (rawGlyph !== undefined) out.rawGlyph = rawGlyph;
      out.reach = 2;
      return out;
    }
    const out = { scope: 'clue', code: 'V' };
    if (rawGlyph !== undefined) out.rawGlyph = rawGlyph;
    return out;
  }

  function canonicalRule(rule) {
    return normalizeLocalRule(rule);
  }

  function ruleRegion(N, cell, rule) {
    const normalized = normalizeLocalRule(rule);
    if (!Number.isInteger(N) || N < 1 || !Number.isInteger(cell) || cell < 0 || cell >= N * N) {
      throw fail('INVALID_BOARD', '局部规则几何的尺寸或线索格无效');
    }
    if (normalized.code === 'X') return E.crossRegion(N, cell, 2);
    const r = Math.floor(cell / N), c = cell % N, out = [];
    for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
      if (!dr && !dc) continue;
      const rr = r + dr, cc = c + dc;
      if (rr >= 0 && rr < N && cc >= 0 && cc < N) out.push(rr * N + cc);
    }
    return out.sort((a, b) => a - b);
  }

  function maxReading(N, cell, rule) {
    const normalized = normalizeLocalRule(rule);
    const region = ruleRegion(N, cell, normalized);
    return normalized.code === 'X' ? region.length - 1 : region.length;
  }

  function geometryMeta(N, cell, rule) {
    const normalized = normalizeLocalRule(rule);
    const cells = ruleRegion(N, cell, normalized);
    return {
      kind: normalized.code === 'X' ? 'cross-line' : 'neighbors8',
      cells: cells.slice(),
    };
  }

  function readingMeta(N, cell, rule, value) {
    const max = maxReading(N, cell, rule);
    return { displayed: value, min: 0, max };
  }

  function normalizeEvidenceItem(item, index, N, rows, facts, seen) {
    if (!isPlain(item)) throw fail('INVALID_EVIDENCE', `evidence[${index}] 必须是对象`);
    for (const key of Object.keys(item)) {
      if (!['kind', 'cell', 'value', 'rule', 'source'].includes(key)) {
        if (GLOBAL_PROOF_KEYS.includes(key) || ['coloring', 'reach'].includes(key)) {
          throw fail('LOCAL_RULE_SCOPE_CONFLICT',
            `evidence[${index}] 混入全盘开关 ${key}；不能代替逐线索 rule`);
        }
        throw fail('INVALID_EVIDENCE', `evidence[${index}] 含有不允许的字段 ${key}`);
      }
    }
    if (item.kind !== 'clue') {
      throw fail('UNSUPPORTED_LOCAL_EVIDENCE',
        `逐线索 V/X 首版只接受 kind:"clue"，收到 ${JSON.stringify(item.kind)}`);
    }
    if (!Number.isInteger(item.cell) || item.cell < 0 || item.cell >= N * N) {
      throw fail('INVALID_EVIDENCE', `evidence[${index}] 的线索格无效`);
    }
    if (seen.has(item.cell)) {
      throw fail('DUPLICATE_EVIDENCE_CLUE', `证据线索格重复：${item.cell}`);
    }
    if (facts[item.cell] !== SAFE) {
      throw fail('INVALID_EVIDENCE', `证据线索格 ${item.cell} 不是已知安全格`);
    }
    if (!Number.isInteger(item.value) || item.value < 0) {
      throw fail('INVALID_EVIDENCE', `证据线索格 ${item.cell} 的读数必须是非负整数`);
    }
    const rule = normalizeLocalRule(item.rule);
    const max = maxReading(N, item.cell, rule);
    if (item.value > max) {
      throw fail('LOCAL_CLUE_READING_RANGE',
        `证据线索格 ${item.cell} 的读数 ${item.value} 超出局部规则 ${rule.code} 的范围 0..${max}`);
    }
    const row = Math.floor(item.cell / N), col = item.cell % N;
    const shown = E.clueValue(rows[row][col], false);
    if (shown < 0) {
      throw fail('LOCAL_CLUE_READING_MISMATCH',
        `证据线索格 ${item.cell} 的盘面显示不是已翻开的数字`);
    }
    if (shown !== item.value) {
      throw fail('LOCAL_CLUE_READING_MISMATCH',
        `证据线索格 ${item.cell} 的盘面数字 ${shown} 与读数 ${item.value} 不符`);
    }
    let source = null;
    if (owns(item, 'source')) {
      source = cloneJson(item.source, `evidence[${index}].source`);
    }
    const region = ruleRegion(N, item.cell, rule);
    const knownMines = region.filter(cell => facts[cell] === MINE).sort((a, b) => a - b);
    const unknownCells = region.filter(cell => facts[cell] === UNKNOWN).sort((a, b) => a - b);
    const remaining = item.value - knownMines.length;
    if (remaining < 0 || remaining > unknownCells.length) {
      throw fail('LOCAL_CLUE_CONFLICT',
        `证据线索格 ${item.cell} 的读数 ${item.value} 与盘面已知雷/未知格不符（已知雷 ${knownMines.length}，未知格 ${unknownCells.length}）`);
    }
    const compiled = {
      cell: item.cell,
      value: item.value,
      rule,
      source,
      evidenceIndex: index,
      geometry: geometryMeta(N, item.cell, rule),
      reading: readingMeta(N, item.cell, rule, item.value),
    };
    const canonicalEvidence = {
      kind: 'clue',
      cell: item.cell,
      value: item.value,
      rule,
      ...(source === null ? {} : { source }),
    };
    seen.add(item.cell);
    return { compiled, canonicalEvidence };
  }

  function normalizeDominoEvidence(item, index) {
    for (const key of Object.keys(item)) {
      if (key === 'kind') continue;
      if (GLOBAL_PROOF_KEYS.includes(key) || ['coloring', 'reach', 'rule', 'scope', 'code'].includes(key)) {
        throw fail('LOCAL_RULE_SCOPE_CONFLICT',
          `evidence[${index}] 的全局 [D] 项不能夹带作用域字段 ${key}`);
      }
      throw fail('INVALID_EVIDENCE',
        `evidence[${index}] 的全局 [D] 项只允许 {kind:"domino"}，不得含字段 ${key}`);
    }
    return { kind: 'domino' };
  }

  function checkScopeKeys(input, label) {
    for (const key of GLOBAL_PROOF_KEYS) {
      if (key === 'domino') continue;
      if (input[key] !== undefined && input[key] !== false && input[key] !== null) {
        throw fail('LOCAL_RULE_SCOPE_CONFLICT',
          `${label} 混入全盘规则开关 ${key}=${JSON.stringify(input[key])}；逐线索盘不能用全盘开关代替 rule`);
      }
    }
    for (const key of ['coloring', 'reach']) {
      if (input[key] !== undefined && input[key] !== null) {
        throw fail('LOCAL_RULE_SCOPE_CONFLICT',
          `${label} 混入全盘参数 ${key}；颜色/范围必须随逐线索 rule 保存`);
      }
    }
    if (input.total !== undefined && input.total !== null) {
      throw fail('UNSUPPORTED_LOCAL_EVIDENCE',
        `${label} 的总雷数证据/字段不在逐线索 V/X 首版范围内`);
    }
  }

  function validLocalRows(N,rows) {
    return Number.isInteger(N)&&N>0&&Array.isArray(rows)&&rows.length===N&&
      rows.every(row=>typeof row==='string'&&row.length===N&&/^[.F?0-9A-Da-n]+$/.test(row));
  }

  function parseLocalRows(N,rows) {
    if(!validLocalRows(N,rows))throw fail('INVALID_BOARD','盘面尺寸或字符格式无效');
    const facts=new Int8Array(N*N).fill(UNKNOWN);
    for(let r=0;r<N;r++)for(let c=0;c<N;c++){
      const ch=rows[r][c];
      if(ch==='F')facts[r*N+c]=MINE;
      else if(ch!=='.')facts[r*N+c]=SAFE;
    }
    return facts;
  }

  function compileLocalEvidence(input) {
    if (!isPlain(input)) throw fail('INVALID_INPUT', 'compileLocalEvidence 需要输入对象');
    rejectHiddenFields(input, '局部规则输入');
    const N = input.N;
    const rows = Array.isArray(input.rows) ? input.rows.slice()
      : typeof input.rows === 'string' ? input.rows.trim().split(/\r?\n/) : null;
    if (!validLocalRows(N,rows)) {
      throw fail('INVALID_BOARD', '盘面尺寸或字符格式无效');
    }
    checkScopeKeys(input, '局部规则输入');
    if (!Array.isArray(input.evidence) || !input.evidence.length) {
      throw fail('INVALID_EVIDENCE', '逐线索局部规则盘必须给出非空 evidence');
    }
    const facts = parseLocalRows(N, rows);
    const seen = new Set(), clues = [], evidence = [];
    let domino = false;
    for (let index = 0; index < input.evidence.length; index++) {
      const item = input.evidence[index];
      if (isPlain(item) && item.kind === 'domino') {
        if (domino) throw fail('DUPLICATE_EVIDENCE_DOMINO', '最小 evidence 不能重复包含全局 {kind:"domino"}');
        evidence.push(normalizeDominoEvidence(item, index));
        domino = true;
        continue;
      }
      const normalized = normalizeEvidenceItem(item, index, N, rows, facts, seen);
      clues.push(normalized.compiled);
      evidence.push(normalized.canonicalEvidence);
    }
    if (owns(input, 'domino')) {
      if (input.domino !== true && input.domino !== false) {
        throw fail('LOCAL_RULE_SCOPE_CONFLICT',
          `局部规则输入顶层 domino 必须是 true/false，收到 ${JSON.stringify(input.domino)}`);
      }
      if (input.domino === true && !domino) {
        throw fail('LOCAL_RULE_SCOPE_CONFLICT',
          '局部规则输入显式 domino:true，但 evidence 中没有显式授权的 {kind:"domino"}');
      }
      if (input.domino === false && domino) {
        throw fail('LOCAL_RULE_SCOPE_CONFLICT',
          'evidence 已显式授权 {kind:"domino"}，但顶层 domino:false 与之冲突');
      }
    }
    const target = input.target;
    if (!Core.validTarget(target, N * N)) throw fail('INVALID_TARGET', '目标格无效');
    if (facts[target.cell] !== UNKNOWN) throw fail('TARGET_NOT_UNKNOWN', '目标格不是盘面中的未知格');
    return {
      N,
      rows: rows.slice(),
      facts,
      factsArray: Array.from(facts),
      evidence,
      clues,
      domino,
      target: { cell: target.cell, value: target.value },
    };
  }

  function isLocalInput(input) {
    if (!isPlain(input)) return false;
    if (containsHiddenField(input)) return true;
    if (input.mixed === true || input.rainbow === true) return true;
    return Array.isArray(input.evidence) &&
      input.evidence.some(item => isPlain(item) && item.kind === 'clue' && owns(item, 'rule'));
  }

  function isLocalProof(proof) {
    if (!isPlain(proof)) return false;
    if (containsHiddenField(proof)) return true;
    if (owns(proof, 'localClues') || isLocalInput(proof) ||
        proof.mixed === true || proof.rainbow === true) return true;
    return Array.isArray(proof.clues) &&
      proof.clues.some(clue => isPlain(clue) &&
        owns(clue, 'rule'));
  }

  function compileLocalProofMetadata(proof) {
    if (!isPlain(proof)) throw fail('INVALID_PROOF_METADATA', '证明对象无效');
    rejectHiddenFields(proof, '局部规则证明');
    if (proof.version !== 2) {
      throw fail('INVALID_PROOF_METADATA', '逐线索局部规则证明必须使用 v2 证书');
    }
    checkScopeKeys(proof, '局部规则证明');
    if (!Array.isArray(proof.evidence)) {
      throw fail('INVALID_PROOF_METADATA', '逐线索局部规则证明缺少最小 evidence');
    }
    const compiled = compileLocalEvidence({
      N: proof.N,
      rows: proof.rows,
      evidence: proof.evidence,
      target: proof.target,
    });
    if (!sameCanonical(proof.evidence, compiled.evidence)) {
      throw fail('LOCAL_PROOF_METADATA_MISMATCH',
        'proof.evidence 与规范化最小证据不一致（不得夹带额外字段或改写 rule/source）');
    }
    if (!Array.isArray(proof.clues) || !sameCanonical(proof.clues, compiled.clues)) {
      throw fail('LOCAL_PROOF_METADATA_MISMATCH',
        'proof.clues 与按 proof.evidence 重编译的授权线索元数据不一致');
    }
    if (owns(proof, 'localClues') && !sameCanonical(proof.localClues, compiled.clues)) {
      throw fail('LOCAL_PROOF_METADATA_MISMATCH',
        'proof.localClues 与授权线索元数据不一致');
    }
    if (compiled.domino === true) {
      if (proof.domino !== true) {
        throw fail('LOCAL_PROOF_METADATA_MISMATCH',
          'evidence 已显式授权 [D]，proof.domino 必须严格为 true');
      }
    } else if (owns(proof, 'domino') && proof.domino !== false) {
      throw fail('LOCAL_PROOF_METADATA_MISMATCH',
        'evidence 未授权 [D]，proof.domino 不得为 true 或非布尔值');
    }
    return compiled;
  }

  function authorizedLocalClue(localClues, candidate) {
    if (!Array.isArray(localClues) || !isPlain(candidate)) return null;
    const key = stableKey(candidate);
    const matches = localClues.filter(clue => isPlain(clue) && stableKey(clue) === key);
    return matches.length === 1 ? matches[0] : null;
  }

  function deriveSourceFact(N, st, clue) {
    if (!Number.isInteger(N) || N < 1 || !st || st.length !== N * N || !isPlain(clue)) return null;
    const rule = normalizeLocalRule(clue.rule);
    const cell = clue.cell, value = clue.value;
    if (!Number.isInteger(cell) || cell < 0 || cell >= N * N ||
        !Number.isInteger(value) || value < 0) return null;
    const region = ruleRegion(N, cell, rule);
    const max = maxReading(N, cell, rule);
    if (value > max) return null;
    const knownMines = region.filter(c => st[c] === MINE).sort((a, b) => a - b);
    const unknownCells = region.filter(c => st[c] === UNKNOWN).sort((a, b) => a - b);
    if (!unknownCells.length) return null;
    const remaining = value - knownMines.length;
    if (!Number.isInteger(remaining) || remaining < 0 || remaining > unknownCells.length) return null;
    return {
      kind: 'count',
      cells: unknownCells,
      side: 'exact',
      value: remaining,
      region,
      knownMines,
    };
  }

  function ruleLabel(rule) {
    return rule.code === 'X' ? '大十字线规则' : '普通规则';
  }

  function ruleDescription(rule) {
    return rule.code === 'X'
      ? '只数横竖各两格，自己在正中且安全'
      : '只数周围八格';
  }

  return Object.freeze({
    SUPPORTED,
    RAW_GLYPHS,
    GLOBAL_CLUE_KEYS,
    GLOBAL_PROOF_KEYS,
    HIDDEN_KEYS,
    normalizeLocalRule,
    canonicalRule,
    ruleRegion,
    maxReading,
    geometryMeta,
    readingMeta,
    compileLocalEvidence,
    validLocalRows,
    parseLocalRows,
    compileLocalProofMetadata,
    isLocalInput,
    isLocalProof,
    authorizedLocalClue,
    deriveSourceFact,
    ruleLabel,
    ruleDescription,
    stableKey,
    sameCanonical,
    isPlain,
    owns,
  });
});
