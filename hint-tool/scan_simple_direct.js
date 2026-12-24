'use strict';

const fs = require('node:fs');
const fsp = require('node:fs/promises');
const path = require('node:path');
const crypto = require('node:crypto');
const { fork } = require('node:child_process');

const WORKER_PATH = path.join(__dirname, 'scan_worker.js');
const RULE_CODES = Object.freeze({
  C: 'conn',
  O: 'outside',
  Q: 'quad',
  T: 'triple',
  D: 'domino',
  M: 'multi',
  L: 'liar',
  W: 'wall',
  N: 'cancellation',
  X: 'cross',
});
const SUPPORTED_RULE_CODES = Object.freeze(['V', ...Object.keys(RULE_CODES)]);
const RULE_KEY_TO_CODE = Object.freeze(Object.fromEntries(
  Object.entries(RULE_CODES).map(([code, key]) => [key, code]),
));
const RULE_KEYS = Object.freeze([
  'conn', 'outside', 'quad', 'triple', 'domino',
  'multi', 'liar', 'wall', 'cancellation', 'cross',
]);
const OPTION_KEYS = Object.freeze(new Set([
  ...RULE_KEYS,
  'coloring', 'reach', 'total', 'propagator',
]));
const DEFAULT_OPTIONS = Object.freeze({
  conn: false,
  outside: false,
  quad: false,
  triple: false,
  domino: false,
  multi: false,
  liar: false,
  wall: false,
  cancellation: false,
  cross: false,
  coloring: 'checker',
  reach: 2,
});
const HELPTEXT = `用法：
  node hint-tool/scan_simple_direct.js --manifest /abs/manifest.json --out /abs/out [选项]

选项：
  --limit n                 本次最多处理 n 个未完成关卡
  --rules V,C,M             仅保留启用规则与之有交集的关卡（V/C/D/Q/O/T/W/L/M/N/X）
  --sizes 5,6               仅保留指定 N 的关卡
  --resume                  从 checkpoint.json 的最后完整轮继续
  --safe-apply reveal|blank 安全格翻开 clueRows 真实内容（默认）或仅标为 ?
  --round-timeout-ms n      每轮隔离 worker 超时毫秒数（默认 180000）

Manifest：权威 14msv-proof-scan-manifest（groups[].puzzles[]），或临时 JSON 数组，元素为
  {id, N, rows, options, truth, clueRows, total}
  options 可写为 rules/ruleOptions/rule；rule 可为 "C,M" 或代码数组。
  支持 V/C/D/Q/O/T/W/L/M/N/X；未知规则或 S(snake) 会报 unsupported/integration-gap。
  truth 仅用于核对 hint/apply，不会传给 worker/prover/audit；推荐 N 行 1/0。
  clueRows 为游戏真实翻开内容：安全空格写 ?，数字线索写数字，雷写 F。
  权威 manifest 通过 scan_levels.loadManifest/createPuzzleHandle 读取，状态键使用
  entry.key（跨 group 唯一）；隐藏布局不展平，仅在应用目标格时调用 handle.revealCell。
`;

function parseArgs(argv) {
  const args = {
    manifest: null,
    out: null,
    limit: null,
    rules: null,
    sizes: null,
    resume: false,
    safeApply: 'reveal',
    safeApplyExplicit: false,
    roundTimeoutMs: 180000,
    help: false,
  };
  const takeValue = (name, supplied, i) => {
    if (supplied !== undefined) return supplied;
    if (i + 1 >= argv.length) throw new Error('参数缺少取值：' + name);
    return argv[++i];
  };
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === '--help' || arg === '-h') {
      args.help = true;
      continue;
    }
    if (arg === '--resume') {
      args.resume = true;
      continue;
    }
    if (!arg.startsWith('--')) throw new Error('未知参数：' + arg);
    const eq = arg.indexOf('=');
    const name = eq >= 0 ? arg.slice(0, eq) : arg;
    const inline = eq >= 0 ? arg.slice(eq + 1) : undefined;
    switch (name) {
      case '--manifest':
        args.manifest = takeValue(name, inline, i);
        if (inline === undefined) i++;
        break;
      case '--out':
        args.out = takeValue(name, inline, i);
        if (inline === undefined) i++;
        break;
      case '--limit':
        args.limit = takeValue(name, inline, i);
        if (inline === undefined) i++;
        break;
      case '--rules':
        args.rules = takeValue(name, inline, i);
        if (inline === undefined) i++;
        break;
      case '--sizes':
        args.sizes = takeValue(name, inline, i);
        if (inline === undefined) i++;
        break;
      case '--safe-apply':
      case '--safe-mode':
        args.safeApply = takeValue(name, inline, i);
        args.safeApplyExplicit = true;
        if (inline === undefined) i++;
        break;
      case '--round-timeout-ms':
      case '--timeout-ms':
        args.roundTimeoutMs = Number(takeValue(name, inline, i));
        if (inline === undefined) i++;
        break;
      default:
        throw new Error('未知参数：' + name);
    }
  }
  if (args.help) return args;
  if (!args.manifest) throw new Error('缺少 --manifest /abs/manifest.json');
  if (!args.out) throw new Error('缺少 --out /abs/out');
  if (args.limit != null) {
    if (!/^\d+$/.test(String(args.limit))) throw new Error('--limit 必须是非负整数');
    args.limit = Number(args.limit);
  }
  if (!Number.isInteger(args.roundTimeoutMs) || args.roundTimeoutMs <= 0) {
    throw new Error('--round-timeout-ms 必须是正整数');
  }
  const safeAlias = {
    reveal: 'reveal', digit: 'reveal', digits: 'reveal', number: 'reveal', clue: 'reveal',
    blank: 'blank', '?': 'blank', safe: 'blank',
  };
  const normalizedSafe = safeAlias[String(args.safeApply).toLowerCase()];
  if (!normalizedSafe) throw new Error('--safe-apply 只能是 reveal 或 blank');
  args.safeApply = normalizedSafe;
  args.rules = parseRuleCodeFilter(args.rules);
  args.sizes = parseSizeFilter(args.sizes);
  return args;
}

function unsupportedRuleError(token) {
  const text = String(token);
  const normalized = text.trim().toLowerCase();
  if (normalized === 's' || normalized === 'snake') {
    return new Error(`不支持的规则 ${text}（snake）：snake_proof.js 未接入生产 IHS/engine/proof_search（integration-gap）`);
  }
  return new Error(`不支持的规则/选项：${text}（unsupported；当前仅支持 ${SUPPORTED_RULE_CODES.join('/')}）`);
}

function parseRuleCodeFilter(value) {
  if (value == null || String(value).trim() === '') return null;
  const out = new Set();
  for (const token of String(value).split(/[,\s+]+/).filter(Boolean)) {
    const code = token.toUpperCase();
    if (SUPPORTED_RULE_CODES.includes(code)) {
      out.add(code);
      continue;
    }
    const lower = token.toLowerCase();
    if (RULE_KEY_TO_CODE[lower]) out.add(RULE_KEY_TO_CODE[lower]);
    else throw unsupportedRuleError(token);
  }
  return out.size ? out : null;
}

function parseSizeFilter(value) {
  if (value == null || String(value).trim() === '') return null;
  const out = new Set();
  for (const token of String(value).split(/[,\s]+/).filter(Boolean)) {
    if (!/^\d+$/.test(token) || Number(token) <= 0) throw new Error('--sizes 含无效边长：' + token);
    out.add(Number(token));
  }
  return out.size ? out : null;
}

function freshOptions() {
  return { ...DEFAULT_OPTIONS };
}

function applyRuleSpec(spec, target, context) {
  if (spec == null) return { sawVanilla: false };
  if (typeof spec === 'string') {
    let sawVanilla = false;
    for (const token of spec.split(/[,\s+]+/).filter(Boolean)) {
      const upper = token.toUpperCase();
      if (upper === 'V') {
        sawVanilla = true;
        continue;
      }
      if (RULE_CODES[upper]) {
        target[RULE_CODES[upper]] = true;
        continue;
      }
      const lower = token.toLowerCase();
      if (RULE_KEY_TO_CODE[lower]) {
        target[lower] = true;
        continue;
      }
      throw unsupportedRuleError(token);
    }
    return { sawVanilla };
  }
  if (Array.isArray(spec)) {
    let sawVanilla = false;
    for (const entry of spec) {
      const out = applyRuleSpec(entry, target, context);
      if (out && out.sawVanilla) sawVanilla = true;
    }
    return { sawVanilla };
  }
  if (typeof spec !== 'object') throw new Error(`不支持的规则/选项：${String(spec)}（unsupported）`);
  let sawVanilla = false;
  for (const key of Object.keys(spec)) {
    if (key === 'rules' || key === 'options' || key === 'rule' || key === 'ruleOptions') {
      const nested = applyRuleSpec(spec[key], target, context);
      if (nested && nested.sawVanilla) sawVanilla = true;
      continue;
    }
    if (!OPTION_KEYS.has(key)) {
      throw unsupportedRuleError(key);
    }
  }
  for (const key of RULE_KEYS) {
    if (Object.prototype.hasOwnProperty.call(spec, key)) {
      if (typeof spec[key] !== 'boolean') {
        throw new Error(`规则选项 ${key} 必须是布尔值（unsupported）`);
      }
      target[key] = spec[key];
    }
  }
  if (typeof spec.coloring === 'string' && spec.coloring) target.coloring = spec.coloring;
  if (spec.reach != null && Number.isInteger(Number(spec.reach))) target.reach = Number(spec.reach);
  if (spec.propagator != null && typeof spec.propagator !== 'boolean') {
    throw new Error('规则选项 propagator 必须是布尔值（unsupported）');
  }
  return { sawVanilla };
}

function normalizeRuleOptions(item, total) {
  const target = freshOptions();
  let sawVanilla = false;
  for (const spec of [item.rule, item.rules, item.options, item.ruleOptions]) {
    if (spec == null) continue;
    const parsed = applyRuleSpec(spec, target);
    if (parsed && parsed.sawVanilla) sawVanilla = true;
  }
  // buildCtx defaults conn=true when omitted; the page passes an explicit
  // boolean for every rule, so keep unspecified rules disabled here.
  for (const key of RULE_KEYS) target[key] = target[key] === true;
  if (!target.coloring) target.coloring = 'checker';
  if (!Number.isInteger(target.reach) || target.reach <= 0) target.reach = 2;
  const anyEnabled = RULE_KEYS.some(key => target[key] === true);
  return {
    options: target,
    total: Number.isInteger(total) ? total : null,
    vanilla: sawVanilla || !anyEnabled,
  };
}

function activeRuleCodes(options, total, vanilla) {
  const codes = [];
  for (const [code, key] of Object.entries(RULE_CODES)) {
    if (options && options[key] === true) codes.push(code);
  }
  if (vanilla && codes.length === 0) codes.unshift('V');
  return codes;
}

function normalizeGrid(value, N, fieldName, levelId) {
  let rows = null;
  if (Array.isArray(value)) {
    if (value.length === N && value.every(row => typeof row === 'string')) {
      rows = value.map(row => row.trim());
    } else if (value.length === N && value.every(row => Array.isArray(row))) {
      rows = value.map(row => row.map(ch => String(ch)).join(''));
    } else if (value.length === N * N) {
      const chars = value.map(ch => String(ch));
      rows = [];
      for (let r = 0; r < N; r++) rows.push(chars.slice(r * N, (r + 1) * N).join(''));
    }
  } else if (typeof value === 'string') {
    const trimmed = value.replace(/\r/g, '');
    if (trimmed.includes('\n')) {
      const lines = trimmed.split('\n').filter(line => line.length > 0);
      if (lines.length === N) rows = lines.map(line => line.trim());
    } else if (trimmed.trim().length === N * N) {
      const chars = trimmed.trim();
      rows = [];
      for (let r = 0; r < N; r++) rows.push(chars.slice(r * N, (r + 1) * N));
    }
  }
  if (!Array.isArray(rows) || rows.length !== N || rows.some(row => row.length !== N)) {
    throw new Error(`关卡 ${levelId} 的 ${fieldName} 不是 ${N}×${N} 字符串行`);
  }
  for (const row of rows) {
    if (!/^[.F?0-9A-Da-n]+$/.test(row)) {
      throw new Error(`关卡 ${levelId} 的 ${fieldName} 含非法字符：${row}`);
    }
  }
  return rows;
}

function truthCharToValue(ch) {
  if (typeof ch === 'boolean') return ch ? 1 : 0;
  if (typeof ch === 'number') return ch === 1 ? 1 : ch === 0 ? 0 : null;
  const text = String(ch);
  if (text === '1' || /^[FM*Xx#]$/.test(text)) return 1;
  if (text === '0' || ['.', '?', 'S', '_'].includes(text)) return 0;
  // Also accept a clue grid where mines are marked F/* and safe digits 2-8
  // remain visible. '1' stays reserved for canonical mine=1 truth.
  if (/^[2-8A-Da-n]$/.test(text)) return 0;
  return null;
}

function normalizeTruth(value, N, levelId) {
  const n = N * N;
  let raw = value;
  if (raw && typeof raw === 'object' && !Array.isArray(raw)) {
    raw = raw.rows ?? raw.grid ?? raw.cells ?? raw.mines;
  }
  let chars = null;
  if (typeof raw === 'string') {
    const text = raw.replace(/\r/g, '').trim();
    if (text.includes('\n')) {
      const lines = text.split('\n').map(line => line.trim()).filter(Boolean);
      if (lines.length === N && lines.every(line => line.length === N)) chars = lines.join('').split('');
    } else if (text.length === n) {
      chars = text.split('');
    }
  } else if (Array.isArray(raw)) {
    if (raw.length === N && raw.every(row => typeof row === 'string' && row.trim().length === N)) {
      chars = raw.map(row => row.trim()).join('').split('');
    } else if (raw.length === N && raw.every(row => Array.isArray(row) && row.length === N)) {
      chars = raw.flat();
    } else if (raw.length === n) {
      chars = raw;
    }
  }
  if (!chars || chars.length !== n) throw new Error(`关卡 ${levelId} 的 truth 长度不是 ${N}×${N}`);
  const truth = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    const bit = truthCharToValue(chars[i]);
    if (bit == null) throw new Error(`关卡 ${levelId} 的 truth 第 ${i} 格无法解析：${chars[i]}`);
    truth[i] = bit;
  }
  return truth;
}

function countUnknown(rows) {
  let count = 0;
  for (const row of rows) for (const ch of row) if (ch === '.') count++;
  return count;
}

function safeFileStem(id) {
  const clean = String(id).replace(/[^A-Za-z0-9._-]+/g, '_').replace(/^_+|_+$/g, '').slice(0, 64) || 'level';
  const hash = crypto.createHash('sha1').update(String(id)).digest('hex').slice(0, 10);
  return `${clean}-${hash}`;
}

async function atomicWriteJson(file, value) {
  const tmp = `${file}.tmp-${process.pid}-${Date.now()}`;
  await fsp.writeFile(tmp, JSON.stringify(value, null, 2) + '\n', 'utf8');
  await fsp.rename(tmp, file);
}

async function readJsonIfExists(file) {
  try {
    return JSON.parse(await fsp.readFile(file, 'utf8'));
  } catch (error) {
    if (error && error.code === 'ENOENT') return null;
    throw new Error(`读取 ${file} 失败：${error.message}`);
  }
}

async function readJsonlIds(file) {
  const ids = new Set();
  const keys = new Set();
  try {
    const text = await fsp.readFile(file, 'utf8');
    for (const line of text.split('\n')) {
      if (!line.trim()) continue;
      let record;
      try {
        record = JSON.parse(line);
      } catch (error) {
        throw new Error(`${file} 含无法解析的 JSONL 行：${error.message}`);
      }
      if (record.id != null) ids.add(String(record.id));
      if (record.id != null && record.kind != null) keys.add(`${record.id}|${record.kind}`);
    }
  } catch (error) {
    if (error && error.code === 'ENOENT') return { ids, keys };
    throw error;
  }
  return { ids, keys };
}

function loadFlatLevels(array, cliSafeApply, cliSafeApplyExplicit) {
  const seen = new Set();
  const levels = array.map((item, index) => {
    if (!item || typeof item !== 'object') throw new Error(`manifest 第 ${index} 项不是对象`);
    const id = item.id;
    if (id == null || String(id).trim() === '') throw new Error(`manifest 第 ${index} 项缺少 id`);
    const key = String(id);
    if (seen.has(key)) throw new Error('manifest 含重复 id：' + key);
    seen.add(key);
    const N = item.N;
    if (!Number.isInteger(N) || N <= 0) throw new Error(`关卡 ${key} 的 N 无效`);
    const rows = normalizeGrid(item.rows, N, 'rows', key);
    let total = item.total;
    if (!Number.isInteger(total)) {
      for (const candidate of [item.options, item.ruleOptions, item.rules, item.rule]) {
        if (candidate && typeof candidate === 'object' && !Array.isArray(candidate) && Number.isInteger(candidate.total)) {
          total = candidate.total;
          break;
        }
      }
    }
    if (total != null) {
      if (!Number.isInteger(total) || total < 0 || total > N * N) {
        throw new Error(`关卡 ${key} 的 total 无效`);
      }
    }
    const normalized = normalizeRuleOptions(item, total);
    const truth = normalizeTruth(item.truth, N, key);
    const clueRows = item.clueRows == null ? null : normalizeGrid(item.clueRows, N, 'clueRows', key);
    const itemSafe = item.safeApply ?? item.safeMode;
    let safeApply = cliSafeApply;
    if (!cliSafeApplyExplicit && itemSafe != null) {
      const normalizedSafe = {
        reveal: 'reveal', digit: 'reveal', digits: 'reveal', clue: 'reveal', number: 'reveal',
        blank: 'blank', '?': 'blank', safe: 'blank',
      }[String(itemSafe).toLowerCase()];
      if (!normalizedSafe) throw new Error(`关卡 ${key} 的 safeApply 无效`);
      safeApply = normalizedSafe;
    }
    return {
      index,
      key,
      id,
      N,
      rows,
      options: normalized.options,
      total: normalized.total,
      rules: activeRuleCodes(normalized.options, normalized.total, normalized.vanilla),
      truth,
      clueRows,
      safeApply,
      source: 'flat',
    };
  });
  return levels;
}

function loadAuthoritativeLevels(manifestPath, cliSafeApply) {
  const LevelLib = require('./scan_levels');
  if (typeof LevelLib.loadManifest !== 'function'
      || typeof LevelLib.createPuzzleHandle !== 'function') {
    throw new Error('scan_levels.js 未导出 loadManifest/createPuzzleHandle，无法消费权威 manifest');
  }
  const dataset = LevelLib.loadManifest(manifestPath);
  if (!dataset || !Array.isArray(dataset.levels)) {
    throw new Error('scan_levels.loadManifest 未返回 levels[]');
  }
  if (!dataset.levels.length) {
    throw new Error('权威 manifest 未包含任何关卡（groups[].puzzles[] 为空）');
  }
  const seen = new Set();
  const levels = dataset.levels.map((entry, index) => {
    if (!entry || typeof entry !== 'object') {
      throw new Error(`权威 manifest 第 ${index} 个 level 描述符无效`);
    }
    const key = entry.key == null ? '' : String(entry.key);
    if (!key) throw new Error(`权威 manifest 第 ${index} 个 level 缺少唯一 key`);
    if (seen.has(key)) throw new Error('权威 manifest 含重复关卡 key：' + key);
    seen.add(key);
    const id = entry.name != null ? String(entry.name)
      : (entry.id != null ? String(entry.id) : key);
    const N = Number.isInteger(entry.size) ? entry.size : entry.N;
    if (!Number.isInteger(N) || N <= 0) throw new Error(`关卡 ${key} 的 N 无效`);
    const total = entry.mines;
    if (!Number.isInteger(total) || total < 0 || total > N * N) {
      throw new Error(`关卡 ${key} 的 mines 无效`);
    }
    const rawRuleCodes = Array.isArray(entry.ruleCodes)
      ? entry.ruleCodes
      : (Array.isArray(entry.rules) ? entry.rules : [entry.rule]);
    const ruleCodes = [];
    for (const raw of rawRuleCodes) {
      const code = String(raw == null ? '' : raw).toUpperCase();
      if (!code) throw new Error(`关卡 ${key} 缺少规则代码`);
      if (!SUPPORTED_RULE_CODES.includes(code)) throw unsupportedRuleError(code);
      if (!ruleCodes.includes(code)) ruleCodes.push(code);
    }
    if (!ruleCodes.length) throw new Error(`关卡 ${key} 缺少规则代码`);
    const metadata = entry.rulesMetadata != null
      ? String(entry.rulesMetadata)
      : String(entry.metadata || '');
    const ruleSpec = { rules: ruleCodes };
    if (/\[@c\]/i.test(metadata)) ruleSpec.coloring = 'checker';
    const normalized = normalizeRuleOptions(ruleSpec, total);
    return {
      index,
      key,
      id,
      name: entry.name != null ? String(entry.name) : id,
      groupId: entry.groupId || null,
      lineNo: entry.lineNo,
      N,
      rows: null,
      options: normalized.options,
      total: normalized.total,
      rules: activeRuleCodes(normalized.options, normalized.total, normalized.vanilla),
      truth: null,
      clueRows: null,
      safeApply: cliSafeApply,
      source: 'dataset',
      dataset,
      puzzleRef: entry,
      handle: null,
      groupRule: ruleCodes.length === 1 ? ruleCodes[0] : ruleCodes.slice(),
    };
  });
  return { dataset, levels };
}

function syncOptionsFromHandle(level, handle) {
  if (!handle) return;
  if (handle.key && handle.key !== level.key) {
    throw new Error(`reader 返回的 key (${handle.key}) 与 manifest key (${level.key}) 不一致`);
  }
  const handleOptions = typeof handle.getOptions === 'function'
    ? handle.getOptions()
    : (handle.options || null);
  if (!handleOptions || typeof handleOptions !== 'object') return;
  const handleRuleCodes = Array.isArray(handle.ruleCodes)
    ? handle.ruleCodes
    : (Array.isArray(handle.rules) ? handle.rules : level.rules);
  const normalized = normalizeRuleOptions({
    rules: handleRuleCodes,
    options: handleOptions,
  }, level.total);
  level.options = normalized.options;
  level.total = normalized.total;
  level.rules = activeRuleCodes(normalized.options, normalized.total, normalized.vanilla);
}

async function loadManifest(manifestPath, cliSafeApply, cliSafeApplyExplicit) {
  const resolved = path.resolve(manifestPath);
  const rawText = await fsp.readFile(resolved, 'utf8');
  let doc;
  try {
    doc = JSON.parse(rawText);
  } catch (error) {
    throw new Error(`manifest 不是合法 JSON：${error.message}`);
  }
  let levels;
  let sourceFormat;
  let dataset = null;
  if (Array.isArray(doc)) {
    levels = loadFlatLevels(doc, cliSafeApply, cliSafeApplyExplicit);
    sourceFormat = 'flat-array';
  } else if (doc && doc.format === '14msv-proof-scan-manifest' && Array.isArray(doc.groups)) {
    const loaded = loadAuthoritativeLevels(resolved, cliSafeApply);
    levels = loaded.levels;
    dataset = loaded.dataset;
    sourceFormat = doc.format;
  } else if (doc && Array.isArray(doc.levels)) {
    levels = loadFlatLevels(doc.levels, cliSafeApply, cliSafeApplyExplicit);
    sourceFormat = 'flat-levels';
  } else {
    throw new Error('无法识别的 manifest 格式：需要权威 14msv-proof-scan-manifest(groups[].puzzles[]) 或临时 flat 数组');
  }
  return {
    path: resolved,
    hash: crypto.createHash('sha256').update(rawText).digest('hex'),
    format: sourceFormat,
    dataset,
    levels,
  };
}

function createLevelState(level) {
  const hasRows = Array.isArray(level.rows);
  return {
    index: level.index,
    id: level.id,
    key: level.key,
    N: level.N,
    rules: level.rules.slice(),
    total: level.total,
    safeApply: level.safeApply,
    status: 'pending',
    rows: hasRows ? level.rows.slice() : null,
    round: 0,
    lastCompleteRound: -1,
    unknownCount: hasRows ? countUnknown(level.rows) : null,
    startedAt: null,
    updatedAt: null,
    finishedAt: null,
    error: null,
    counters: {
      hints: 0,
      proved: 0,
      proofFailed: 0,
      auditFailed: 0,
      pendingAudit: 0,
      fallback: 0,
      applied: 0,
      candidateTotal: 0,
      candidateVerified: 0,
      candidateAccepted: 0,
      candidateAuditFailed: 0,
      candidatePendingAudit: 0,
      gaps: 0,
      gapByKind: {},
      timeouts: 0,
      stalled: 0,
      ihsErrors: 0,
      workerErrors: 0,
      truthErrors: 0,
      applyErrors: 0,
    },
  };
}

function ensureGapKind(counters, kind) {
  counters.gapByKind[kind] = (counters.gapByKind[kind] || 0) + 1;
}

function loadAuditor() {
  try {
    const loaded = require('./scan_proof_audit');
    const fn = typeof loaded === 'function'
      ? loaded
      : (loaded && typeof loaded.auditProof === 'function' ? loaded.auditProof : null);
    if (!fn) {
      return { fn: null, reason: 'scan_proof_audit 未导出 auditProof(input, result)' };
    }
    return { fn, reason: null };
  } catch (error) {
    const missing = error && error.code === 'MODULE_NOT_FOUND' && /scan_proof_audit/.test(String(error.message));
    return {
      fn: null,
      reason: missing ? 'scan_proof_audit 未就绪' : '加载 scan_proof_audit 失败：' + (error.message || String(error)),
    };
  }
}

function normalizeAuditOutcome(raw, loaded, thrown) {
  if (!loaded.fn) {
    return {
      status: 'pending',
      ok: null,
      pending: true,
      available: false,
      reason: loaded.reason || 'scan_proof_audit 未就绪',
    };
  }
  if (thrown) {
    return {
      status: 'pending',
      ok: null,
      pending: true,
      available: true,
      reason: 'auditProof 执行异常：' + (thrown.message || String(thrown)),
      error: thrown.message || String(thrown),
    };
  }
  let ok = null;
  let detail = null;
  let classification = null;
  let needsHumanReview = null;
  let flags = [];
  if (typeof raw === 'boolean') {
    ok = raw;
    detail = raw;
  } else if (raw && typeof raw === 'object') {
    detail = raw;
    if (typeof raw.classification === 'string') classification = raw.classification;
    if (typeof raw.needsHumanReview === 'boolean') needsHumanReview = raw.needsHumanReview;
    if (Array.isArray(raw.flags)) flags = raw.flags.slice();
    if (typeof raw.ok === 'boolean') ok = raw.ok;
    else if (typeof raw.passed === 'boolean') ok = raw.passed;
    else if (typeof raw.valid === 'boolean') ok = raw.valid;
    else if (typeof raw.accepted === 'boolean') ok = raw.accepted;
    else if (typeof raw.result === 'boolean') ok = raw.result;
    const statusText = typeof raw.status === 'string'
      ? raw.status
      : (typeof raw.verdict === 'string' ? raw.verdict : '');
    if (ok == null && statusText) {
      const normalized = statusText.toLowerCase();
      if (['passed', 'pass', 'ok', 'accepted', 'accept', 'approved', 'valid'].includes(normalized)) ok = true;
      else if (['failed', 'fail', 'rejected', 'reject', 'invalid', 'error'].includes(normalized)) ok = false;
    }
  }
  let safeDetail = detail;
  if (detail && typeof detail === 'object') {
    try {
      safeDetail = JSON.parse(JSON.stringify(detail));
    } catch (_) {
      safeDetail = { note: 'audit 返回值无法 JSON 序列化', string: String(detail) };
    }
  }
  const classificationSet = (list) => classification != null && list.includes(classification);
  if (ok == null && classification != null) {
    // scan_proof_audit.js reports a classification rather than an ok flag.
    if (classificationSet(['verified-simple-candidate']) && raw && raw.verified === true) {
      ok = true;
      if (needsHumanReview == null) needsHumanReview = true;
    } else if (classificationSet(['unreviewed', 'needs-review', 'human-review-required']) && raw && raw.verified === true) {
      ok = null;
      if (needsHumanReview == null) needsHumanReview = true;
    } else if (classificationSet([
      'no-proof', 'invalid-proof', 'structural-refutation/cases', 'arithmetic',
      'implication/attention unmet', 'not-simple', 'rejected',
    ]) || (raw && raw.verified === false)) {
      ok = false;
      if (needsHumanReview == null) needsHumanReview = false;
    }
  }
  if (ok === true) {
    return {
      status: 'passed',
      ok: true,
      accepted: true,
      pending: false,
      needsHumanReview: needsHumanReview == null ? true : needsHumanReview,
      classification,
      flags,
      available: true,
      detail: safeDetail,
      reason: raw && (raw.reason || raw.error) || null,
    };
  }
  if (ok === false) {
    return {
      status: 'failed',
      ok: false,
      accepted: false,
      pending: false,
      needsHumanReview: needsHumanReview === true,
      classification,
      flags,
      available: true,
      detail: safeDetail,
      reason: (raw && (raw.reason || raw.error)) || null,
    };
  }
  return {
    status: 'pending',
    ok: null,
    accepted: false,
    pending: true,
    needsHumanReview: needsHumanReview == null ? true : needsHumanReview,
    classification,
    flags,
    available: true,
    detail: safeDetail,
    reason: (raw && (raw.reason || raw.error)) || 'auditProof 未给出明确通过/拒绝结果',
  };
}

async function runAuditor(loaded, input, result) {
  if (!loaded.fn) return normalizeAuditOutcome(null, loaded, null);
  const started = Date.now();
  try {
    const raw = await loaded.fn(input, result);
    const outcome = normalizeAuditOutcome(raw, loaded, null);
    outcome.ms = Date.now() - started;
    return outcome;
  } catch (error) {
    const outcome = normalizeAuditOutcome(null, loaded, error);
    outcome.ms = Date.now() - started;
    return outcome;
  }
}

function candidateAuditPayload(workerResult, candidate) {
  return {
    ok: candidate.verified === true,
    proverOk: candidate.isDefault ? !!(workerResult.proverResult && workerResult.proverResult.ok) : null,
    error: candidate.error || null,
    method: candidate.method || null,
    proof: candidate.proof || null,
    check: candidate.check || null,
    text: candidate.text || null,
    steps: candidate.steps || null,
    isDefault: candidate.isDefault === true,
    candidateIndex: candidate.candidateIndex,
  };
}

function serializeCandidate(candidate, selectedIndex) {
  const certificate = candidate.proof || null;
  const base = certificate ? { ...certificate } : {};
  return {
    ...base,
    ok: candidate.verified === true,
    verified: candidate.verified === true,
    accepted: candidate.accepted === true,
    selected: candidate.candidateIndex === selectedIndex,
    candidateIndex: candidate.candidateIndex,
    isDefault: candidate.isDefault === true,
    method: candidate.method || null,
    mode: certificate && certificate.mode != null ? certificate.mode : null,
    text: candidate.text || null,
    root: certificate ? (certificate.root ?? null) : null,
    selection: certificate ? (certificate.selection ?? null) : null,
    steps: candidate.steps || null,
    check: candidate.check || null,
    renderError: candidate.renderError || null,
    error: candidate.error || null,
    audit: candidate.audit || null,
  };
}

function chooseSelectedCandidate(candidates) {
  return candidates.find(candidate => candidate.verified && candidate.audit && candidate.audit.status === 'passed')
    || candidates.find(candidate => candidate.verified && candidate.audit && candidate.audit.status === 'pending')
    || candidates.find(candidate => candidate.verified && candidate.audit && candidate.audit.status === 'failed')
    || candidates[0]
    || null;
}

function applyTargetToRows(rows, level, target, safeApply) {
  const N = rows.length;
  const r = Math.floor(target.cell / N);
  const c = target.cell % N;
  if (rows[r] == null || rows[r][c] == null) throw new Error('目标格越界');
  if (rows[r][c] !== '.') throw new Error(`目标格 (${r + 1},${c + 1}) 当前不是未知格`);
  const truth = level.truth || null;
  const clueRows = level.clueRows || null;
  const options = level.options || {};
  const handle = level.handle || null;
  let revealedChar;
  let ruleUsed;

  if (handle && typeof handle.revealCell === 'function') {
    // Authoritative dataset handle: validate the hint's mine/safe claim and
    // obtain the game's real revealed character without exposing hidden rows
    // to the prover or serializing truth/clueRows into scan output.
    const kind = target.value === 1 ? 'mine' : 'safe';
    let actual;
    try {
      actual = String(handle.revealCell(target.cell, kind));
    } catch (error) {
      throw new Error(`reader.revealCell(${target.cell}, ${kind}) 核对失败：${error.message || error}`);
    }
    if (target.value === 1) {
      revealedChar = actual || 'F';
      ruleUsed = 'known_mine';
    } else if (safeApply === 'blank') {
      revealedChar = '?';
      ruleUsed = 'mark_blank';
    } else {
      revealedChar = actual;
      if (!revealedChar || revealedChar === 'F' || revealedChar === '.') {
        throw new Error(`reader 在安全目标 (${r + 1},${c + 1}) 返回无效字符：${revealedChar}`);
      }
      const wall = options.wall === true;
      const valid = revealedChar === '?' ||
        (wall ? /^[0-9a-n]$/.test(revealedChar) : /^[0-9A-D]$/.test(revealedChar));
      if (!valid) throw new Error(`reader 在目标 (${r + 1},${c + 1}) 的字符无效：${revealedChar}`);
      ruleUsed = 'reveal_clue';
    }
  } else {
    if (!truth) throw new Error('缺少 truth 或权威 reader，无法核对目标格');
    if (truth[target.cell] !== target.value) {
      throw new Error(`truth 与提示不符：目标 (${r + 1},${c + 1}) 真值 ${truth[target.cell]}，提示值 ${target.value}`);
    }
    if (target.value === 1) {
      revealedChar = 'F';
      ruleUsed = 'known_mine';
    } else if (safeApply === 'blank') {
      revealedChar = '?';
      ruleUsed = 'mark_blank';
    } else {
      if (!clueRows) throw new Error('safe-apply=reveal 需要 manifest 提供 clueRows');
      revealedChar = clueRows[r][c];
      if (revealedChar === 'F') throw new Error(`clueRows 在安全目标 (${r + 1},${c + 1}) 标为 F`);
      if (revealedChar === '.') throw new Error(`clueRows 在目标 (${r + 1},${c + 1}) 没有可翻开的真实内容`);
      const wall = options.wall === true;
      const valid = revealedChar === '?' || (wall ? /^[0-9a-n]$/.test(revealedChar) : /^[0-9A-D]$/.test(revealedChar));
      if (!valid) throw new Error(`clueRows 在目标 (${r + 1},${c + 1}) 的字符无效：${revealedChar}`);
      ruleUsed = 'reveal_clue';
    }
    if (truth[target.cell] === 0 && revealedChar === 'F') {
      throw new Error(`安全目标 (${r + 1},${c + 1}) 被翻成雷`);
    }
  }
  const nextRows = rows.slice();
  const row = nextRows[r];
  nextRows[r] = row.slice(0, c) + revealedChar + row.slice(c + 1);
  return { rows: nextRows, char: revealedChar, ruleUsed };
}

function runWorkerRound(task, timeoutMs, activeChildren) {
  return new Promise((resolve, reject) => {
    const child = fork(WORKER_PATH, [], {
      stdio: ['ignore', 'pipe', 'pipe', 'ipc'],
      env: process.env,
    });
    activeChildren.add(child);
    let settled = false;
    let selected = null;
    let stderr = '';
    let stdout = '';
    child.stdout.on('data', chunk => { stdout = (stdout + chunk.toString()).slice(-4096); });
    child.stderr.on('data', chunk => { stderr = (stderr + chunk.toString()).slice(-4096); });
    const finish = (error, value) => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      activeChildren.delete(child);
      try { child.removeAllListeners(); } catch (_) {}
      if (error) reject(error);
      else resolve(value);
    };
    const timer = setTimeout(() => {
      try { child.kill('SIGKILL'); } catch (_) {}
      if (selected) {
        const message = `证明搜索超时（${timeoutMs} ms）；保留已由 IHS 推出的目标继续标记`;
        finish(null, {
          ...selected, proofTimeout: true, candidates: [], verifiedCandidateCount: 0,
          proverResult: { ok: false, error: message }, defaultProofError: message,
          timing: { ...selected.timing, totalMs: timeoutMs },
        });
        return;
      }
      const error = new Error(`worker 超时（${timeoutMs} ms）`);
      error.code = 'ROUND_TIMEOUT';
      error.stdout = stdout;
      error.stderr = stderr;
      finish(error);
    }, timeoutMs);
    child.on('message', message => {
      if (!message || message.requestId !== task.requestId) return;
      if (message.phase === 'selected') {
        selected = message.result;
        return;
      }
      if (message.ok) {
        try { child.kill('SIGTERM'); } catch (_) {}
        finish(null, message.result);
      } else {
        const error = new Error(message.error || 'worker 返回错误');
        error.code = 'WORKER_ERROR';
        error.stack = message.stack || error.stack;
        error.stdout = stdout;
        error.stderr = stderr;
        try { child.kill('SIGKILL'); } catch (_) {}
        finish(error);
      }
    });
    child.on('error', error => {
      error.code = error.code || 'WORKER_ERROR';
      error.stdout = stdout;
      error.stderr = stderr;
      finish(error);
    });
    child.on('exit', (code, signal) => {
      if (settled) return;
      const error = new Error(`worker 提前退出（code=${code}, signal=${signal}）${stderr ? '：' + stderr.trim() : ''}`);
      error.code = 'WORKER_ERROR';
      error.stdout = stdout;
      error.stderr = stderr;
      finish(error);
    });
    child.send(task);
  });
}

function acquireLock(outDir) {
  const lockPath = path.join(outDir, '.scan.lock');
  try {
    const fd = fs.openSync(lockPath, 'wx');
    fs.writeFileSync(fd, JSON.stringify({ pid: process.pid, startedAt: new Date().toISOString() }) + '\n');
    fs.closeSync(fd);
    return lockPath;
  } catch (error) {
    if (!error || error.code !== 'EEXIST') throw error;
    let holder = null;
    try {
      holder = JSON.parse(fs.readFileSync(lockPath, 'utf8'));
    } catch (_) {}
    if (holder && Number.isInteger(holder.pid) && holder.pid !== process.pid) {
      let alive = false;
      try {
        process.kill(holder.pid, 0);
        alive = true;
      } catch (killError) {
        alive = !!(killError && killError.code === 'EPERM');
      }
      if (alive) {
        throw new Error(`输出目录已有扫描作业在运行（pid=${holder.pid}）：${outDir}`);
      }
    }
    try { fs.unlinkSync(lockPath); } catch (_) {}
    return acquireLock(outDir);
  }
}

function initializeCheckpoint(manifest, args, existing) {
  const base = {
    schemaVersion: 1,
    manifestPath: manifest.path,
    manifestHash: manifest.hash,
    createdAt: existing && existing.createdAt ? existing.createdAt : new Date().toISOString(),
    updatedAt: new Date().toISOString(),
    config: {
      manifest: manifest.path,
      out: path.resolve(args.out),
      rules: args.rules ? [...args.rules] : null,
      sizes: args.sizes ? [...args.sizes] : null,
      limit: args.limit,
      safeApply: args.safeApply,
      roundTimeoutMs: args.roundTimeoutMs,
    },
    levels: existing && existing.levels ? existing.levels : {},
  };
  return base;
}

function filteredLevels(manifest, args) {
  const levels = manifest.levels.filter(level => {
    if (args.sizes && !args.sizes.has(level.N)) return false;
    if (args.rules) {
      const has = level.rules.some(code => args.rules.has(code));
      if (!has) return false;
    }
    return true;
  });
  return args.limit != null ? levels.slice(0, args.limit) : levels;
}

function checkpointSnapshot(checkpoint) {
  const levels = {};
  for (const [key, state] of Object.entries(checkpoint.levels || {})) {
    if (!['complete', 'stalled', 'error'].includes(state.status)) levels[key] = state;
  }
  return { ...checkpoint, levels };
}

async function readProgress(file) {
  const levels = {};
  try {
    const text = await fsp.readFile(file, 'utf8');
    for (const line of text.split('\n')) {
      if (!line.trim()) continue;
      const record = JSON.parse(line);
      const key = record && (record.key || record.id);
      if (key != null) levels[String(key)] = record;
    }
  } catch (error) {
    if (!error || error.code !== 'ENOENT') throw new Error(`读取 ${file} 失败：${error.message}`);
  }
  return levels;
}

function buildSummary(checkpoint, selectedLevels, manifest, args, session) {
  const aggregate = {
    levels: {
      matched: selectedLevels.length,
      complete: 0,
      stalled: 0,
      timeout: 0,
      error: 0,
      pending: 0,
      running: 0,
    },
    hints: {
      total: 0,
      proved: 0,
      proofFailed: 0,
      auditFailed: 0,
      pendingAudit: 0,
      fallback: 0,
      applied: 0,
    },
    candidates: {
      total: 0,
      verified: 0,
      accepted: 0,
      auditFailed: 0,
      pendingAudit: 0,
    },
    gaps: {
      total: 0,
      byKind: {},
      mathematical: 0,
    },
    timeouts: { total: 0, ids: [] },
    stalled: { total: 0, ids: [] },
    pendingAudit: { total: 0, ids: [] },
    humanReadableReview: { pending: 0, ids: [] },
  };
  const levelResults = selectedLevels.map(level => {
    const state = checkpoint.levels[level.key] || createLevelState(level);
    const c = state.counters || createLevelState(level).counters;
    if (aggregate.levels[state.status] != null) aggregate.levels[state.status]++;
    else aggregate.levels.pending++;
    aggregate.hints.total += c.hints || 0;
    aggregate.hints.proved += c.proved || 0;
    aggregate.hints.proofFailed += c.proofFailed || 0;
    aggregate.hints.auditFailed += c.auditFailed || 0;
    aggregate.hints.pendingAudit += c.pendingAudit || 0;
    aggregate.hints.fallback += c.fallback || 0;
    aggregate.hints.applied += c.applied || 0;
    aggregate.candidates.total += c.candidateTotal || 0;
    aggregate.candidates.verified += c.candidateVerified || 0;
    aggregate.candidates.accepted += c.candidateAccepted || 0;
    aggregate.candidates.auditFailed += c.candidateAuditFailed || 0;
    aggregate.candidates.pendingAudit += c.candidatePendingAudit || 0;
    aggregate.gaps.total += c.gaps || 0;
    for (const [kind, count] of Object.entries(c.gapByKind || {})) {
      aggregate.gaps.byKind[kind] = (aggregate.gaps.byKind[kind] || 0) + count;
      if (!['timeout', 'proof_timeout', 'presentation', 'worker_error', 'decode_error'].includes(kind)) aggregate.gaps.mathematical += count;
    }
    if (c.timeouts) {
      aggregate.timeouts.total += c.timeouts;
      aggregate.timeouts.ids.push({ id: level.key, levelId: level.id, count: c.timeouts });
    }
    if (state.status === 'stalled') {
      aggregate.stalled.total++;
      aggregate.stalled.ids.push(level.key);
    }
    if (state.status === 'timeout') {
      aggregate.timeouts.ids.push({
        id: level.key, levelId: level.id, status: 'timeout', round: state.round,
      });
    }
    if (c.pendingAudit) {
      aggregate.pendingAudit.total += c.pendingAudit;
      aggregate.pendingAudit.ids.push({ id: level.key, levelId: level.id, count: c.pendingAudit });
    }
    if ((c.proved || 0) + (c.pendingAudit || 0) > 0) {
      aggregate.humanReadableReview.pending += (c.proved || 0) + (c.pendingAudit || 0);
      aggregate.humanReadableReview.ids.push(level.key);
    }
    return {
      id: level.key,
      levelId: level.id,
      N: level.N,
      rules: level.rules,
      total: level.total,
      status: state.status,
      round: state.round,
      lastCompleteRound: state.lastCompleteRound,
      unknownCount: state.unknownCount,
      error: state.error || null,
      counters: c,
    };
  });
  return {
    schemaVersion: 1,
    manifestPath: manifest.path,
    manifestHash: manifest.hash,
    manifestFormat: manifest.format || null,
    safeApply: args.safeApply,
    config: {
      rules: args.rules ? [...args.rules] : null,
      sizes: args.sizes ? [...args.sizes] : null,
      limit: args.limit,
      safeApply: args.safeApply,
      roundTimeoutMs: args.roundTimeoutMs,
    },
    outDir: path.resolve(args.out),
    startedAt: session.startedAt,
    updatedAt: new Date().toISOString(),
    finishedAt: session.finishedAt || null,
    sessionFinished: session.finished || false,
    levels: aggregate.levels,
    hints: aggregate.hints,
    candidates: aggregate.candidates,
    gaps: aggregate.gaps,
    timeouts: aggregate.timeouts,
    stalled: aggregate.stalled,
    pendingAudit: aggregate.pendingAudit,
    humanReadableReview: aggregate.humanReadableReview,
    levelResults,
  };
}

async function appendJsonl(file, seenSet, key, record) {
  if (seenSet.has(key)) return false;
  await fsp.appendFile(file, JSON.stringify(record) + '\n', 'utf8');
  seenSet.add(key);
  return true;
}

async function main(argv) {
  const args = parseArgs(argv);
  if (args.help) {
    process.stdout.write(HELPTEXT);
    return 0;
  }
  const outDir = path.resolve(args.out);
  await fsp.mkdir(outDir, { recursive: true });
  const checkpointPath = path.join(outDir, 'checkpoint.json');
  const summaryPath = path.join(outDir, 'summary.json');
  const hintsPath = path.join(outDir, 'hints.jsonl');
  const gapsPath = path.join(outDir, 'gaps.jsonl');
  const progressPath = path.join(outDir, 'progress.jsonl');
  const casesDir = path.join(outDir, 'cases');
  await fsp.mkdir(casesDir, { recursive: true });

  let lockPath = null;
  const activeChildren = new Set();
  let checkpoint = null;
  let manifest = null;
  let selectedLevels = [];
  let hintsSeen = { ids: new Set(), keys: new Set() };
  let gapsSeen = { ids: new Set(), keys: new Set() };
  const session = {
    startedAt: new Date().toISOString(),
    finishedAt: null,
    finished: false,
  };
  let stopRequested = false;

  const cleanupSync = () => {
    for (const child of activeChildren) {
      try { child.kill('SIGKILL'); } catch (_) {}
    }
    activeChildren.clear();
    if (lockPath) {
      try { fs.unlinkSync(lockPath); } catch (_) {}
      lockPath = null;
    }
  };
  const onSignal = signal => {
    stopRequested = true;
    cleanupSync();
    process.exitCode = signal === 'SIGINT' ? 130 : 143;
  };
  process.once('SIGINT', () => onSignal('SIGINT'));
  process.once('SIGTERM', () => onSignal('SIGTERM'));

  try {
    lockPath = acquireLock(outDir);
    const existingCheckpoint = args.resume ? await readJsonIfExists(checkpointPath) : null;
    if (existingCheckpoint && existingCheckpoint.config && existingCheckpoint.config.safeApply) {
      const previousSafeApply = existingCheckpoint.config.safeApply;
      if (args.safeApplyExplicit && args.safeApply !== previousSafeApply) {
        throw new Error(`--safe-apply=${args.safeApply} 与 checkpoint 的 ${previousSafeApply} 不一致；请换新 --out，避免混合两种模式`);
      }
      args.safeApply = previousSafeApply;
    }
    manifest = await loadManifest(args.manifest, args.safeApply, args.safeApplyExplicit);
    for (const level of manifest.levels) level.safeApply = args.safeApply;
    selectedLevels = filteredLevels(manifest, args);
    if (!args.resume) {
      const artifacts = [checkpointPath, progressPath, hintsPath, gapsPath, summaryPath];
      for (const file of artifacts) {
        if (fs.existsSync(file)) {
          throw new Error(`输出目录已有扫描产物（${path.basename(file)}）；继续请加 --resume，或换 --out`);
        }
      }
    }
    if (existingCheckpoint) {
      if (existingCheckpoint.schemaVersion !== 1) throw new Error('checkpoint schemaVersion 不支持');
      if (existingCheckpoint.manifestHash && existingCheckpoint.manifestHash !== manifest.hash) {
        throw new Error('manifest 与 checkpoint 不一致，不能直接 resume；请换 --out');
      }
      const progressLevels = await readProgress(progressPath);
      checkpoint = {
        ...existingCheckpoint,
        levels: { ...(existingCheckpoint.levels || {}), ...progressLevels },
        config: {
          ...(existingCheckpoint.config || {}),
          out: outDir,
          safeApply: args.safeApply,
          roundTimeoutMs: args.roundTimeoutMs,
        },
      };
      hintsSeen = await readJsonlIds(hintsPath);
      gapsSeen = await readJsonlIds(gapsPath);
    } else {
      checkpoint = initializeCheckpoint(manifest, args, null);
      if (args.resume) checkpoint.levels = await readProgress(progressPath);
    }
    for (const file of [hintsPath, gapsPath, progressPath]) {
      if (!fs.existsSync(file)) await fsp.writeFile(file, '', 'utf8');
    }
    const progressKeys = new Set();
    {
      const existingProgress = await readProgress(progressPath);
      for (const key of Object.keys(existingProgress)) progressKeys.add(key);
    }
    for (const [key, state] of Object.entries(checkpoint.levels)) {
      if (!state.counters) {
        const fallback = createLevelState({
          index: state.index ?? 0, id: state.id, key, N: state.N,
          rules: state.rules || [], total: state.total, safeApply: args.safeApply,
          rows: null,
        });
        state.counters = fallback.counters;
      }
      if (!state.safeApply) state.safeApply = args.safeApply;
      if (['complete', 'stalled', 'error'].includes(state.status) && !progressKeys.has(key)) {
        await fsp.appendFile(progressPath, JSON.stringify({ ...state, rows: null }) + '\n', 'utf8');
        progressKeys.add(key);
      }
    }
    await atomicWriteJson(checkpointPath, checkpointSnapshot(checkpoint));

    const auditor = loadAuditor();
    let requestSeq = 0;

    const persistState = async () => {
      checkpoint.updatedAt = new Date().toISOString();
      await atomicWriteJson(checkpointPath, checkpointSnapshot(checkpoint));
    };
    const markTerminal = async (level, state) => {
      if (progressKeys.has(level.key)) return;
      await fsp.appendFile(progressPath, JSON.stringify({ ...state, rows: null }) + '\n', 'utf8');
      progressKeys.add(level.key);
    };

    const recordGap = async (level, state, round, kind, payload, seenKey) => {
      const id = `${level.key}@r${round}`;
      const gap = {
        schemaVersion: 1,
        id,
        levelKey: level.key,
        levelId: level.id,
        round,
        step: round,
        kind,
        N: level.N,
        rules: level.rules,
        total: level.total,
        safeApply: level.safeApply,
        createdAt: new Date().toISOString(),
        ...payload,
      };
      const appended = await appendJsonl(gapsPath, gapsSeen.keys, seenKey || `${id}|${kind}`, gap);
      if (appended) {
        state.counters.gaps = (state.counters.gaps || 0) + 1;
        ensureGapKind(state.counters, kind);
        if (kind === 'timeout') state.counters.timeouts = (state.counters.timeouts || 0) + 1;
        if (kind === 'stalled') state.counters.stalled = (state.counters.stalled || 0) + 1;
        if (kind === 'ihs_error') state.counters.ihsErrors = (state.counters.ihsErrors || 0) + 1;
        if (kind === 'worker_error') state.counters.workerErrors = (state.counters.workerErrors || 0) + 1;
        if (kind === 'truth') state.counters.truthErrors = (state.counters.truthErrors || 0) + 1;
        if (kind === 'apply') state.counters.applyErrors = (state.counters.applyErrors || 0) + 1;
      }
      return gap;
    };

    const writeCase = async (level, round, cell, gap, hintRecord) => {
      const file = path.join(casesDir, `${safeFileStem(level.key)}-r${round}-c${cell}.json`);
      await atomicWriteJson(file, {
        schemaVersion: 1,
        replayInput: hintRecord && hintRecord.proverInput ? hintRecord.proverInput : null,
        gap,
        hint: hintRecord || null,
      });
      return file;
    };

    for (const level of selectedLevels) {
      if (stopRequested) break;
      const state = checkpoint.levels[level.key] || (checkpoint.levels[level.key] = createLevelState(level));
      if (['complete', 'stalled', 'error'].includes(state.status)) continue;
      if (!state.startedAt) state.startedAt = new Date().toISOString();
      state.status = 'running';
      state.error = null;
      state.finishedAt = null;
      state.updatedAt = new Date().toISOString();
      try {
        if (level.source === 'dataset' && !level.handle) {
          const LevelLib = require('./scan_levels');
          level.handle = LevelLib.createPuzzleHandle(level.puzzleRef);
          syncOptionsFromHandle(level, level.handle);
          state.rules = level.rules.slice();
          state.total = level.total;
        }
        if (!Array.isArray(state.rows)) {
          if (level.handle && typeof level.handle.getInitialRows === 'function') {
            state.rows = level.handle.getInitialRows().slice();
          } else if (level.handle && Array.isArray(level.handle.initialRows)) {
            state.rows = level.handle.initialRows.slice();
          } else if (Array.isArray(level.rows)) {
            state.rows = level.rows.slice();
          } else {
            throw new Error('没有可用的分关初始盘面');
          }
          state.unknownCount = countUnknown(state.rows);
        }
      } catch (error) {
        const message = error && error.message ? error.message : String(error);
        state.status = 'error';
        state.error = '题目 reader 初始化失败：' + message;
        state.updatedAt = new Date().toISOString();
        await recordGap(level, state, state.round, 'decode_error', {
          rows: state.rows || null,
          error: state.error,
          mathematicalGap: false,
        });
        await markTerminal(level, state);
        await persistState();
        console.log(`[decode_error] ${level.id}: ${message}`);
        continue;
      }
      await persistState();

      while (!stopRequested) {
        state.rows = state.rows.slice();
        state.unknownCount = countUnknown(state.rows);
        if (state.unknownCount === 0) {
          state.status = 'complete';
          state.error = null;
          state.finishedAt = new Date().toISOString();
          state.updatedAt = state.finishedAt;
          await markTerminal(level, state);
          await persistState();
          console.log(`[complete] ${level.id} rounds=${state.round}`);
          break;
        }
        if (state.round > level.N * level.N + 5) {
          state.status = 'error';
          state.error = '轮数超过未知格上限，停止以避免循环';
          state.finishedAt = new Date().toISOString();
          await recordGap(level, state, state.round, 'worker_error', {
            rows: state.rows,
            unknown: state.unknownCount,
            error: state.error,
          });
          await markTerminal(level, state);
          await persistState();
          break;
        }

        const round = state.round;
        const task = {
          requestId: ++requestSeq,
          N: level.N,
          rows: state.rows.slice(),
          options: { ...level.options },
          total: level.total,
        };
        let workerResult;
        try {
          workerResult = await runWorkerRound(task, args.roundTimeoutMs, activeChildren);
        } catch (error) {
          if (error.code === 'ROUND_TIMEOUT') {
            state.status = 'timeout';
            state.error = error.message;
            state.updatedAt = new Date().toISOString();
            await recordGap(level, state, round, 'timeout', {
              rows: state.rows,
              unknown: state.unknownCount,
              mathematicalGap: false,
              timeoutMs: args.roundTimeoutMs,
              workerStdout: error.stdout || '',
              workerStderr: error.stderr || '',
              error: error.message,
            });
            await persistState();
            console.log(`[timeout] ${level.id} round=${round} (${args.roundTimeoutMs}ms)`);
          } else {
            state.status = 'error';
            state.error = error.message;
            state.updatedAt = new Date().toISOString();
            await recordGap(level, state, round, 'worker_error', {
              rows: state.rows,
              unknown: state.unknownCount,
              mathematicalGap: false,
              workerCode: error.code || null,
              workerStdout: error.stdout || '',
              workerStderr: error.stderr || '',
              error: error.message,
            });
            await markTerminal(level, state);
            await persistState();
            console.log(`[worker_error] ${level.id} round=${round}: ${error.message}`);
          }
          break;
        }
        if (stopRequested) break;

        if (workerResult.kind === 'ihs_error') {
          state.status = 'error';
          state.error = `IHS 失败：${workerResult.error}`;
          state.updatedAt = new Date().toISOString();
          await recordGap(level, state, round, 'ihs_error', {
            rows: state.rows,
            unknown: state.unknownCount,
            error: workerResult.error,
            stats: workerResult.stats || null,
            timing: workerResult.timing || null,
          });
          await markTerminal(level, state);
          await persistState();
          console.log(`[ihs_error] ${level.id} round=${round}: ${workerResult.error}`);
          break;
        }

        if (workerResult.kind === 'no_hint') {
          if (workerResult.unknown === 0) {
            state.status = 'complete';
            state.error = null;
            state.unknownCount = 0;
            state.finishedAt = new Date().toISOString();
            state.updatedAt = state.finishedAt;
            await markTerminal(level, state);
            await persistState();
            console.log(`[complete] ${level.id} rounds=${state.round}`);
          } else {
            state.status = 'stalled';
            state.error = `当前局部盘面无 #1 提示，仍有 ${workerResult.unknown} 个未知格`;
            state.updatedAt = new Date().toISOString();
            await recordGap(level, state, round, 'stalled', {
              rows: state.rows,
              unknown: workerResult.unknown,
              mathematicalGap: true,
              foundHintCount: workerResult.foundHintCount,
              unfoundCount: workerResult.unfoundCount,
              backboneCount: workerResult.backboneCount,
              stats: workerResult.stats || null,
              timing: workerResult.timing || null,
              error: state.error,
            });
            await markTerminal(level, state);
            await persistState();
            console.log(`[stalled] ${level.id} round=${round} unknown=${workerResult.unknown}`);
          }
          break;
        }

        if (workerResult.kind !== 'hint') {
          state.status = 'error';
          state.error = `worker 返回未知结果类型：${workerResult.kind}`;
          state.updatedAt = new Date().toISOString();
          await recordGap(level, state, round, 'worker_error', {
            rows: state.rows,
            unknown: state.unknownCount,
            error: state.error,
          });
          await markTerminal(level, state);
          await persistState();
          break;
        }

        const rawCandidates = Array.isArray(workerResult.candidates) && workerResult.candidates.length
          ? workerResult.candidates
          : [{
            candidateIndex: 0,
            isDefault: true,
            method: workerResult.proverResult && workerResult.proverResult.method || null,
            proof: null,
            check: null,
            text: null,
            steps: null,
            renderError: null,
            error: workerResult.defaultProofError || 'Prover 未返回证明',
            verified: false,
          }];
        const candidates = rawCandidates.map(candidate => ({
          ...candidate,
          candidateIndex: candidate.candidateIndex ?? candidate.index ?? 0,
          verified: !!(candidate.check && candidate.check.ok),
          accepted: false,
          audit: null,
        }));

        // Audit every candidate after its own public replay. An unchecked
        // alternative can never be counted as accepted.
        for (const candidate of candidates) {
          const auditPayload = candidateAuditPayload(workerResult, candidate);
          candidate.audit = await runAuditor(auditor, workerResult.proofInput, auditPayload);
          candidate.accepted = candidate.verified && candidate.audit.status === 'passed';
        }
        const auditMs = candidates.reduce((sum, candidate) => sum + ((candidate.audit && candidate.audit.ms) || 0), 0);

        const acceptedCandidates = candidates.filter(candidate => candidate.accepted);
        const pendingCandidates = candidates.filter(candidate => candidate.verified && candidate.audit.status === 'pending');
        const auditFailedCandidates = candidates.filter(candidate => candidate.verified && candidate.audit.status === 'failed');
        const verifiedCandidates = candidates.filter(candidate => candidate.verified);
        const selected = chooseSelectedCandidate(candidates);
        const selectedIndex = selected ? selected.candidateIndex : -1;
        const target = workerResult.target;
        const baseId = `${level.key}@r${round}`;
        const createdAt = new Date().toISOString();
        let proofStatus;
        let roundError = null;
        if (workerResult.proofTimeout) {
          proofStatus = 'proof_timeout';
          roundError = workerResult.defaultProofError;
        } else if (acceptedCandidates.length) {
          proofStatus = 'proved';
        } else if (pendingCandidates.length) {
          proofStatus = 'pending_audit';
        } else if (auditFailedCandidates.length) {
          proofStatus = 'audit_failed';
          roundError = (selected && (selected.audit.reason || selected.error))
            || '公开回放通过的候选均被严格审计拒绝';
        } else {
          proofStatus = 'proof_failed';
          roundError = workerResult.defaultProofError
            || (selected && (selected.error || (selected.check && selected.check.errors.join('；'))))
            || '没有任何候选证明通过公开回放';
        }

        const serializedCandidates = candidates.map(candidate => serializeCandidate(candidate, selectedIndex));
        const selectedProof = selected ? serializeCandidate(selected, selectedIndex) : {
          ok: false,
          verified: false,
          accepted: false,
          selected: true,
          candidateIndex: -1,
          isDefault: false,
          method: null,
          mode: null,
          text: null,
          root: null,
          selection: null,
          steps: null,
          check: null,
          error: roundError,
          audit: null,
        };

        const hintRecord = {
          schemaVersion: 1,
          id: baseId,
          levelKey: level.key,
          levelId: level.id,
          round,
          step: round,
          N: level.N,
          ruleOptions: { ...level.options },
          rules: level.rules,
          total: level.total,
          safeApply: level.safeApply,
          rows: workerResult.rows,
          target,
          evidence: workerResult.evidence,
          evidenceIndices: workerResult.evidenceIndices,
          fallback: workerResult.fallback === true,
          hint: {
            cost: workerResult.cost,
            fallback: workerResult.fallback === true,
            count: workerResult.hintCount,
            foundHintCount: workerResult.foundHintCount,
            unfoundCount: workerResult.unfoundCount,
            backboneCount: workerResult.backboneCount,
          },
          proofStatus,
          accepted: acceptedCandidates.length > 0,
          pendingAudit: proofStatus === 'pending_audit',
          humanReadableReview: proofStatus === 'proved' || proofStatus === 'pending_audit' ? 'pending' : null,
          proof: selectedProof,
          proofCandidates: serializedCandidates,
          check: selected ? selected.check : null,
          steps: selected ? selected.steps : null,
          audit: selected ? selected.audit : null,
          error: roundError,
          proverInput: workerResult.proofInput,
          proverResult: workerResult.proverResult,
          timing: {
            ...workerResult.timing,
            auditMs,
            ms: (workerResult.timing && workerResult.timing.totalMs != null
              ? workerResult.timing.totalMs
              : workerResult.timing && workerResult.timing.ihsMs || 0) + auditMs,
          },
          elapsedMs: (workerResult.timing && workerResult.timing.totalMs != null
            ? workerResult.timing.totalMs
            : workerResult.timing && workerResult.timing.ihsMs || 0) + auditMs,
          createdAt,
        };

        const counters = state.counters;
        counters.hints = (counters.hints || 0) + 1;
        counters.candidateTotal += candidates.length;
        counters.candidateVerified += verifiedCandidates.length;
        counters.candidateAccepted += acceptedCandidates.length;
        counters.candidateAuditFailed += auditFailedCandidates.length;
        counters.candidatePendingAudit += pendingCandidates.length;
        if (workerResult.fallback === true) counters.fallback++;
        if (proofStatus === 'proved') counters.proved++;
        else if (proofStatus === 'pending_audit') counters.pendingAudit++;
        else if (proofStatus === 'audit_failed') counters.auditFailed++;
        else if (proofStatus === 'proof_timeout') counters.timeouts++;
        else counters.proofFailed++;

        const issues = [];
        if (proofStatus === 'proof_timeout') {
          issues.push({ kind: 'proof_timeout', error: roundError });
        } else if (proofStatus === 'proof_failed') {
          issues.push({ kind: 'proof', error: roundError });
        } else if (proofStatus === 'audit_failed') {
          const presentation = selected && selected.audit && selected.audit.detail &&
            selected.audit.detail.gapCategory === 'presentation';
          issues.push({ kind: presentation ? 'presentation' : 'audit', error: roundError });
        }

        const truthKnown = Array.isArray(level.truth);
        const truthMatched = truthKnown && level.truth[target.cell] === target.value;
        hintRecord.truthVerified = truthKnown ? truthMatched : false;
        let applyResult = null;
        if (truthKnown && !truthMatched) {
          const error = `hint 与 truth 不符：target=${target.cell} hint=${target.value} truth=${level.truth[target.cell]}`;
          issues.push({ kind: 'truth', error });
          if (!roundError) roundError = error;
        } else {
          try {
            applyResult = applyTargetToRows(
              workerResult.rows,
              level,
              target,
              level.safeApply,
            );
            hintRecord.truthVerified = true;
          } catch (error) {
            const message = error && error.message ? error.message : String(error);
            issues.push({ kind: 'apply', error: message });
            if (!roundError) roundError = message;
          }
        }

        if (issues.length) {
          // Prefer a data/apply failure as the primary issue if both types occur.
          const priority = ['truth', 'apply', 'proof_timeout', 'proof', 'presentation', 'audit'];
          const primary = priority.find(kind => issues.some(issue => issue.kind === kind)) || issues[0].kind;
          const primaryIssue = issues.find(issue => issue.kind === primary) || issues[0];
          hintRecord.error = hintRecord.error || primaryIssue.error;
          hintRecord.status = primary;
          hintRecord.issues = issues;
        } else if (proofStatus === 'proved') {
          hintRecord.status = 'proved';
        } else {
          hintRecord.status = proofStatus;
        }

        if (applyResult) {
          hintRecord.apply = {
            cell: target.cell,
            value: target.value,
            char: applyResult.char,
            rule: applyResult.ruleUsed,
            mode: level.safeApply,
            truthVerified: true,
            rowsAfter: applyResult.rows,
          };
        }

        await appendJsonl(hintsPath, hintsSeen.ids, String(baseId), hintRecord);

        if (issues.length) {
          const priority = ['truth', 'apply', 'proof_timeout', 'proof', 'presentation', 'audit'];
          const primary = priority.find(kind => issues.some(issue => issue.kind === kind)) || issues[0].kind;
          const gapPayload = {
            rows: workerResult.rows,
            target,
            evidence: workerResult.evidence,
            evidenceIndices: workerResult.evidenceIndices,
            fallback: workerResult.fallback === true,
            proofStatus,
            check: selected ? selected.check : null,
            audit: selected ? selected.audit : null,
            issues,
            mathematicalGap: !['timeout', 'proof_timeout', 'presentation', 'worker_error'].includes(primary),
            error: issues.find(issue => issue.kind === primary).error || roundError,
            timing: hintRecord.timing,
            createdAt,
          };
          const gap = await recordGap(level, state, round, primary, gapPayload, `${baseId}|${primary}`);
          const caseFile = await writeCase(level, round, target.cell, gap, hintRecord);
          gap.caseFile = path.relative(outDir, caseFile);
          console.log(`[${primary}] ${baseId} target=${target.cell} ${issues.map(i => i.kind).join('+')}`);
        } else if (proofStatus === 'proved') {
          console.log(`[proved] ${baseId} target=${target.cell}=${target.value} candidate=${selectedIndex} human_review=pending`);
        } else {
          console.log(`[pending_audit] ${baseId} target=${target.cell}=${target.value} candidate=${selectedIndex}`);
        }

        if (issues.some(issue => issue.kind === 'truth' || issue.kind === 'apply')) {
          state.status = 'error';
          state.error = issues.find(issue => issue.kind === 'truth' || issue.kind === 'apply').error;
          state.updatedAt = new Date().toISOString();
          await markTerminal(level, state);
          await persistState();
          break;
        }

        if (applyResult) {
          state.rows = applyResult.rows;
          state.round = round + 1;
          state.lastCompleteRound = round;
          state.unknownCount = countUnknown(state.rows);
          state.counters.applied = (state.counters.applied || 0) + 1;
          state.updatedAt = new Date().toISOString();
        }
        await persistState();
      }
    }

    checkpoint.updatedAt = new Date().toISOString();
    session.finishedAt = new Date().toISOString();
    session.finished = true;
    await atomicWriteJson(checkpointPath, checkpointSnapshot(checkpoint));
    const summary = buildSummary(checkpoint, selectedLevels, manifest, args, session);
    await atomicWriteJson(summaryPath, summary);
    console.log(JSON.stringify({
      outDir,
      summary: summaryPath,
      checkpoint: checkpointPath,
      hints: hintsPath,
      gaps: gapsPath,
      levels: summary.levels,
      hintsSummary: summary.hints,
      gapsSummary: summary.gaps,
      timeouts: summary.timeouts,
      pendingAudit: summary.pendingAudit,
    }, null, 2));
    return 0;
  } finally {
    cleanupSync();
  }
}

if (require.main === module) {
  main(process.argv.slice(2)).then(code => {
    if (Number.isInteger(code) && code !== 0) process.exitCode = code;
  }).catch(error => {
    console.error('扫描失败：' + (error && error.message ? error.message : String(error)));
    if (process.env.SCAN_DEBUG && error && error.stack) console.error(error.stack);
    process.exitCode = 1;
  });
}

module.exports = {
  parseArgs,
  loadManifest,
  normalizeRuleOptions,
  activeRuleCodes,
  applyTargetToRows,
  buildSummary,
  loadAuditor,
  normalizeAuditOutcome,
  chooseSelectedCandidate,
};
