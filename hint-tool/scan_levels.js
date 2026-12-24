'use strict';

/*
 * Puzzle database parsing, authoritative "no exclamation mark" (normal tier)
 * selection, and puzzle handles that keep hidden clue cells private.
 *
 * Evidence for the selection rules (Minesweeper Variants.dll, SHA-256
 * 414d459c...):
 *   MenuInitializer.InitializeMenu  (0x06000072) builds the three difficulty
 *     groups with suffixes "", "!", "!!". The normal group uses
 *     MIN_COMPLEXITY / MAX_COMPLEXITY / WEIGHT_COMPLEXITY /
 *     MAX_COMPLEXITY_STEPS. Right-column rule sets call GetPuzzles with
 *     includeVanilla=true; left-column rule sets call it with false.
 *   PuzzleDatabase.GetPuzzles       (0x060001b0) filters and ranks the puzzles.
 *   PuzzleData..ctor                (0x060001ac) parses the optional "V;"
 *     prefix (strips two chars) and parses comma/x pairs as (cost, count).
 *   PuzzleDatabase..cctor           (0x060001ad) skips "!!CLEARED", splits a
 *     row by tab, and constructs PuzzleData from the three columns.
 *
 * The file all_puzzles_dedup.txt is read-only input. This module never writes
 * to the game data directory except for the explicit manifest output path
 * passed by the caller.
 */

const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');

const DEFAULT_DATA_PATH = '/home/cgf/文档/GitHub/14msv-proof-scan-data/all_puzzles_dedup.txt';
const DEFAULT_MANIFEST_PATH = '/home/cgf/文档/GitHub/14msv-proof-scan-data/scan_manifest.json';

// Threshold arrays as materialized in MenuInitializer..cctor (0x06000073).
// Only indices 5..8 (board sizes 5..8) are used by the normal tier.
const TIER_ARRAYS = Object.freeze({
  normal: Object.freeze({
    suffix: '',
    minComplexity: Object.freeze([0, 0, 0, 0, 0, 2, 2, 3, 3]),
    maxComplexity: Object.freeze([0, 0, 0, 0, 0, 2, 3, 3, 3]),
    weightComplexity: Object.freeze([0, 0, 0, 0, 0, 2, 2, 3, 3]),
    maxComplexitySteps: Object.freeze([0, 0, 0, 0, 0, 999, 2, 4, 999]),
  }),
  hard: Object.freeze({
    suffix: '!',
    minComplexity: Object.freeze([0, 0, 0, 0, 0, 4, 4, 4, 4]),
    maxComplexity: Object.freeze([0, 0, 0, 0, 0, 4, 4, 4, 5]),
    weightComplexity: Object.freeze([0, 0, 0, 0, 0, 4, 4, 4, 4]),
    maxComplexitySteps: Object.freeze([0, 0, 0, 0, 0, 2, 3, 5, 2]),
  }),
  nightmare: Object.freeze({
    suffix: '!!',
    minComplexity: Object.freeze([0, 0, 0, 0, 0, 5, 5, 6, 6]),
    maxComplexity: Object.freeze([0, 0, 0, 0, 0, 20, 20, 20, 20]),
    weightComplexity: Object.freeze([0, 0, 0, 0, 0, 15, 15, 15, 15]),
    maxComplexitySteps: Object.freeze([0, 0, 0, 0, 0, 999, 999, 999, 999]),
  }),
});

// MenuInitializer..cctor: RIGHT_SETS and LEFT_SETS. The game appends "[@c]"
// to M, N, and #. Left-column base sets start at LEFT_SETS[1] (V is omitted).
const BASE_MENU_SETS = Object.freeze([
  Object.freeze({symbol: 'V', rules: '[V]', side: 'right', includeVanilla: true}),
  Object.freeze({symbol: 'M', rules: '[M][@c]', side: 'right', includeVanilla: true}),
  Object.freeze({symbol: 'L', rules: '[L]', side: 'right', includeVanilla: true}),
  Object.freeze({symbol: 'W', rules: '[W]', side: 'right', includeVanilla: true}),
  Object.freeze({symbol: 'N', rules: '[N][@c]', side: 'right', includeVanilla: true}),
  Object.freeze({symbol: 'X', rules: '[X]', side: 'right', includeVanilla: true}),
  Object.freeze({symbol: 'P', rules: '[P]', side: 'right', includeVanilla: true}),
  Object.freeze({symbol: 'E', rules: '[E]', side: 'right', includeVanilla: true}),
  Object.freeze({symbol: '#', rules: '[#][@c]', side: 'right', includeVanilla: true, shiftedIndex: true}),
  Object.freeze({symbol: 'Q', rules: '[Q]', side: 'left', includeVanilla: false}),
  Object.freeze({symbol: 'C', rules: '[C]', side: 'left', includeVanilla: false}),
  Object.freeze({symbol: 'T', rules: '[T]', side: 'left', includeVanilla: false}),
  Object.freeze({symbol: 'O', rules: '[O]', side: 'left', includeVanilla: false}),
  Object.freeze({symbol: 'D', rules: '[D]', side: 'left', includeVanilla: false}),
  Object.freeze({symbol: 'S', rules: '[S]', side: 'left', includeVanilla: false}),
  Object.freeze({symbol: 'B', rules: '[B]', side: 'left', includeVanilla: false}),
]);

// MenuInitializer.AddAppendix: EXTRA_SETS. These are present in the data file
// but are outside the production-supported single-letter rule set. AddAppendix
// only creates normal and hard entries for them (no nightmare tier).
const EXTRA_SINGLE_SETS = Object.freeze([
  Object.freeze({symbol: "X'", rules: "[X']", includeVanilla: true}),
  Object.freeze({symbol: 'K', rules: '[K]', includeVanilla: true}),
  Object.freeze({symbol: "W'", rules: "[W']", includeVanilla: true}),
  Object.freeze({symbol: "T'", rules: "[T']", includeVanilla: false}),
  Object.freeze({symbol: "D'", rules: "[D']", includeVanilla: false}),
  Object.freeze({symbol: 'A', rules: '[A]', includeVanilla: false}),
  Object.freeze({symbol: 'H', rules: '[H]', includeVanilla: false}),
  Object.freeze({symbol: "E'", rules: "[E']", includeVanilla: true}),
  Object.freeze({symbol: "#'", rules: "[#'][@c]", includeVanilla: true}),
]);

// The production scanner currently scans these rule groups. S is reserved
// separately because it only exists as an isolated snake_proof.js module and
// is not wired into the existing production solver entry points.
const SCAN_RULES = Object.freeze(['V', 'C', 'D', 'Q', 'O', 'T', 'W', 'L', 'M', 'N', 'X']);
const RESERVED_RULES = Object.freeze({
  S: Object.freeze({
    status: 'module-only-not-integrated',
    reason: 'S has snake_proof.js and tests only; ihs/engine/proof_search/proof_certificate/index have no snake integration.',
  }),
});

// Ordinary clue letters (f hidden mine, q hidden blank, o hidden clue number,
// O initially revealed number clue, Q initially revealed blank). Rules W, L,
// M, N, X use additional clue letters/readings and are delegated to
// game_clue_decoder.js.
const ORDINARY_RULES = new Set(['V', 'C', 'D', 'Q', 'O', 'T', 'S']);
const SPECIAL_RULES = new Set(['W', 'L', 'M', 'N', 'X']);
const ORDINARY_CHARS = /^[fqoOQ]+$/;

const ZERO_BASED_LINE = Symbol('lineNo');
const RAW_RECORD = Symbol('scanLevels.rawRecord');
const DATASET_API = Symbol('scanLevels.datasetApi');

const METADATA_RULE_CODES = Object.freeze({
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

function parsePuzzleLine(line, lineNo) {
  const cols = line.split('\t');
  if (cols.length !== 3) throw new Error(`line ${lineNo}: expected 3 tab columns, got ${cols.length}`);
  const [name, content, rawSummary] = cols;
  const dash = name.split('-');
  if (dash.length < 3) throw new Error(`line ${lineNo}: bad name ${name}`);
  const metaSize = dash[0];
  if (metaSize.length < 3) throw new Error(`line ${lineNo}: bad meta/size ${metaSize}`);
  const sizeX = metaSize.charCodeAt(metaSize.length - 3) - 48;
  const sizeY = metaSize.charCodeAt(metaSize.length - 1) - 48;
  if (!Number.isInteger(sizeX) || !Number.isInteger(sizeY) || sizeX !== sizeY) {
    throw new Error(`line ${lineNo}: only square boards supported, got ${sizeX}x${sizeY}`);
  }
  const size = sizeX;
  if (content.length !== size * size) {
    throw new Error(`line ${lineNo}: content length ${content.length} != ${size * size}`);
  }
  const metadata = metaSize.slice(0, metaSize.length - 3);
  const mineCount = Number.parseInt(dash[1], 10);
  if (!Number.isInteger(mineCount)) throw new Error(`line ${lineNo}: bad mine count`);
  const id = dash[dash.length - 1];
  const demo = name.endsWith('D');

  let summary = rawSummary;
  let vanillaFlag = false;
  if (summary.length > 0 && summary[0] === 'V') {
    vanillaFlag = true;
    summary = summary.slice(2);
  }
  const solutionSummary = summary.length === 0
    ? []
    : summary.split(',').map(part => {
        const bits = part.split('x');
        if (bits.length !== 2) throw new Error(`line ${lineNo}: bad summary term ${part}`);
        const cost = Number.parseInt(bits[0], 10);
        const count = Number.parseInt(bits[1], 10);
        if (!Number.isInteger(cost) || !Number.isInteger(count)) {
          throw new Error(`line ${lineNo}: bad summary term ${part}`);
        }
        return Object.freeze([cost, count]);
      });

  return Object.freeze({
    lineNo,
    name,
    id,
    metadata,
    size,
    mineCount,
    demo,
    vanillaFlag,
    content,
    solutionSummary: Object.freeze(solutionSummary),
    ruleSymbol: metadata.startsWith('[') && metadata.includes(']')
      ? metadata.slice(1, metadata.indexOf(']'))
      : metadata,
    [ZERO_BASED_LINE]: lineNo,
  });
}

function parseText(text) {
  const lines = text.split('\n');
  const records = [];
  const bySet = new Map();
  let clearedHeader = false;
  for (let lineNo = 0; lineNo < lines.length; lineNo++) {
    const line = lines[lineNo];
    if (line === '') continue;
    if (lineNo === 0 && line === '!!CLEARED') {
      clearedHeader = true;
      continue;
    }
    if (line === '!!CLEARED') continue;
    const rec = parsePuzzleLine(line, lineNo);
    records.push(rec);
    const key = `${rec.metadata}-${rec.size}x${rec.size}`;
    if (!bySet.has(key)) bySet.set(key, []);
    bySet.get(key).push(rec);
  }
  return {records, bySet, clearedHeader, lineCount: lines.length};
}

/*
 * Exact port of PuzzleDatabase.GetPuzzles (0x060001b0).
 *
 * IL conditions, in order:
 *   - p.Demo == demo
 *   - if (!includeVanilla && p.VanillaFlag) skip
 *   - every summary (cost,count): |cost| <= maxComplexity
 *   - when |cost| == maxComplexity, accumulated count <= maxComplexitySteps
 *   - at least one cost >= minComplexity (signed comparison)
 *   - weighted positive sum > weighted negative sum (modeFlag 0) or
 *     weighted positive sum * 10 > weighted negative sum (modeFlag 1)
 *   - order by score descending (stable), take maxResults
 */
function selectWithGetPuzzles(records, params) {
  const {
    maxResults = 100,
    minComplexity,
    maxComplexity,
    weightComplexity,
    maxComplexitySteps,
    includeVanilla,
    modeFlag = 0,
    demo = false,
  } = params;
  const cap = Math.pow(10, weightComplexity);
  const candidates = [];
  records.forEach((rec, inputOrder) => {
    if (rec.demo !== demo) return;
    if (!includeVanilla && rec.vanillaFlag) return;
    let valid = true;
    let atMaxCount = 0;
    let posWeight = 0;
    let negWeight = 0;
    let score = 0;
    let meetsMin = false;
    for (const [cost, count] of rec.solutionSummary) {
      if (cost > maxComplexity || cost < -maxComplexity) {
        valid = false;
        break;
      }
      if (cost === maxComplexity || cost === -maxComplexity) {
        atMaxCount += count;
        if (atMaxCount > maxComplexitySteps) {
          valid = false;
          break;
        }
      }
      if (cost >= minComplexity) meetsMin = true;
      if (cost > 0) {
        const weight = Math.pow(10, cost === 1 ? 0 : cost);
        posWeight += weight * count;
        score += Math.min(weight, cap) * count;
      } else {
        negWeight += Math.pow(10, -cost) * count;
      }
    }
    if (modeFlag === 0) {
      if (!(posWeight > negWeight)) valid = false;
    } else if (modeFlag === 1) {
      if (!(posWeight * 10 > negWeight)) valid = false;
    }
    if (valid && meetsMin) candidates.push({rec, score, inputOrder});
  });
  // Enumerable.OrderByDescending is stable: preserve file order on ties.
  candidates.sort((a, b) => (b.score - a.score) || (a.inputOrder - b.inputOrder));
  return candidates.slice(0, maxResults).map(x => x.rec);
}

function selectTier(records, tierName, size, includeVanilla, options = {}) {
  const tier = TIER_ARRAYS[tierName];
  if (!tier) throw new Error(`unknown tier ${tierName}`);
  const index = options.shiftedIndex ? Math.max(5, size - 1) : size;
  return selectWithGetPuzzles(records, {
    maxResults: options.maxResults === undefined ? 100 : options.maxResults,
    minComplexity: tier.minComplexity[index],
    maxComplexity: tier.maxComplexity[index],
    weightComplexity: tier.weightComplexity[index],
    maxComplexitySteps: tier.maxComplexitySteps[index],
    includeVanilla,
    modeFlag: options.modeFlag === undefined ? 0 : options.modeFlag,
    demo: options.demo === undefined ? false : options.demo,
  });
}

function listForSet(bySet, rules, size) {
  return bySet.get(`${rules}-${size}x${size}`) || [];
}

function baseConfigForRule(rule) {
  return BASE_MENU_SETS.find(cfg => cfg.symbol === rule) || null;
}

function difficultyStats(bySet, cfg, size, modes) {
  const records = listForSet(bySet, cfg.rules, size);
  const out = {
    rule: cfg.symbol,
    rules: cfg.rules,
    side: cfg.side || 'extra',
    size,
    available: records.length,
    vanillaFlagged: records.filter(r => r.vanillaFlag).length,
    modes: {},
  };
  for (const mode of modes) {
    const selected = selectTier(records, mode, size, cfg.includeVanilla, {
      shiftedIndex: Boolean(cfg.shiftedIndex),
    });
    out.modes[mode] = {
      matchingBeforeTake: countMatching(records, mode, size, cfg),
      selected: selected.length,
    };
  }
  return out;
}

function countMatching(records, tierName, size, cfg) {
  const tier = TIER_ARRAYS[tierName];
  const index = cfg.shiftedIndex ? Math.max(5, size - 1) : size;
  const p = {
    minComplexity: tier.minComplexity[index],
    maxComplexity: tier.maxComplexity[index],
    weightComplexity: tier.weightComplexity[index],
    maxComplexitySteps: tier.maxComplexitySteps[index],
    includeVanilla: cfg.includeVanilla,
    modeFlag: 0,
    demo: false,
  };
  // Same filter as selectWithGetPuzzles, with no Take cap.
  return selectWithGetPuzzles(records, {...p, maxResults: Number.MAX_SAFE_INTEGER}).length;
}

function buildManifestFromParsed(parsed, options = {}) {
  const dataPath = options.dataPath ? path.resolve(options.dataPath) : DEFAULT_DATA_PATH;
  const groups = [];
  for (const rule of SCAN_RULES) {
    const cfg = baseConfigForRule(rule);
    if (!cfg) throw new Error(`no menu config for scan rule ${rule}`);
    for (const size of [5, 6, 7, 8]) {
      const records = listForSet(parsed.bySet, cfg.rules, size);
      const selected = selectTier(records, 'normal', size, cfg.includeVanilla, {
        shiftedIndex: Boolean(cfg.shiftedIndex),
      });
      const puzzles = selected.map(rec => Object.freeze({
        id: rec.id,
        name: rec.name,
        lineNo: rec.lineNo,
        size: rec.size,
        mines: rec.mineCount,
      }));
      groups.push(Object.freeze({
        id: `normal:${rule}:${size}x${size}`,
        rule,
        rules: cfg.rules,
        side: cfg.side,
        difficulty: 'normal',
        suffix: '',
        identifier: `[${rule}]${size}x${size}`,
        size,
        expected: 100,
        count: puzzles.length,
        complete: puzzles.length === 100,
        shortfall: Math.max(0, 100 - puzzles.length),
        puzzles: Object.freeze(puzzles),
      }));
    }
  }

  // Audit every single-rule menu set, including reserved/unsupported ones,
  // without turning non-normal tiers into scan groups.
  const audit = {
    baseMenu: [],
    extraSingleRuleSets: [],
  };
  for (const cfg of BASE_MENU_SETS) {
    for (const size of [5, 6, 7, 8]) {
      const out = difficultyStats(parsed.bySet, cfg, size, ['normal', 'hard', 'nightmare']);
      audit.baseMenu.push(Object.freeze({
        rule: cfg.symbol,
        rules: cfg.rules,
        side: cfg.side,
        size,
        available: out.available,
        vanillaFlagged: out.vanillaFlagged,
        normal: out.modes.normal,
        hard: out.modes.hard,
        nightmare: out.modes.nightmare,
        supportedForScan: SCAN_RULES.includes(cfg.symbol),
        reserved: Object.prototype.hasOwnProperty.call(RESERVED_RULES, cfg.symbol),
      }));
    }
  }
  for (const cfg of EXTRA_SINGLE_SETS) {
    for (const size of [5, 6, 7, 8]) {
      const out = difficultyStats(parsed.bySet, cfg, size, ['normal', 'hard']);
      audit.extraSingleRuleSets.push(Object.freeze({
        rule: cfg.symbol,
        rules: cfg.rules,
        size,
        available: out.available,
        vanillaFlagged: out.vanillaFlagged,
        normal: out.modes.normal,
        hard: out.modes.hard,
        supportedForScan: false,
      }));
    }
  }

  const gaps = [];
  for (const row of audit.baseMenu) {
    for (const mode of ['normal', 'hard', 'nightmare']) {
      const m = row[mode];
      if (m.selected < 100) {
        gaps.push(Object.freeze({
          rule: row.rule,
          rules: row.rules,
          size: row.size,
          mode,
          selected: m.selected,
          matchingBeforeTake: m.matchingBeforeTake,
          available: row.available,
          shortfallTo100: 100 - m.selected,
          supportedForScan: row.supportedForScan,
        }));
      }
    }
  }
  for (const row of audit.extraSingleRuleSets) {
    for (const mode of ['normal', 'hard']) {
      const m = row[mode];
      if (m.selected < 100) {
        gaps.push(Object.freeze({
          rule: row.rule,
          rules: row.rules,
          size: row.size,
          mode,
          selected: m.selected,
          matchingBeforeTake: m.matchingBeforeTake,
          available: row.available,
          shortfallTo100: 100 - m.selected,
          supportedForScan: false,
        }));
      }
    }
  }

  // Reserved rules keep their raw data counts but are not placed in groups.
  const reserved = Object.entries(RESERVED_RULES).map(([rule, info]) => {
    const cfg = baseConfigForRule(rule);
    const sizes = [5, 6, 7, 8].map(size => {
      const records = cfg ? listForSet(parsed.bySet, cfg.rules, size) : [];
      return Object.freeze({
        size,
        available: records.length,
        vanillaFlagged: records.filter(r => r.vanillaFlag).length,
      });
    });
    return Object.freeze({
      rule,
      rules: cfg ? cfg.rules : null,
      status: info.status,
      reason: info.reason,
      sizes: Object.freeze(sizes),
      totalAvailable: sizes.reduce((a, b) => a + b.available, 0),
    });
  });

  const fileHash = crypto.createHash('sha256').update(fs.readFileSync(dataPath)).digest('hex');
  return Object.freeze({
    format: '14msv-proof-scan-manifest',
    version: 1,
    source: Object.freeze({
      path: dataPath,
      sha256: fileHash,
      clearedHeader: parsed.clearedHeader,
      textLineCount: parsed.lineCount,
      puzzleRows: parsed.records.length,
    }),
    selection: Object.freeze({
      difficulty: 'normal',
      menuSuffix: '',
      gameMethods: Object.freeze({
        menu: 'MenuInitializer.InitializeMenu 0x06000072',
        selector: 'PuzzleDatabase.GetPuzzles 0x060001b0',
        puzzleCtor: 'PuzzleData..ctor 0x060001ac',
      }),
      thresholds: TIER_ARRAYS.normal,
      allThresholds: TIER_ARRAYS,
      maxResults: 100,
      includeVanilla: Object.freeze({rightSets: true, leftSets: false}),
      note: 'No-exclamation entries are the normal tier; S is reserved and not included in groups.',
    }),
    scanRules: Object.freeze(SCAN_RULES),
    reservedRules: Object.freeze(reserved),
    groups: Object.freeze(groups),
    summary: Object.freeze({
      groupCount: groups.length,
      expectedGroupCount: SCAN_RULES.length * 4,
      totalPuzzles: groups.reduce((a, g) => a + g.count, 0),
      completeGroups: groups.filter(g => g.complete).length,
      incompleteGroups: groups.filter(g => !g.complete).length,
    }),
    gaps: Object.freeze(gaps),
    audit: Object.freeze(audit),
  });
}

function parseFile(dataPath = DEFAULT_DATA_PATH) {
  const abs = path.resolve(dataPath);
  const text = fs.readFileSync(abs, 'utf8');
  return parseText(text);
}

function buildManifest(options = {}) {
  const dataPath = options.dataPath || DEFAULT_DATA_PATH;
  const parsed = parseFile(dataPath);
  return buildManifestFromParsed(parsed, {dataPath});
}

function writeManifest(options = {}) {
  const dataPath = options.dataPath || DEFAULT_DATA_PATH;
  const outPath = options.outPath || DEFAULT_MANIFEST_PATH;
  const manifest = buildManifest({dataPath});
  fs.mkdirSync(path.dirname(outPath), {recursive: true});
  fs.writeFileSync(outPath, JSON.stringify(manifest, null, 2) + '\n', 'utf8');
  return {manifest, outPath};
}

function createOrdinaryReader(record) {
  const size = record.size;
  const raw = record.content;
  const clueCount = (cell) => {
    const r = Math.floor(cell / size), c = cell % size;
    let n = 0;
    for (let dr = -1; dr <= 1; dr++) {
      for (let dc = -1; dc <= 1; dc++) {
        if (!dr && !dc) continue;
        const rr = r + dr, cc = c + dc;
        if (rr < 0 || rr >= size || cc < 0 || cc >= size) continue;
        const ch = raw[rr * size + cc];
        if (ch === 'f' || ch === 'F') n++;
      }
    }
    return n;
  };
  const initialChar = (cell) => {
    const ch = raw[cell];
    if (ch === 'f' || ch === 'q' || ch === 'o') return '.';
    if (ch === 'Q') return '?';
    if (ch === 'O') return String(clueCount(cell));
    if (ch === 'F') return 'F';
    if (ch >= '0' && ch <= '9') return ch;
    throw new Error(`ordinary reader cannot handle raw char ${JSON.stringify(ch)}`);
  };
  const revealSafe = (cell) => {
    const ch = raw[cell];
    if (ch === 'f' || ch === 'F') throw new Error(`cell ${cell} is a mine, cannot reveal it safely`);
    if (ch === 'q' || ch === 'Q') return '?';
    if (ch === 'o' || ch === 'O') return String(clueCount(cell));
    if (ch >= '0' && ch <= '9') return ch;
    throw new Error(`ordinary reader cannot reveal raw char ${JSON.stringify(ch)}`);
  };
  const revealMine = (cell) => {
    const ch = raw[cell];
    if (ch === 'f' || ch === 'F') return 'F';
    throw new Error(`cell ${cell} is not a mine, cannot reveal it as mine`);
  };
  return {initialChar, revealSafe, revealMine};
}

function loadDefaultDecoder() {
  try {
    return require('./game_clue_decoder.js');
  } catch (err) {
    if (err && err.code === 'MODULE_NOT_FOUND' && String(err.message).includes('game_clue_decoder')) {
      return null;
    }
    throw err;
  }
}

/*
 * Adapter for game_clue_decoder.js. Its current production interface is
 *   decodeLevel({id, encoded, N, total})
 *     -> {rows, clueRows, truth, options}
 * The raw content, full clue rows, and mine truth table stay inside this
 * module's closure and are never attached to the public puzzle handle.
 * A simpler createPuzzleReader/createDecoder/forPuzzle reader interface is
 * also accepted for future adapters/tests.
 */
function createSpecialReader(record, options) {
  const decoder = options.decoder || loadDefaultDecoder();
  if (!decoder) {
    throw new Error(
      `rule [${record.ruleSymbol}] uses special clue readings; ` +
      `provide options.decoder or implement hint-tool/game_clue_decoder.js`);
  }
  if (typeof decoder.decodeLevel === 'function') {
    const decoded = decoder.decodeLevel({
      id: record.name,
      encoded: record.content,
      N: record.size,
      total: record.mineCount,
    });
    if (!decoded || !Array.isArray(decoded.rows) || !Array.isArray(decoded.clueRows) || !decoded.truth) {
      throw new Error('game_clue_decoder.decodeLevel returned an incomplete result');
    }
    const rows = decoded.rows.map(r => String(r));
    const clueRows = decoded.clueRows.map(r => String(r));
    const truth = decoded.truth;
    const n = record.size * record.size;
    if (rows.length !== record.size || clueRows.length !== record.size || truth.length !== n) {
      throw new Error('game_clue_decoder.decodeLevel returned wrong dimensions');
    }
    return {
      initialRowsFn: () => rows.slice(),
      revealSafe(cell) {
        if (truth[cell]) throw new Error(`cell ${cell} is a mine, cannot reveal it safely`);
        return clueRows[Math.floor(cell / record.size)][cell % record.size];
      },
      revealMine(cell) {
        if (!truth[cell]) throw new Error(`cell ${cell} is not a mine, cannot reveal it as mine`);
        return 'F';
      },
    };
  }
  const factory = decoder.createPuzzleReader || decoder.createDecoder || decoder.forPuzzle;
  if (typeof factory !== 'function') {
    throw new Error('game_clue_decoder.js must export decodeLevel or createPuzzleReader/createDecoder/forPuzzle');
  }
  const reader = factory.call(decoder, {
    name: record.name,
    rule: record.ruleSymbol,
    rules: record.metadata,
    size: record.size,
    mines: record.mineCount,
    content: record.content,
  });
  if (!reader) throw new Error('game_clue_decoder.js returned no reader');
  const initialRowsFn = typeof reader.initialRows === 'function'
    ? () => reader.initialRows()
    : Array.isArray(reader.initialRows)
      ? () => reader.initialRows
      : null;
  const initialChar = typeof reader.initialChar === 'function' ? reader.initialChar : null;
  const revealSafe = typeof reader.revealSafe === 'function'
    ? reader.revealSafe
    : typeof reader.readRevealed === 'function'
      ? cell => reader.readRevealed(cell, 'safe')
      : typeof reader.reveal === 'function'
        ? cell => reader.reveal(cell, 'safe')
        : null;
  const revealMine = typeof reader.revealMine === 'function'
    ? reader.revealMine
    : typeof reader.readRevealed === 'function'
      ? cell => reader.readRevealed(cell, 'mine')
      : typeof reader.reveal === 'function'
        ? cell => reader.reveal(cell, 'mine')
        : null;
  if ((!initialRowsFn && !initialChar) || !revealSafe || !revealMine) {
    throw new Error('game_clue_decoder.js reader must provide initialRows or initialChar, plus revealSafe and revealMine');
  }
  return {initialRowsFn, initialChar, revealSafe, revealMine};
}

function metadataTags(metadata) {
  const tags = [];
  const re = /\[([^\]]+)\]/g;
  let match;
  while ((match = re.exec(String(metadata))) !== null) tags.push(match[1]);
  return tags;
}

function ruleOptionsFromMetadata(metadata) {
  const tags = new Set(metadataTags(metadata));
  const options = {};
  for (const [code, key] of Object.entries(METADATA_RULE_CODES)) {
    options[key] = tags.has(code);
  }
  if (tags.has('@c')) options.coloring = 'checker';
  if (options.cross) options.reach = 2;
  return options;
}

function activeRuleCodesFromMetadata(metadata) {
  const tags = new Set(metadataTags(metadata));
  const codes = [];
  for (const code of Object.keys(METADATA_RULE_CODES)) {
    if (tags.has(code)) codes.push(code);
  }
  if (tags.has('S')) codes.push('S');
  if (codes.length === 0 && (tags.has('V') || tags.size === 0)) codes.push('V');
  return codes;
}

function buildPuzzleHandle(record, options = {}) {
  const rule = record.ruleSymbol;
  const isSpecial = SPECIAL_RULES.has(rule) || !ORDINARY_CHARS.test(record.content);
  let reader;
  if (isSpecial) {
    reader = createSpecialReader(record, options);
  } else {
    if (!ORDINARY_RULES.has(rule)) {
      throw new Error(`rule [${rule}] is not in the ordinary reader set; use game_clue_decoder.js`);
    }
    reader = createOrdinaryReader(record);
  }

  let initialRows;
  if (reader.initialRowsFn) {
    initialRows = Array.from(reader.initialRowsFn(), r => String(r));
    if (initialRows.length !== record.size || initialRows.some(r => r.length !== record.size)) {
      throw new Error('decoder initialRows has wrong dimensions');
    }
  } else {
    const chars = new Array(record.size * record.size);
    for (let cell = 0; cell < chars.length; cell++) chars[cell] = String(reader.initialChar(cell));
    initialRows = [];
    for (let r = 0; r < record.size; r++) {
      initialRows.push(chars.slice(r * record.size, (r + 1) * record.size).join(''));
    }
  }
  const initialRowsSnapshot = Object.freeze(initialRows.slice());
  const ruleOptions = Object.freeze(ruleOptionsFromMetadata(record.metadata));
  const ruleCodes = Object.freeze(activeRuleCodesFromMetadata(record.metadata));
  const selection = options.selection && typeof options.selection === 'object'
    ? options.selection
    : null;

  const checkCell = (cell) => {
    if (!Number.isInteger(cell) || cell < 0 || cell >= record.size * record.size) {
      throw new Error(`invalid cell ${cell}`);
    }
  };
  const normalizeKind = (kind) => {
    if (kind === 'safe' || kind === 0 || kind === false) return 'safe';
    if (kind === 'mine' || kind === 1 || kind === true) return 'mine';
    throw new Error(`invalid reveal kind ${JSON.stringify(kind)}`);
  };

  const revealCell = (cell, kind) => {
    checkCell(cell);
    const k = normalizeKind(kind);
    return k === 'mine' ? String(reader.revealMine(cell)) : String(reader.revealSafe(cell));
  };

  const handle = {
    key: selection && selection.key ? selection.key : record.name,
    index: selection && Number.isInteger(selection.index) ? selection.index : null,
    groupId: selection && selection.groupId ? selection.groupId : null,
    name: record.name,
    id: record.id,
    lineNo: record.lineNo,
    rule,
    // Solver-facing rule codes, matching runner normalization. The original
    // metadata string (including qualifiers such as [@c]) is rulesMetadata.
    rules: ruleCodes,
    ruleCodes,
    rulesMetadata: record.metadata,
    metadata: record.metadata,
    options: ruleOptions,
    size: record.size,
    N: record.size,
    mines: record.mineCount,
    difficulty: selection && selection.difficulty ? selection.difficulty : 'normal',
    suffix: selection && selection.suffix != null ? selection.suffix : '',
    side: selection && selection.side ? selection.side : null,
    identifier: selection && selection.identifier ? selection.identifier : record.name,
    get rows() {
      return initialRowsSnapshot.slice();
    },
    get initialRows() {
      return initialRowsSnapshot.slice();
    },
    getInitialRows() {
      return initialRowsSnapshot.slice();
    },
    getOptions() {
      return { ...ruleOptions };
    },
    revealCell,
    readRevealed: revealCell,
    applyReveal(rows, cell, kind) {
      checkCell(cell);
      if (!Array.isArray(rows) || rows.length !== record.size) throw new Error('bad rows array');
      const ch = revealCell(cell, kind);
      const r = Math.floor(cell / record.size), c = cell % record.size;
      const next = rows.slice();
      const row = next[r];
      if (typeof row !== 'string' || row.length !== record.size) throw new Error('bad row');
      next[r] = row.slice(0, c) + ch + row.slice(c + 1);
      return next;
    },
  };
  return Object.freeze(handle);
}

function selectedLevelDescriptor(group, puzzle, index, record) {
  const descriptor = {
    index,
    key: `${group.id}/${puzzle.name}`,
    groupId: group.id,
    id: puzzle.id,
    name: puzzle.name,
    lineNo: puzzle.lineNo,
    rule: group.rule,
    rules: Object.freeze([group.rule]),
    ruleCodes: Object.freeze([group.rule]),
    rulesMetadata: group.rules,
    metadata: group.rules,
    side: group.side,
    difficulty: group.difficulty,
    suffix: group.suffix,
    identifier: group.identifier,
    size: puzzle.size,
    N: puzzle.size,
    mines: puzzle.mines,
  };
  Object.defineProperty(descriptor, RAW_RECORD, {
    value: record,
    enumerable: false,
    configurable: false,
    writable: false,
  });
  return Object.freeze(descriptor);
}

function datasetIndex(levels) {
  const byName = new Map();
  const byLineNo = new Map();
  const byId = new Map();
  for (const level of levels) {
    if (byName.has(level.name)) throw new Error(`duplicate selected puzzle name: ${level.name}`);
    if (byLineNo.has(level.lineNo)) throw new Error(`duplicate selected puzzle lineNo: ${level.lineNo}`);
    byName.set(level.name, level);
    byLineNo.set(level.lineNo, level);
    const id = String(level.id);
    if (!byId.has(id)) byId.set(id, []);
    byId.get(id).push(level);
  }
  return {byName, byLineNo, byId};
}

function resolveSelectedLevel(index, ref) {
  if (ref == null) throw new Error('manifest puzzle reference is required');
  let level = null;
  if (typeof ref === 'string') {
    level = index.byName.get(ref) || null;
    if (!level) {
      const matches = index.byId.get(ref) || [];
      if (matches.length === 1) level = matches[0];
      else if (matches.length > 1) {
        throw new Error(`puzzle id ${ref} is ambiguous across groups; use its unique name or manifest entry`);
      }
    }
  } else if (typeof ref === 'object') {
    if (Number.isInteger(ref.lineNo)) level = index.byLineNo.get(ref.lineNo) || null;
    if (!level && typeof ref.name === 'string') level = index.byName.get(ref.name) || null;
    if (!level && ref.id != null) {
      let matches = (index.byId.get(String(ref.id)) || []).slice();
      if (ref.groupId) matches = matches.filter(item => item.groupId === ref.groupId);
      if (ref.rule) matches = matches.filter(item => item.rule === ref.rule);
      const refSize = ref.size ?? ref.N;
      if (Number.isInteger(refSize)) matches = matches.filter(item => item.size === refSize);
      if (ref.difficulty) matches = matches.filter(item => item.difficulty === ref.difficulty);
      if (matches.length === 1) level = matches[0];
      else if (matches.length > 1) {
        throw new Error(`puzzle id ${ref.id} is ambiguous; provide name, lineNo, groupId, rule or size`);
      }
    }
  }
  if (!level) {
    throw new Error(`puzzle is not in the manifest selection: ${typeof ref === 'string' ? ref : JSON.stringify(ref)}`);
  }
  return level;
}

/*
 * Load the authoritative manifest and hydrate only those selected levels from
 * the game data file. The manifest itself contains no board contents, clue
 * rows or truth table; those records are looked up from the raw data file,
 * whose SHA-256 is checked against manifest.source.sha256, and stay inside the
 * returned closures.
 *
 * Returned API (synchronous):
 *   ds.manifest
 *   ds.groups                 // manifest groups, including incomplete counts
 *   ds.levels                 // flat selected entries; key is unique across groups
 *   ds.forGroup(groupId)      // selected entries in one group
 *   ds.createPuzzleHandle(ref, {decoder?})
 *   ds.getPuzzle(ref, {decoder?})
 *   ds.puzzle(ref, {decoder?})
 *
 * `ref` may be a unique puzzle name, a selected entry {name|lineNo|id,...}, or
 * a unique id. Game ids repeat across groups, so ambiguous ids are rejected;
 * runner checkpoints should key by ds.levels[i].key, not by id.
 */
function loadManifest(manifestPath = DEFAULT_MANIFEST_PATH, options = {}) {
  const resolvedManifest = path.resolve(manifestPath);
  const rawManifest = fs.readFileSync(resolvedManifest, 'utf8');
  let manifest;
  try {
    manifest = JSON.parse(rawManifest);
  } catch (error) {
    throw new Error(`manifest is not valid JSON: ${error.message}`);
  }
  if (!manifest || manifest.format !== '14msv-proof-scan-manifest' || !Array.isArray(manifest.groups)) {
    throw new Error(`unsupported manifest format: ${manifest && manifest.format}`);
  }

  const manifestDataSource = manifest.source && typeof manifest.source.path === 'string'
    ? manifest.source.path
    : DEFAULT_DATA_PATH;
  const resolvedData = path.resolve(options.dataPath || manifestDataSource);
  const dataBuffer = fs.readFileSync(resolvedData);
  const actualSha256 = crypto.createHash('sha256').update(dataBuffer).digest('hex');
  const expectedSha256 = manifest.source && manifest.source.sha256;
  if (expectedSha256 && actualSha256 !== expectedSha256) {
    throw new Error(
      `game data SHA-256 mismatch: manifest expects ${expectedSha256}, got ${actualSha256} (${resolvedData})`,
    );
  }

  const parsed = parseText(dataBuffer.toString('utf8'));
  const recordsByName = new Map(parsed.records.map(record => [record.name, record]));
  const recordsByLine = new Map(parsed.records.map(record => [record.lineNo, record]));
  const levels = [];

  for (const group of manifest.groups) {
    if (!group || !Array.isArray(group.puzzles)) throw new Error('manifest group is missing puzzles[]');
    if (Number.isInteger(group.count) && group.count !== group.puzzles.length) {
      throw new Error(`manifest group ${group.id} count ${group.count} != puzzles.length ${group.puzzles.length}`);
    }
    if (Number.isInteger(group.size) && group.puzzles.length > 0) {
      for (const puzzle of group.puzzles) {
        if (puzzle.size !== group.size) {
          throw new Error(`manifest puzzle ${puzzle.name} size ${puzzle.size} != group size ${group.size}`);
        }
      }
    }
    for (const puzzle of group.puzzles) {
      const record = recordsByLine.get(puzzle.lineNo) || recordsByName.get(puzzle.name) || null;
      if (!record) throw new Error(`manifest puzzle not found in game data: ${puzzle.name}`);
      if (record.name !== puzzle.name || record.id !== String(puzzle.id)
          || record.size !== puzzle.size || record.mineCount !== puzzle.mines) {
        throw new Error(`manifest puzzle metadata disagrees with game data at line ${puzzle.lineNo}: ${puzzle.name}`);
      }
      if (group.rules && record.metadata !== group.rules) {
        throw new Error(`manifest rule set ${group.rules} disagrees with ${record.metadata} for ${puzzle.name}`);
      }
      if (group.rule && record.ruleSymbol !== group.rule) {
        throw new Error(`manifest rule ${group.rule} disagrees with ${record.ruleSymbol} for ${puzzle.name}`);
      }
      levels.push(selectedLevelDescriptor(group, puzzle, levels.length, record));
    }
  }

  const manifestIndex = datasetIndex(levels);
  const groupsById = new Map(manifest.groups.map(group => [group.id, group]));
  const api = {
    manifest,
    manifestPath: resolvedManifest,
    manifestSha256: crypto.createHash('sha256').update(rawManifest).digest('hex'),
    dataPath: resolvedData,
    sourceSha256: actualSha256,
    groups: manifest.groups,
    levels: Object.freeze(levels),
    forGroup(groupId) {
      if (!groupsById.has(groupId)) throw new Error(`unknown manifest group: ${groupId}`);
      return Object.freeze(levels.filter(level => level.groupId === groupId));
    },
    createPuzzleHandle(ref, handleOptions = {}) {
      const level = resolveSelectedLevel(manifestIndex, ref);
      return buildPuzzleHandle(level[RAW_RECORD], {...handleOptions, selection: level});
    },
    getPuzzle(ref, handleOptions = {}) {
      return api.createPuzzleHandle(ref, handleOptions);
    },
    puzzle(ref, handleOptions = {}) {
      return api.createPuzzleHandle(ref, handleOptions);
    },
  };
  Object.defineProperty(api, DATASET_API, {value: true, enumerable: false});
  return Object.freeze(api);
}

/*
 * Public handle factory. It accepts one of:
 *   createPuzzleHandle(ds, entryOrRef, options)
 *   createPuzzleHandle(levelFromDsLevels, options)
 *   createPuzzleHandle(parsedRecord, options)       // internal/advanced use
 */
function createPuzzleHandle(source, targetOrOptions = {}, maybeOptions = {}) {
  if (source && source[DATASET_API]) {
    return source.createPuzzleHandle(targetOrOptions, maybeOptions);
  }
  if (source && source[RAW_RECORD]) {
    const handleOptions = targetOrOptions && typeof targetOrOptions === 'object'
      ? targetOrOptions
      : {};
    return buildPuzzleHandle(source[RAW_RECORD], {...handleOptions, selection: source});
  }
  if (source && typeof source === 'object' && typeof source.content === 'string') {
    const handleOptions = targetOrOptions && typeof targetOrOptions === 'object'
      ? targetOrOptions
      : {};
    return buildPuzzleHandle(source, handleOptions);
  }
  throw new Error(
    'createPuzzleHandle expects loadManifest(...).levels[i], a dataset plus reference, or a parsed game record',
  );
}

/*
 * Public dataset API for the scanner:
 *   const ds = openDataset(dataPath);
 *   ds.manifest                   // authoritative manifest object
 *   const p = ds.puzzle(entry, {decoder?});
 *   p.initialRows                 // fresh proof-tool encoded rows array
 *   p.revealCell(cell, 'safe'|'mine') // char after that reveal
 *   p.applyReveal(rows, cell, kind)   // returns new rows array
 *
 * The raw content string and hidden clue layout are captured in closures and
 * are not exposed on p or ds.
 */
function openDataset(dataPath = DEFAULT_DATA_PATH) {
  const parsed = parseFile(dataPath);
  const byName = new Map(parsed.records.map(rec => [rec.name, rec]));
  const manifest = buildManifestFromParsed(parsed, {dataPath});
  const api = {
    manifest,
    puzzle(ref, options = {}) {
      let rec = null;
      if (typeof ref === 'string') rec = byName.get(ref) || null;
      else if (ref && typeof ref.name === 'string') rec = byName.get(ref.name) || null;
      else if (ref && Number.isInteger(ref.lineNo)) rec = parsed.records.find(r => r.lineNo === ref.lineNo) || null;
      if (!rec) throw new Error(`puzzle not found: ${typeof ref === 'string' ? ref : JSON.stringify(ref)}`);
      return buildPuzzleHandle(rec, options);
    },
    getPuzzle(ref, options = {}) {
      return api.puzzle(ref, options);
    },
  };
  return Object.freeze(api);
}

function main(argv = process.argv.slice(2)) {
  let dataPath = DEFAULT_DATA_PATH;
  let outPath = DEFAULT_MANIFEST_PATH;
  let printJson = false;
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === '--data') dataPath = argv[++i];
    else if (arg === '--out') outPath = argv[++i];
    else if (arg === '--print') printJson = true;
    else if (arg === '-h' || arg === '--help') {
      console.log('用法：node hint-tool/scan_levels.js [--data <all_puzzles_dedup.txt>] [--out <scan_manifest.json>] [--print]');
      return 0;
    } else {
      throw new Error(`未知参数：${arg}`);
    }
  }
  const {manifest, outPath: written} = writeManifest({dataPath, outPath});
  console.log(JSON.stringify({
    manifest: written,
    scanRules: manifest.scanRules,
    groupCount: manifest.summary.groupCount,
    totalPuzzles: manifest.summary.totalPuzzles,
    completeGroups: manifest.summary.completeGroups,
    incompleteGroups: manifest.summary.incompleteGroups,
    gapCount: manifest.gaps.length,
  }, null, 2));
  if (printJson) console.log(JSON.stringify(manifest, null, 2));
  return 0;
}

if (require.main === module) {
  try {
    process.exitCode = main();
  } catch (err) {
    console.error(err && err.stack ? err.stack : String(err));
    process.exitCode = 1;
  }
}

module.exports = {
  DEFAULT_DATA_PATH,
  DEFAULT_MANIFEST_PATH,
  TIER_ARRAYS,
  BASE_MENU_SETS,
  EXTRA_SINGLE_SETS,
  SCAN_RULES,
  RESERVED_RULES,
  parsePuzzleLine,
  parseText,
  parseFile,
  selectWithGetPuzzles,
  selectTier,
  buildManifest,
  writeManifest,
  loadManifest,
  openDataset,
  createPuzzleHandle,
};
