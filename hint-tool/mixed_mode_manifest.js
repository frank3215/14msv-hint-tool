'use strict';

/*
 * [+] combination-mode collection, rule-scope classification, deterministic
 * manifest selection, and real-entry decoding.
 *
 * Evidence from the installed game (Minesweeper Variants.dll SHA-256
 * 414d459cbe531fc6801fb0df8049ad736c4ebf9671f84525a77c874b5d4ff175,
 * menu-members.json / database-members.json):
 *
 *   MenuInitializer..cctor (0x06000073) IL offsets 322-1078:
 *     RIGHT_SETS         = V M L W N X P E #
 *     LEFT_SETS          = V Q C T O D S B
 *     LEFT_SETS_WITH_EXTRA  = V Q C T O D S B T' D' A H
 *     RIGHT_SETS_WITH_EXTRA = V M L W N X P E X' K W' E' # #'
 *     EXTRA_SETS = X' K W' T' D' A H E' #'
 *     EXTRA_LEFT_COMBINATIONS = CD CQ CT OQ OT QT LM MX MN NX UW
 *
 *   InitializeMenu (0x06000072) base combination loops (IL 2064-2513):
 *     LEFT_SETS[1..7] x RIGHT_SETS[1..7] = 49 row tags
 *     "[{0}][{1}]" + "[@c]" when a tag is M/N, GetPuzzles includeVanilla=false.
 *   InitializeMenu # combinations (IL 2933-3040):
 *     LEFT_SETS[1..7] x "#" -> "[{left}][#][@c]" (7), shifted index max(5,size-1).
 *   AddAppendix (0x06000070) EXTRA_LEFT_COMBINATIONS (IL 104-770):
 *     11 row tags "[{c0}][{c1}]" + "[@c]" when either c0/c1 is M or N;
 *     GetPuzzles includeVanilla=true.
 *   InitializeMenu gallery/ultimate loop (IL 3449-4429):
 *     LEFT_SETS_WITH_EXTRA[1..] x RIGHT_SETS_WITH_EXTRA[1..] = 143 row tags;
 *     skip base 49 + # 7 -> 87 additional gallery tags; "[@c]" when any tag
 *     is M/N/#/#'; GetPuzzles includeVanilla=false; right "#" uses shifted index.
 *
 * The game has no literal "[+]" rule tag in all_puzzles_dedup.txt: "[+]" is
 * the menu/gallery aggregate label. The actual row metadata tags are
 * "[G1][G2]" (plus "[@c]" when M/N/#/#' is present).
 *
 * This module reuses scan_levels.js (parser + exact GetPuzzles replay) and
 * game_clue_decoder.js (decoder + runner-option validation). It never falls
 * back to [V], never exposes truth/solution/clueRows in a proof board, and
 * never expands per-target minimal evidence.
 */

const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const SL = require('./scan_levels.js');
const Decoder = require('./game_clue_decoder.js');

const FORMAT = '14msv-mixed-mode-manifest';
const VERSION = 1;
const INTEGRITY_SCHEMA = 'sha256-canonical-json-v1';
const DEFAULT_DATA_PATH = SL.DEFAULT_DATA_PATH;
const FROZEN_DATA_SHA256 = '2e729c6287bd1e4c421692c63dea1dc5f2c67543511cea2bf830cc03bc808fa5';

const IL_SETS = Object.freeze({
  RIGHT_SETS: Object.freeze(['V', 'M', 'L', 'W', 'N', 'X', 'P', 'E', '#']),
  DEMO_RIGHT_SETS: Object.freeze(['V', 'M', 'L']),
  LEFT_SETS: Object.freeze(['V', 'Q', 'C', 'T', 'O', 'D', 'S', 'B']),
  DEMO_LEFT_SETS: Object.freeze(['V', 'C', 'T']),
  LEFT_SETS_WITH_EXTRA: Object.freeze(['V', 'Q', 'C', 'T', 'O', 'D', 'S', 'B', "T'", "D'", 'A', 'H']),
  RIGHT_SETS_WITH_EXTRA: Object.freeze(['V', 'M', 'L', 'W', 'N', 'X', 'P', 'E', "X'", 'K', "W'", "E'", '#', "#'"]),
  EXTRA_SETS: Object.freeze(["X'", 'K', "W'", "T'", "D'", 'A', 'H', "E'", "#'"]),
  EXTRA_LEFT_COMBINATIONS: Object.freeze(['CD', 'CQ', 'CT', 'OQ', 'OT', 'QT', 'LM', 'MX', 'MN', 'NX', 'UW']),
});

const LEFT_BASE = Object.freeze(IL_SETS.LEFT_SETS.slice(1));
const RIGHT_BASE = Object.freeze(IL_SETS.RIGHT_SETS.slice(1, -1)); // M L W N X P E
const LEFT_EXTRA = Object.freeze(IL_SETS.LEFT_SETS_WITH_EXTRA.slice(1));
const RIGHT_EXTRA = Object.freeze(IL_SETS.RIGHT_SETS_WITH_EXTRA.slice(1));
const COLORING_TRIGGER_TAGS = Object.freeze(['M', 'N', '#', "#'"]);

// Each rule tag's role. `global` rules constrain mine placement on the whole
// board; `local-reading` rules replace/combine the clue-reading semantics.
// A combo with only global rules keeps the baseline ordinary [V] clue reading.
const RULE_ROLES = Object.freeze({
  V: Object.freeze({kind: 'base', global: false, localReading: false, options: [], requiresColoring: false, decoderSupported: true, description: '普通：每个数字表示周围8格内雷的数量，无特殊规则'}),
  Q: Object.freeze({kind: 'global', global: true, localReading: false, options: ['quad'], requiresColoring: false, decoderSupported: true, description: '四方：2x2的区域内必至少有一个雷'}),
  C: Object.freeze({kind: 'global', global: true, localReading: false, options: ['conn'], requiresColoring: false, decoderSupported: true, description: '八连通：雷在八方向上连通'}),
  T: Object.freeze({kind: 'global', global: true, localReading: false, options: ['triple'], requiresColoring: false, decoderSupported: true, description: '无三连：雷不能在横、竖、斜向构成三连'}),
  O: Object.freeze({kind: 'global', global: true, localReading: false, options: ['outside'], requiresColoring: false, decoderSupported: true, description: '连接：(1) 非雷格四方向连通；(2) 所有雷区域连通题板外部'}),
  D: Object.freeze({kind: 'global', global: true, localReading: false, options: ['domino'], requiresColoring: false, decoderSupported: true, description: '对偶：雷必须组成1x2或者2x1的区域，不同区域不能接触（对角接触除外）'}),
  S: Object.freeze({kind: 'global', global: true, localReading: false, options: ['snake'], requiresColoring: false, decoderSupported: true, description: '蛇：(1) 所有雷区域连通；(2) 雷区域构成一条蛇，蛇的身体不能四方向接触自己身体的另一部分'}),
  B: Object.freeze({kind: 'global', global: true, localReading: false, options: ['balance'], requiresColoring: false, decoderSupported: true, description: '均衡：(1) 各行的雷数相同；(2) 各列的雷数相同'}),
  "T'": Object.freeze({kind: 'global', global: true, localReading: false, options: [], requiresColoring: false, decoderSupported: false, description: '必三连：雷必须在横、竖、斜某方向上处于三连的一部分'}),
  "D'": Object.freeze({kind: 'global', global: true, localReading: false, options: [], requiresColoring: false, decoderSupported: false, description: '战舰：雷必须组成1*n或者n*1的长方体，长方体不能接触且n不大于4'}),
  A: Object.freeze({kind: 'global', global: true, localReading: false, options: [], requiresColoring: false, decoderSupported: false, description: '无马：马步的位置上不能均为雷'}),
  H: Object.freeze({kind: 'global', global: true, localReading: false, options: [], requiresColoring: false, decoderSupported: false, description: '无横向：不能有两个横向相邻的雷'}),
  U: Object.freeze({kind: 'global', global: true, localReading: false, options: [], requiresColoring: false, decoderSupported: false, description: '一元：雷不能互相接触'}),
  M: Object.freeze({kind: 'local-reading', global: false, localReading: true, options: ['multi'], requiresColoring: true, decoderSupported: true, description: '显式多雷：数字表示为周围(白色格内的雷*2+黑色格里的雷)'}),
  N: Object.freeze({kind: 'local-reading', global: false, localReading: true, options: ['cancellation'], requiresColoring: true, decoderSupported: true, description: '显式负雷：数字表示为周围白色格和黑色格内雷数之差，取绝对值'}),
  L: Object.freeze({kind: 'local-reading', global: false, localReading: true, options: ['liar'], requiresColoring: false, decoderSupported: true, description: '误差：所有线索均比真实值大1或小1'}),
  W: Object.freeze({kind: 'local-reading', global: false, localReading: true, options: ['wall'], requiresColoring: false, decoderSupported: true, description: '墙：线索标示周围八格的连续雷长度。1个数字表示1组连续雷，2个数字表示2组连续雷，以此类推。0表示周围无雷'}),
  X: Object.freeze({kind: 'local-reading', global: false, localReading: true, options: ['cross'], requiresColoring: false, decoderSupported: true, description: '大十字：数字表示周围距离为2以内的十字上的雷数'}),
  P: Object.freeze({kind: 'local-reading', global: false, localReading: true, options: ['p'], requiresColoring: false, decoderSupported: true, description: '墙2：数字标示周围八格的连续雷组数。1表示1组连续雷，2表示2组连续雷，以此类推'}),
  E: Object.freeze({kind: 'local-reading', global: false, localReading: true, options: ['e'], requiresColoring: false, decoderSupported: true, description: '山洞：数字表示四方向上能看到的连续非雷格数总和（包括自己）'}),
  "X'": Object.freeze({kind: 'local-reading', global: false, localReading: true, options: [], requiresColoring: false, decoderSupported: false, description: '小十字：数字表示周围四格的雷数'}),
  K: Object.freeze({kind: 'local-reading', global: false, localReading: true, options: [], requiresColoring: false, decoderSupported: false, description: '骑士：数字表示所有马步位置上的雷数'}),
  "W'": Object.freeze({kind: 'local-reading', global: false, localReading: true, options: [], requiresColoring: false, decoderSupported: false, description: '墙3：数字标示周围八格的连续雷长度中最大值。0表示周围无雷'}),
  "E'": Object.freeze({kind: 'local-reading', global: false, localReading: true, options: [], requiresColoring: false, decoderSupported: false, description: '山洞2：数字表示横向和纵向能看到的连续非雷格之差，取绝对值'}),
  '#': Object.freeze({kind: 'local-reading', global: false, localReading: true, options: [], requiresColoring: true, decoderSupported: false, description: '彩虹：每个线索的规则标于格内'}),
  "#'": Object.freeze({kind: 'local-reading', global: false, localReading: true, options: [], requiresColoring: true, decoderSupported: false, description: "彩虹变体 [#']（逐线索规则标于格内；Symbols 未另给独立说明）"}),
});

const OPTION_FLAGS = Object.freeze([
  'conn', 'outside', 'quad', 'triple', 'domino', 'multi', 'liar', 'wall',
  'cancellation', 'cross', 'p', 'e', 'snake', 'balance',
]);

function makeError(code, message, extra = {}) {
  const error = new Error(`[${code}] ${message}`);
  error.code = code;
  Object.assign(error, extra);
  return error;
}

function sha256Text(text) {
  return crypto.createHash('sha256').update(text).digest('hex');
}

function canonicalJson(value) {
  if (value === null || typeof value !== 'object') return JSON.stringify(value);
  if (Array.isArray(value)) return `[${value.map(item => canonicalJson(item === undefined ? null : item)).join(',')}]`;
  const keys = Object.keys(value).filter(key => value[key] !== undefined).sort();
  return `{${keys.map(key => `${JSON.stringify(key)}:${canonicalJson(value[key])}`).join(',')}}`;
}

function computeManifestIntegrity(manifest) {
  const copy = {...manifest};
  delete copy.integrity;
  return sha256Text(canonicalJson(copy));
}

function sameJson(a, b) {
  return canonicalJson(a) === canonicalJson(b);
}

function rowMetadataFor(left, right) {
  const display = `[${left}][${right}]`;
  const needsColoring = COLORING_TRIGGER_TAGS.includes(left) || COLORING_TRIGGER_TAGS.includes(right);
  return {displayTags: display, rowMetadata: display + (needsColoring ? '[@c]' : '')};
}

function scopesFor(tags, displayTags, rowMetadata) {
  const roles = tags.map(tag => {
    const role = RULE_ROLES[tag];
    if (!role) throw new Error(`unknown combination tag ${tag}`);
    return {tag, ...role};
  });
  const globalRules = roles.filter(role => role.global).map(role => role.tag);
  const localReadingRules = roles.filter(role => role.localReading).map(role => role.tag);
  const coloringRequiredBy = roles.filter(role => role.requiresColoring).map(role => role.tag);
  const hasColoringTag = rowMetadata.includes('[@c]');
  const expectedColoring = coloringRequiredBy.length > 0;
  if (hasColoringTag !== expectedColoring) {
    throw new Error(`coloring mismatch for ${rowMetadata}: required=[${coloringRequiredBy.join(',')}]`);
  }
  const expectedOptions = {};
  for (const flag of OPTION_FLAGS) expectedOptions[flag] = false;
  for (const role of roles) {
    for (const flag of role.options) expectedOptions[flag] = true;
  }
  if (expectedOptions.cross) expectedOptions.reach = 2;
  if (expectedColoring) expectedOptions.coloring = 'checker';
  const ruleIdentities = roles.map(role => ({
    tag: role.tag,
    scope: role.kind,
    global: role.global,
    localReading: role.localReading,
    options: role.options,
    requiresColoring: role.requiresColoring,
    decoderSupported: role.decoderSupported,
    description: role.description,
  }));
  return {
    rowMetadata,
    displayTags,
    tags: tags.slice(),
    globalRules,
    localReadingRules,
    baselineReading: localReadingRules.length ? null : 'V',
    coloring: {
      tag: '@c',
      present: hasColoringTag,
      checker: hasColoringTag,
      requiredBy: coloringRequiredBy,
    },
    expectedOptions,
    ruleIdentities,
  };
}

function buildCombinations() {
  const combos = [];
  const seen = new Set();
  const add = (left, right, menuGroup) => {
    const {displayTags, rowMetadata} = rowMetadataFor(left, right);
    if (seen.has(rowMetadata)) return;
    seen.add(rowMetadata);
    const tags = [left, right];
    const scopes = scopesFor(tags, displayTags, rowMetadata);
    const basePair = LEFT_BASE.includes(left) && RIGHT_BASE.includes(right);
    const hashPair = LEFT_BASE.includes(left) && right === '#';
    const extraPair = IL_SETS.EXTRA_LEFT_COMBINATIONS.includes(`${left}${right}`);
    const galleryPair = LEFT_EXTRA.includes(left) && RIGHT_EXTRA.includes(right);
    const aggregateKey = basePair
      ? '[+]{suffix}{size}x{size}'
      : hashPair ? '[+][#]{suffix}{size}x{size}' : null;
    const individualKey = menuGroup === 'extra-combination' || galleryPair
      ? '{displayTags}{suffix}{size}x{size}' : null;
    combos.push(Object.freeze({
      key: displayTags,
      displayTags,
      rowMetadata,
      tags: Object.freeze(tags),
      menuGroup,
      includeVanilla: menuGroup === 'extra-combination',
      shiftedIndex: right === '#',
      inGallery: galleryPair,
      basePair,
      hashPair,
      extraPair,
      aggregateKeyTemplate: aggregateKey,
      individualKeyTemplate: individualKey,
      scopes,
    }));
  };

  // 1. InitializeMenu base [+]: 7 x 7 = 49.
  for (const left of LEFT_BASE) {
    for (const right of RIGHT_BASE) add(left, right, 'base-plus');
  }
  // 2. InitializeMenu [+][#]: 7 x 1 = 7.
  for (const left of LEFT_BASE) add(left, '#', 'base-plus-hash');
  // 3. AddAppendix EXTRA_LEFT_COMBINATIONS: 11.
  for (const code of IL_SETS.EXTRA_LEFT_COMBINATIONS) {
    if (code.length !== 2) throw new Error(`bad EXTRA_LEFT_COMBINATIONS entry ${code}`);
    add(code[0], code[1], 'extra-combination');
  }
  // 4. Gallery/ultimate additions outside base 49 and # 7: 87.
  for (const left of LEFT_EXTRA) {
    for (const right of RIGHT_EXTRA) {
      if (LEFT_BASE.includes(left) && (RIGHT_BASE.includes(right) || right === '#')) continue;
      add(left, right, 'gallery-extra');
    }
  }
  return Object.freeze(combos);
}

const COMBINATIONS = buildCombinations();
const COMBO_BY_METADATA = new Map(COMBINATIONS.map(combo => [combo.rowMetadata, combo]));
const COMBO_BY_DISPLAY = new Map(COMBINATIONS.map(combo => [combo.displayTags, combo]));

const MENU_MAPPING = Object.freeze({
  evidence: Object.freeze({
    artifact: '/home/cgf/文档/GitHub/14msv-proof-scan-data/Minesweeper Variants.dll',
    artifactSha256: '414d459cbe531fc6801fb0df8049ad736c4ebf9671f84525a77c874b5d4ff175',
    menuEvidence: '/home/cgf/文档/GitHub/14msv-proof-scan-data/menu-members.json',
    databaseEvidence: '/home/cgf/文档/GitHub/14msv-proof-scan-data/database-members.json',
    methods: Object.freeze({
      'MenuInitializer..cctor': '0x06000073',
      'MenuInitializer.InitializeMenu': '0x06000072',
      'MenuInitializer.AddAppendix': '0x06000070',
      'PuzzleDatabase.GetPuzzles': '0x060001b0',
    }),
  }),
  sets: IL_SETS,
  normalTier: Object.freeze({name: 'normal', suffix: '', excludedSuffixes: Object.freeze(['!', '!!'])}),
  groups: Object.freeze({
    'base-plus': Object.freeze({
      count: 49,
      rowTagPattern: '[leftBase][rightBase][@c?]',
      menuAggregateKey: '[+]{suffix}{size}x{size}',
      includeVanilla: false,
      shiftedIndex: false,
      evidence: 'InitializeMenu IL 2064-2513',
    }),
    'base-plus-hash': Object.freeze({
      count: 7,
      rowTagPattern: '[leftBase][#][@c]',
      menuAggregateKey: '[+][#]{suffix}{size}x{size}',
      includeVanilla: false,
      shiftedIndex: true,
      evidence: 'InitializeMenu IL 2933-3040',
    }),
    'extra-combination': Object.freeze({
      count: 11,
      rowTagPattern: 'from EXTRA_LEFT_COMBINATIONS, +[@c] when M/N present',
      menuRowKey: '{displayTags}{suffix}{size}x{size}',
      includeVanilla: true,
      shiftedIndex: false,
      evidence: 'AddAppendix IL 104-770',
    }),
    'gallery-extra': Object.freeze({
      count: 87,
      rowTagPattern: '[leftExtra][rightExtra][@c?] excluding base/hash',
      menuRowKey: '{displayTags}{suffix}{size}x{size}',
      includeVanilla: false,
      shiftedIndex: 'right === "#"',
      evidence: 'InitializeMenu gallery IL 3449-4429',
    }),
  }),
});

function comboMenuKey(combo, size, suffix = '') {
  if (typeof suffix !== 'string' || suffix.includes('!')) {
    throw makeError('BANG_TIER_EXCLUDED', 'manifest/menu keys exclude hard/nightmare ! tiers');
  }
  if (combo.menuGroup === 'base-plus') return `[+]${suffix}${size}x${size}`;
  if (combo.menuGroup === 'base-plus-hash') return `[+][#]${suffix}${size}x${size}`;
  return `${combo.displayTags}${suffix}${size}x${size}`;
}

function comboFromTag(rowMetadataOrTags) {
  if (typeof rowMetadataOrTags === 'string') {
    return COMBO_BY_METADATA.get(rowMetadataOrTags) || COMBO_BY_DISPLAY.get(rowMetadataOrTags) || null;
  }
  if (Array.isArray(rowMetadataOrTags)) {
    const left = rowMetadataOrTags[0];
    const right = rowMetadataOrTags[1];
    if (rowMetadataOrTags.length < 2) return null;
    const {rowMetadata} = rowMetadataFor(left, right);
    return COMBO_BY_METADATA.get(rowMetadata) || null;
  }
  return null;
}

function isExcludedBangRecord(record) {
  if (!record || typeof record !== 'object') return true;
  return String(record.name || '').includes('!')
    || String(record.metadata || '').includes('!')
    || String(record.id || '').includes('!');
}

function assertNoBangOptions(options) {
  for (const key of ['tier', 'difficulty', 'tierName']) {
    if (options[key] !== undefined && options[key] !== 'normal') {
      throw makeError('BANG_TIER_EXCLUDED', `${key}=${JSON.stringify(options[key])} 被排除：只允许无叹号 normal 档`);
    }
  }
  for (const key of ['suffix', 'tierSuffix']) {
    if (options[key] !== undefined && options[key] !== '') {
      throw makeError('BANG_TIER_EXCLUDED', `${key}=${JSON.stringify(options[key])} 被排除：不使用 ! / !! 后缀`);
    }
  }
  if (options.includeBang === true || options.allowBangTiers === true) {
    throw makeError('BANG_TIER_EXCLUDED', '不允许包含 ! / !! 档');
  }
}

function normalizeSizes(value) {
  if (value === undefined) return Object.freeze([5, 6, 7, 8]);
  if (!Array.isArray(value) || !value.length) {
    throw makeError('INVALID_OPTIONS', 'sizes 必须是非空整数数组');
  }
  const out = [];
  for (const size of value) {
    if (!Number.isInteger(size) || size < 5 || size > 8) {
      throw makeError('INVALID_OPTIONS', `size ${JSON.stringify(size)} 不在 5..8`);
    }
    if (!out.includes(size)) out.push(size);
  }
  return Object.freeze(out.sort((a, b) => a - b));
}

function normalizeNonNegativeInt(value, name) {
  if (!Number.isInteger(value) || value < 0) {
    throw makeError('INVALID_OPTIONS', `${name} 必须是非负整数，收到 ${JSON.stringify(value)}`);
  }
  return value;
}

function tierSelectionParams(combo, size, tierName, maxResults) {
  const tier = SL.TIER_ARRAYS[tierName];
  if (!tier) throw makeError('INVALID_OPTIONS', `未知难度档：${tierName}`);
  const index = combo.shiftedIndex ? Math.max(5, size - 1) : size;
  return {
    maxResults,
    minComplexity: tier.minComplexity[index],
    maxComplexity: tier.maxComplexity[index],
    weightComplexity: tier.weightComplexity[index],
    maxComplexitySteps: tier.maxComplexitySteps[index],
    includeVanilla: combo.includeVanilla,
    modeFlag: 0,
    demo: false,
  };
}

function selectionParams(combo, size, maxResults) {
  return tierSelectionParams(combo, size, 'normal', maxResults);
}

function buildSelectionParameters(combo, size) {
  const index = combo.shiftedIndex ? Math.max(5, size - 1) : size;
  const tier = SL.TIER_ARRAYS.normal;
  return {
    index,
    minComplexity: tier.minComplexity[index],
    maxComplexity: tier.maxComplexity[index],
    weightComplexity: tier.weightComplexity[index],
    maxComplexitySteps: tier.maxComplexitySteps[index],
    includeVanilla: combo.includeVanilla,
    modeFlag: 0,
    demo: false,
  };
}

function recordsForCombo(parsed, combo, size) {
  const list = parsed.bySet.get(`${combo.rowMetadata}-${size}x${size}`) || [];
  return list.filter(record => !isExcludedBangRecord(record));
}

function rankedRecords(parsed, combo, size) {
  const records = recordsForCombo(parsed, combo, size);
  return {
    records,
    ranked: SL.selectWithGetPuzzles(records, selectionParams(combo, size, records.length)),
  };
}

function supportSnapshot(support) {
  return {
    supported: support.supported,
    decoderSupported: support.decoderSupported,
    runnerSupported: support.runnerSupported,
    decoderCode: support.decoderCode,
    unsupported: support.unsupported.slice(),
    unsupportedTags: support.unsupportedTags.slice(),
    runnerUnsupported: support.runnerUnsupported.slice(),
    message: support.message,
  };
}

function poolStatsFor(combo, size, records, ranked) {
  const matching = ranked.length;
  const vanillaFlagRows = records.filter(record => record.vanillaFlag).length;
  const includeAllVanillaNormalPool = SL.selectWithGetPuzzles(records, {
    ...selectionParams(combo, size, records.length),
    includeVanilla: true,
  }).length;
  const hardMenuPool = SL.selectWithGetPuzzles(
    records, tierSelectionParams(combo, size, 'hard', records.length)).length;
  const nightmareMenuPool = SL.selectWithGetPuzzles(
    records, tierSelectionParams(combo, size, 'nightmare', records.length)).length;
  return {
    available: records.length,
    corpusRawPool: records.length,
    vanillaFlagged: vanillaFlagRows,
    vanillaFlagRows,
    matching,
    officialNormalMenuPool: matching,
    officialNormalMenuIncludeAllVanilla: includeAllVanillaNormalPool,
    hardMenuPool,
    nightmareMenuPool,
    selected100: Math.min(100, matching),
    canFill100: matching >= 100,
  };
}

function compareOptions(actual, expected) {
  const problems = [];
  for (const flag of OPTION_FLAGS) {
    if (Boolean(actual[flag]) !== Boolean(expected[flag])) {
      problems.push(`option-${flag}:expected=${Boolean(expected[flag])},got=${Boolean(actual[flag])}`);
    }
  }
  if (expected.cross) {
    if (actual.reach !== 2) problems.push(`option-reach:expected=2,got=${JSON.stringify(actual.reach)}`);
  }
  if (expected.coloring === 'checker') {
    if (actual.coloring !== 'checker') problems.push(`coloring:expected=checker,got=${JSON.stringify(actual.coloring)}`);
  } else if (actual.coloring !== undefined) {
    problems.push(`coloring:expected=absent,got=${JSON.stringify(actual.coloring)}`);
  }
  return problems;
}

function classifyCombinationSupport(combo, parsed, decoder = Decoder) {
  const unsupportedTags = combo.tags.filter(tag => !decoder.DECODED_RULES.includes(tag));
  const support = {
    supported: false,
    decoderSupported: false,
    runnerSupported: false,
    decoderCode: null,
    unsupported: [],
    unsupportedTags,
    runnerUnsupported: [],
    message: null,
  };
  if (unsupportedTags.length) {
    support.decoderCode = 'UNSUPPORTED_MODE';
    support.unsupported = unsupportedTags.slice();
    support.message = `decoder 不支持标签：${unsupportedTags.map(tag => `[${tag}]`).join('、')}`;
    return support;
  }
  let sample = null;
  for (const size of [5, 6, 7, 8]) {
    const records = recordsForCombo(parsed, combo, size);
    if (records.length) { sample = records[0]; break; }
  }
  if (!sample) {
    support.decoderCode = 'NO_SAMPLE_RECORD';
    support.unsupported = ['NO_SAMPLE_RECORD'];
    support.message = '题库存中未找到该组合样本';
    return support;
  }
  let decoded;
  try {
    decoded = decoder.decodeLevel({
      id: sample.name, encoded: sample.content, N: sample.size, total: sample.mineCount,
    });
  } catch (error) {
    support.decoderCode = error && error.code ? error.code : 'DECODE_FAILED';
    support.unsupported = Array.isArray(error && error.unsupported)
      ? error.unsupported.slice() : [support.decoderCode];
    support.message = error && error.message ? error.message : String(error);
    return support;
  }
  support.decoderSupported = true;
  const optionProblems = compareOptions(decoded.options, combo.scopes.expectedOptions);
  if (optionProblems.length) {
    support.decoderCode = 'RULE_IDENTITY_MISMATCH';
    support.unsupported = optionProblems;
    support.message = `解码选项与组合标签作用域不一致：${optionProblems.join('；')}`;
    return support;
  }
  const validation = decoder.validateRunnerOptions(decoded.options);
  if (!validation.ok) {
    support.runnerSupported = false;
    support.runnerUnsupported = validation.unsupported.slice();
    support.decoderCode = 'UNSUPPORTED_RUNNER_OPTIONS';
    support.unsupported = validation.unsupported.slice();
    support.message = `decoder 已读出选项，但当前 runner 明确拒绝：${validation.unsupported.join('、')}`;
    return support;
  }
  support.runnerSupported = true;
  support.supported = true;
  support.decoderCode = null;
  support.unsupported = [];
  support.message = null;
  return support;
}

function groupIdFor(combo, size) {
  return `normal:${combo.menuGroup}:${combo.rowMetadata}:${size}x${size}`;
}

const sourceAnalysisCache = new Map();

function getSourceAnalysis(sourceSha256, buffer) {
  const cached = sourceAnalysisCache.get(sourceSha256);
  if (cached) return cached;
  const text = buffer.toString('utf8');
  const lines = text.split('\n');
  const parsed = SL.parseText(text);
  const supportCache = new Map();
  const rankedCache = new Map();
  const poolCache = new Map();
  const analysis = {
    lines,
    parsed,
    getSupport(combo, decoder = Decoder) {
      if (!supportCache.has(combo.key)) {
        supportCache.set(combo.key, classifyCombinationSupport(combo, parsed, decoder));
      }
      return supportCache.get(combo.key);
    },
    getRanked(combo, size) {
      const key = `${combo.key}:${size}`;
      if (!rankedCache.has(key)) rankedCache.set(key, rankedRecords(parsed, combo, size));
      return rankedCache.get(key);
    },
    getPools(combo, size) {
      const key = `${combo.key}:${size}`;
      if (!poolCache.has(key)) {
        const {records, ranked} = analysis.getRanked(combo, size);
        poolCache.set(key, {
          ...poolStatsFor(combo, size, records, ranked),
          records,
          ranked,
        });
      }
      return poolCache.get(key);
    },
  };
  sourceAnalysisCache.clear();
  sourceAnalysisCache.set(sourceSha256, analysis);
  return analysis;
}

function makePuzzleEntry(rec, lines, sourceSha256, groupId) {
  const rawLine = lines[rec.lineNo];
  if (typeof rawLine !== 'string') {
    throw makeError('RAW_LINE_MISSING', `无法保留第 ${rec.lineNo} 行原始条目`);
  }
  const cols = rawLine.split('\t');
  if (cols.length !== 3 || cols[0] !== rec.name || cols[1] !== rec.content) {
    throw makeError('RAW_LINE_MISMATCH', `第 ${rec.lineNo} 行与解析记录不一致`);
  }
  return Object.freeze({
    key: `${groupId}/${rec.name}`,
    name: rec.name,
    id: rec.id,
    lineNo: rec.lineNo,
    size: rec.size,
    mines: rec.mineCount,
    vanillaFlag: rec.vanillaFlag,
    metadata: rec.metadata,
    rawLine,
    sourceSha256,
  });
}

function buildMixedModeManifest(options = {}) {
  assertNoBangOptions(options);
  const dataPath = path.resolve(options.dataPath || DEFAULT_DATA_PATH);
  const buffer = fs.readFileSync(dataPath);
  const sourceSha256 = crypto.createHash('sha256').update(buffer).digest('hex');
  const expectedSha = options.expectedSourceSha256 !== undefined
    ? options.expectedSourceSha256
    : (dataPath === path.resolve(DEFAULT_DATA_PATH) ? FROZEN_DATA_SHA256 : null);
  if (expectedSha && sourceSha256 !== expectedSha) {
    throw makeError('SOURCE_SHA256_MISMATCH',
      `题库 SHA-256 不符：期望 ${expectedSha}，实际 ${sourceSha256} (${dataPath})`);
  }
  const text = buffer.toString('utf8');
  const lines = text.split('\n');
  const parsed = options.parsed || SL.parseText(text);
  const sizes = normalizeSizes(options.sizes);
  const rawBudget = options.countPerGroup ?? options.budgetPerGroup ?? options.budget ??
    options.maxResults ?? 100;
  const countPerGroup = normalizeNonNegativeInt(rawBudget, 'countPerGroup');
  const totalBudget = options.totalBudget === undefined || options.totalBudget === null
    ? null : normalizeNonNegativeInt(options.totalBudget, 'totalBudget');
  const supportedOnly = options.supportedOnly === undefined
    ? options.includeUnsupported !== true
    : Boolean(options.supportedOnly);

  let candidateCombos = COMBINATIONS.slice();
  if (options.combos !== undefined) {
    if (!Array.isArray(options.combos)) throw makeError('INVALID_OPTIONS', 'combos 必须是数组');
    const wanted = [];
    for (const item of options.combos) {
      const combo = comboFromTag(item);
      if (!combo) throw makeError('UNKNOWN_COMBINATION', `未知组合过滤项：${JSON.stringify(item)}`);
      if (!wanted.includes(combo)) wanted.push(combo);
    }
    candidateCombos = wanted;
  }
  if (options.menuGroups !== undefined) {
    const groups = new Set(options.menuGroups);
    candidateCombos = candidateCombos.filter(combo => groups.has(combo.menuGroup));
  }

  const supportByKey = new Map();
  for (const combo of candidateCombos) {
    supportByKey.set(combo.key, classifyCombinationSupport(combo, parsed, options.decoder || Decoder));
  }

  let remainingBudget = totalBudget;
  let totalSelected = 0;
  const groups = [];
  const combinations = [];
  const unsupportedList = [];

  for (const combo of candidateCombos) {
    const support = supportByKey.get(combo.key);
    const feasibilityBySize = {};
    let full100All = true;
    for (const size of sizes) {
      const {records, ranked} = rankedRecords(parsed, combo, size);
      const matching = ranked.length;
      const canFill100 = matching >= 100;
      if (!canFill100) full100All = false;
      const poolStats = poolStatsFor(combo, size, records, ranked);
      feasibilityBySize[size] = poolStats;
      if (!supportedOnly || support.supported) {
        const effective = remainingBudget === null
          ? countPerGroup
          : Math.max(0, Math.min(countPerGroup, remainingBudget));
        const selectedRecords = ranked.slice(0, effective);
        if (remainingBudget !== null) remainingBudget -= selectedRecords.length;
        const groupId = groupIdFor(combo, size);
        const group = {
          id: groupId,
          combo: combo.rowMetadata,
          key: combo.displayTags,
          tags: combo.tags.slice(),
          rowMetadata: combo.rowMetadata,
          displayTags: combo.displayTags,
          menuGroup: combo.menuGroup,
          menuKey: comboMenuKey(combo, size),
          aggregateMenuKey: combo.menuGroup === 'base-plus' ? `[+]${size}x${size}`
            : combo.menuGroup === 'base-plus-hash' ? `[+][#]${size}x${size}` : null,
          galleryKey: combo.inGallery ? `${combo.displayTags}${size}x${size}` : null,
          size,
          difficulty: 'normal',
          tier: 'normal',
          suffix: '',
          bang: false,
          supported: support.supported,
          support: {
            supported: support.supported,
            decoderSupported: support.decoderSupported,
            runnerSupported: support.runnerSupported,
            decoderCode: support.decoderCode,
            unsupported: support.unsupported.slice(),
            unsupportedTags: support.unsupportedTags.slice(),
            runnerUnsupported: support.runnerUnsupported.slice(),
            message: support.message,
          },
          scopes: combo.scopes,
          includeVanilla: combo.includeVanilla,
          shiftedIndex: combo.shiftedIndex,
          requested: countPerGroup,
          allowedByBudget: effective,
          selected: selectedRecords.length,
          shortfall: Math.max(0, countPerGroup - selectedRecords.length),
          complete: selectedRecords.length >= countPerGroup,
          corpusRawPool: poolStats.corpusRawPool,
          vanillaFlagRows: poolStats.vanillaFlagRows,
          officialNormalMenuPool: poolStats.officialNormalMenuPool,
          hardMenuPool: poolStats.hardMenuPool,
          nightmareMenuPool: poolStats.nightmareMenuPool,
          matchingBeforeTake: matching,
          selected100: Math.min(100, matching),
          canFill100,
          selectionParameters: buildSelectionParameters(combo, size),
          pages: {
            available: records.length,
            corpusRawPool: poolStats.corpusRawPool,
            vanillaFlagRows: poolStats.vanillaFlagRows,
            matchingBeforeTake: matching,
            officialNormalMenuPool: poolStats.officialNormalMenuPool,
            hardMenuPool: poolStats.hardMenuPool,
            nightmareMenuPool: poolStats.nightmareMenuPool,
            selected100: Math.min(100, matching),
            canFill100,
          },
          puzzles: selectedRecords.map(rec => makePuzzleEntry(rec, lines, sourceSha256, groupId)),
        };
        group.puzzles = Object.freeze(group.puzzles.map(p => Object.freeze(p)));
        totalSelected += group.puzzles.length;
        groups.push(Object.freeze(group));
      }
    }
    const comboEntry = {
      key: combo.displayTags,
      displayTags: combo.displayTags,
      rowMetadata: combo.rowMetadata,
      tags: combo.tags.slice(),
      menuGroup: combo.menuGroup,
      includeVanilla: combo.includeVanilla,
      shiftedIndex: combo.shiftedIndex,
      inGallery: combo.inGallery,
      aggregateKeyTemplate: combo.aggregateKeyTemplate,
      individualKeyTemplate: combo.individualKeyTemplate,
      scopes: combo.scopes,
      support: {
        supported: support.supported,
        decoderSupported: support.decoderSupported,
        runnerSupported: support.runnerSupported,
        decoderCode: support.decoderCode,
        unsupported: support.unsupported.slice(),
        unsupportedTags: support.unsupportedTags.slice(),
        runnerUnsupported: support.runnerUnsupported.slice(),
        message: support.message,
      },
      feasibility: feasibilityBySize,
      canFill100AllSizes: full100All,
    };
    combinations.push(Object.freeze(comboEntry));
    if (!support.supported) {
      unsupportedList.push(Object.freeze({
        rowMetadata: combo.rowMetadata,
        displayTags: combo.displayTags,
        tags: combo.tags.slice(),
        menuGroup: combo.menuGroup,
        scopes: combo.scopes,
        support: comboEntry.support,
        feasibility: feasibilityBySize,
      }));
    }
  }

  const full100 = combinations.filter(entry => entry.canFill100AllSizes);
  const short100 = combinations.filter(entry => !entry.canFill100AllSizes);
  const supportedCombinations = combinations.filter(entry => entry.support.supported);
  const short100Supported = short100.filter(entry => entry.support.supported);
  const totalCombinations = combinations.length;
  const groupsComplete = groups.filter(group => group.complete).length;
  const poolPairs = [];
  for (const entry of combinations) {
    for (const size of sizes) {
      poolPairs.push({rowMetadata: entry.rowMetadata, size, ...entry.feasibility[size]});
    }
  }
  const pairStats = {
    totalPairs: poolPairs.length,
    corpusRawFull100: poolPairs.filter(p => p.corpusRawPool >= 100).length,
    officialNormalFull100: poolPairs.filter(p => p.officialNormalMenuPool >= 100).length,
    manifestSelectedFull100: groups.filter(g => g.selected >= 100).length,
    vanillaAffected: poolPairs.filter(p =>
      p.officialNormalMenuPool !== p.officialNormalMenuIncludeAllVanilla).length,
    rawButNotNormalShort: poolPairs.filter(p =>
      p.corpusRawPool >= 100 && p.officialNormalMenuPool < 100).length,
    rawUnder100: poolPairs.filter(p => p.corpusRawPool < 100).length,
    rawUnder100Pairs: poolPairs.filter(p => p.corpusRawPool < 100).map(p => ({
      rowMetadata: p.rowMetadata,
      size: p.size,
      corpusRawPool: p.corpusRawPool,
      officialNormalMenuPool: p.officialNormalMenuPool,
    })),
  };
  const sn5Combo = combinations.find(entry => entry.rowMetadata === '[S][N][@c]');
  const sn5Info = sn5Combo && sn5Combo.feasibility[5] ? sn5Combo.feasibility[5] : null;
  const sn5Group = groups.find(group => group.rowMetadata === '[S][N][@c]' && group.size === 5);
  const sn5 = sn5Info ? {
    rowMetadata: '[S][N][@c]',
    size: 5,
    includeVanilla: false,
    corpusRawPool: sn5Info.corpusRawPool,
    vanillaFlagRows: sn5Info.vanillaFlagRows,
    officialNormalMenuPool: sn5Info.officialNormalMenuPool,
    officialNormalMenuIncludeAllVanilla: sn5Info.officialNormalMenuIncludeAllVanilla,
    hardMenuPool: sn5Info.hardMenuPool,
    nightmareMenuPool: sn5Info.nightmareMenuPool,
    manifestSelected: sn5Group ? sn5Group.selected : null,
    note: 'SN5 的 123 条原始无叹号行 = 23 条官方 normal 菜单池 + 100 条 hard(!) 档；vanillaFlag=0，includeVanilla 不改变计数；不得用 hard/! 行补满 normal 100。',
  } : null;
  const poolDefinitions = {
    corpusRawPool: '冻结题库中该组合+尺寸的原始无叹号题行数（不套用菜单复杂度阈值；包含 hard/nightmare 复杂度档行）',
    officialNormalMenuPool: '按 PuzzleDatabase.GetPuzzles 的 normal 阈值、shifted index、includeVanilla、demo=false、modeFlag=0 重放得到的官方无叹号 normal 菜单可玩池（matching）',
    selectedManifestPool: '本 manifest 按 countPerGroup/totalBudget 实际选中的条数（supportedOnly 时只含 supported 组合）',
    vanillaFlagRows: '原始行中 V; 前缀行数；对 extra-combination 路径 includeVanilla=true，其余 false',
    hardMenuPool: '同一组合+尺寸按官方 hard 阈值（! 档）重放得到的行数，仅供口径核对，不进入 normal 选择',
    nightmareMenuPool: '同一组合+尺寸按官方 nightmare 阈值（!! 档）重放得到的行数，仅供口径核对，不进入 normal 选择',
  };
  const manifest = {
    format: FORMAT,
    version: VERSION,
    mode: '[+]',
    source: {
      path: dataPath,
      sha256: sourceSha256,
      lineCount: lines.length,
      puzzleRows: parsed.records.length,
      clearedHeader: parsed.clearedHeader,
    },
    tier: {
      name: 'normal',
      suffix: '',
      bang: false,
      excludedSuffixes: ['!', '!!'],
      excludedTiers: ['hard', 'nightmare'],
      note: '只选择无叹号 normal 档；不创建也不混入 ! / !! 选择。',
    },
    budget: {
      countPerGroup,
      totalBudget,
      sizes: sizes.slice(),
      supportedOnly,
      requestedTargetFor100Check: 100,
    },
    menuMapping: MENU_MAPPING,
    boundary: {
      rawLinePreserved: true,
      sourceSha256Preserved: true,
      truthIncluded: false,
      solutionSummaryIncluded: false,
      evidenceIncluded: false,
      targetsIncluded: false,
      note: 'manifest 仅保留原行与来源 hash 供溯源；不写入解码真值、解摘要、总雷数证据或目标 evidence；证明输入必须由逐轮最小提示另行生成，不能从原行/答案注入。',
    },
    combinations: Object.freeze(combinations),
    groups: Object.freeze(groups),
    unsupported: Object.freeze({
      count: unsupportedList.length,
      decoderUnsupported: combinations.filter(e => !e.support.decoderSupported).length,
      runnerUnsupported: combinations.filter(e => e.support.decoderSupported && !e.support.runnerSupported).length,
      combinations: Object.freeze(unsupportedList),
      note: '不支持的组合明确列出，不退回 [V]；解码入口返回 error.code/unsupported 且 proofBoard=null。',
    }),
    feasibility: Object.freeze({
      target: 100,
      sizes: sizes.slice(),
      combinations: totalCombinations,
      full100Count: full100.length,
      short100Count: short100.length,
      full100: Object.freeze(full100.map(e => e.rowMetadata)),
      short100: Object.freeze(short100.map(e => ({
        rowMetadata: e.rowMetadata,
        menuGroup: e.menuGroup,
        supported: e.support.supported,
        support: e.support,
        perSize: Object.freeze(Object.fromEntries(Object.entries(e.feasibility).map(([size, info]) => [size, {
          available: info.available,
          corpusRawPool: info.corpusRawPool,
          vanillaFlagRows: info.vanillaFlagRows,
          matching: info.matching,
          officialNormalMenuPool: info.officialNormalMenuPool,
          hardMenuPool: info.hardMenuPool,
          nightmareMenuPool: info.nightmareMenuPool,
          canFill100: info.canFill100,
        }]))),
      }))),
      supportedCombinations: supportedCombinations.length,
      supportedFull100Count: supportedCombinations.length - short100Supported.length,
      supportedShort100: Object.freeze(short100Supported.map(e => e.rowMetadata)),
      unsupportedCombinations: unsupportedList.length,
      poolDefinitions: Object.freeze(poolDefinitions),
      pairStats: Object.freeze(pairStats),
      sn5: sn5 ? Object.freeze(sn5) : null,
    }),
    summary: {
      totalLegalCombinationsInRegistry: COMBINATIONS.length,
      combinationsAudited: totalCombinations,
      supportedCombinations: supportedCombinations.length,
      unsupportedCombinations: unsupportedList.length,
      groupCount: groups.length,
      selectedPuzzles: totalSelected,
      completeGroups: groupsComplete,
      incompleteGroups: groups.length - groupsComplete,
      sizes: sizes.slice(),
      countPerGroup,
      totalBudget,
      supportedOnly,
      full100Count: full100.length,
      short100Count: short100.length,
    },
  };
  manifest.integrity = Object.freeze({
    schema: INTEGRITY_SCHEMA,
    sha256: computeManifestIntegrity(manifest),
  });
  return Object.freeze(manifest);
}

function assertManifestNormalTier(manifest) {
  if (!manifest.tier || typeof manifest.tier !== 'object' || Array.isArray(manifest.tier)) {
    throw makeError('INVALID_MANIFEST', 'manifest.tier 缺失或不是对象');
  }
  if (manifest.tier.name !== 'normal' || manifest.tier.suffix !== '' || manifest.tier.bang !== false) {
    throw makeError('BANG_TIER_EXCLUDED',
      `manifest.tier 非 normal 无叹号档：${JSON.stringify({name: manifest.tier.name, suffix: manifest.tier.suffix, bang: manifest.tier.bang})}`);
  }
  if (manifest.tier.excludedSuffixes !== undefined &&
      (!Array.isArray(manifest.tier.excludedSuffixes) ||
       !manifest.tier.excludedSuffixes.includes('!') ||
       !manifest.tier.excludedSuffixes.includes('!!'))) {
    throw makeError('INVALID_MANIFEST', 'manifest.tier.excludedSuffixes 未明确排除 ! / !!');
  }
}

function assertManifestNormalGroup(group, where) {
  if (!group || typeof group !== 'object' || Array.isArray(group)) {
    throw makeError('INVALID_MANIFEST', `${where}: group 不是对象`);
  }
  if (group.difficulty !== 'normal' || group.tier !== 'normal' ||
      group.suffix !== '' || group.bang !== false) {
    throw makeError('BANG_TIER_EXCLUDED',
      `${where}: group 必须为 normal 无叹号档（tier=${JSON.stringify(group.tier)} difficulty=${JSON.stringify(group.difficulty)} suffix=${JSON.stringify(group.suffix)} bang=${JSON.stringify(group.bang)}）`);
  }
  for (const field of ['id', 'combo', 'key', 'rowMetadata', 'displayTags',
    'menuGroup', 'menuKey', 'aggregateMenuKey', 'galleryKey']) {
    const value = group[field];
    if (typeof value === 'string' && value.includes('!')) {
      throw makeError('BANG_TIER_EXCLUDED', `${where}: 字段 ${field} 含 !：${value}`);
    }
  }
}

function assertManifestPoolsMatch(obj, pools, where, options = {}) {
  const fields = ['corpusRawPool', 'vanillaFlagRows', 'officialNormalMenuPool', 'hardMenuPool', 'nightmareMenuPool'];
  if (options.requireAll) {
    for (const field of fields) {
      if (obj[field] === undefined) {
        throw makeError('MANIFEST_ENTRY_MISMATCH', `${where}: 缺少口径字段 ${field}`);
      }
    }
  }
  for (const field of fields) {
    if (obj[field] !== undefined && obj[field] !== pools[field]) {
      throw makeError('MANIFEST_ENTRY_MISMATCH',
        `${where}: ${field} 与冻结题库重算不一致（manifest=${JSON.stringify(obj[field])}, canonical=${JSON.stringify(pools[field])}）`);
    }
  }
}

function assertManifestUsesFrozenCanonicalRules(group, combo, size, analysis, where) {
  const expectedId = groupIdFor(combo, size);
  const expectedMenuKey = comboMenuKey(combo, size);
  const expectedAggregate = combo.menuGroup === 'base-plus' ? `[+]${size}x${size}`
    : combo.menuGroup === 'base-plus-hash' ? `[+][#]${size}x${size}` : null;
  const expectedGallery = combo.inGallery ? `${combo.displayTags}${size}x${size}` : null;
  const checks = [
    ['id', group.id, expectedId],
    ['combo', group.combo, combo.rowMetadata],
    ['key', group.key, combo.displayTags],
    ['displayTags', group.displayTags, combo.displayTags],
    ['menuGroup', group.menuGroup, combo.menuGroup],
    ['menuKey', group.menuKey, expectedMenuKey],
    ['aggregateMenuKey', group.aggregateMenuKey, expectedAggregate],
    ['galleryKey', group.galleryKey, expectedGallery],
    ['includeVanilla', group.includeVanilla, combo.includeVanilla],
    ['shiftedIndex', group.shiftedIndex, combo.shiftedIndex],
  ];
  for (const [field, actual, expected] of checks) {
    if (actual !== expected) {
      throw makeError('CANONICAL_MENU_MISMATCH',
        `${where}: ${field} 与 canonical 菜单规则不符（manifest=${JSON.stringify(actual)}, canonical=${JSON.stringify(expected)}）`);
    }
  }
  if (!Array.isArray(group.tags) || !sameJson(group.tags, combo.tags)) {
    throw makeError('CANONICAL_MENU_MISMATCH', `${where}: tags 与 canonical 组合不符`);
  }
  if (!sameJson(group.scopes, combo.scopes)) {
    throw makeError('CANONICAL_MENU_MISMATCH', `${where}: scopes 与 canonical 作用域不符`);
  }
  const support = analysis.getSupport(combo);
  if (sameJson(group.support, supportSnapshot(support)) !== true ||
      group.supported !== support.supported) {
    throw makeError('CANONICAL_MENU_MISMATCH', `${where}: support 与现有 decoder/runner 重算不符`);
  }
  if (!sameJson(group.selectionParameters, buildSelectionParameters(combo, size))) {
    throw makeError('CANONICAL_MENU_MISMATCH', `${where}: selectionParameters 与 canonical 菜单选择参数不符`);
  }
  return support;
}

function validateCombinationEntry(entry, analysis, sizes, where) {
  if (!entry || typeof entry !== 'object' || Array.isArray(entry)) {
    throw makeError('INVALID_MANIFEST', `${where}: combination 条目不是对象`);
  }
  const combo = typeof entry.rowMetadata === 'string'
    ? COMBO_BY_METADATA.get(entry.rowMetadata) || null : null;
  if (!combo) throw makeError('CANONICAL_MENU_MISMATCH', `${where}: 非法组合 ${JSON.stringify(entry.rowMetadata)}`);
  const checks = [
    ['key', entry.key, combo.displayTags],
    ['displayTags', entry.displayTags, combo.displayTags],
    ['menuGroup', entry.menuGroup, combo.menuGroup],
    ['includeVanilla', entry.includeVanilla, combo.includeVanilla],
    ['shiftedIndex', entry.shiftedIndex, combo.shiftedIndex],
    ['inGallery', entry.inGallery, combo.inGallery],
    ['aggregateKeyTemplate', entry.aggregateKeyTemplate, combo.aggregateKeyTemplate],
    ['individualKeyTemplate', entry.individualKeyTemplate, combo.individualKeyTemplate],
  ];
  for (const [field, actual, expected] of checks) {
    if (actual !== expected) {
      throw makeError('CANONICAL_MENU_MISMATCH', `${where}: ${field} 与 canonical 菜单规则不符`);
    }
  }
  if (!Array.isArray(entry.tags) || !sameJson(entry.tags, combo.tags)) {
    throw makeError('CANONICAL_MENU_MISMATCH', `${where}: tags 不符`);
  }
  if (!sameJson(entry.scopes, combo.scopes)) {
    throw makeError('CANONICAL_MENU_MISMATCH', `${where}: scopes 不符`);
  }
  const support = analysis.getSupport(combo);
  if (!sameJson(entry.support, supportSnapshot(support))) {
    throw makeError('CANONICAL_MENU_MISMATCH', `${where}: support 与 decoder/runner 重算不符`);
  }
  if (!entry.feasibility || typeof entry.feasibility !== 'object' || Array.isArray(entry.feasibility)) {
    throw makeError('INVALID_MANIFEST', `${where}: feasibility 缺失`);
  }
  const entrySizes = Object.keys(entry.feasibility).map(Number).sort((a, b) => a - b);
  if (!sameJson(entrySizes, sizes)) {
    throw makeError('INVALID_MANIFEST', `${where}: feasibility sizes 与 manifest.budget.sizes 不符`);
  }
  let allFull = true;
  for (const size of sizes) {
    const pools = analysis.getPools(combo, size);
    const info = entry.feasibility[size];
    if (!info || typeof info !== 'object' || Array.isArray(info)) {
      throw makeError('INVALID_MANIFEST', `${where}: feasibility[${size}] 缺失`);
    }
    const expectedCore = {
      available: pools.available,
      vanillaFlagged: pools.vanillaFlagged,
      matching: pools.matching,
      selected100: pools.selected100,
      canFill100: pools.canFill100,
    };
    for (const [field, expected] of Object.entries(expectedCore)) {
      if (info[field] !== expected) {
        throw makeError('MANIFEST_ENTRY_MISMATCH',
          `${where}[${size}]: ${field} 与冻结题库重算不符（manifest=${JSON.stringify(info[field])}, canonical=${JSON.stringify(expected)}）`);
      }
    }
    assertManifestPoolsMatch(info, pools, `${where}[${size}]`);
    if (info.officialNormalMenuIncludeAllVanilla !== undefined &&
        info.officialNormalMenuIncludeAllVanilla !== pools.officialNormalMenuIncludeAllVanilla) {
      throw makeError('MANIFEST_ENTRY_MISMATCH', `${where}[${size}]: includeAllVanilla 计数不符`);
    }
    if (!pools.canFill100) allFull = false;
  }
  if (entry.canFill100AllSizes !== allFull) {
    throw makeError('MANIFEST_ENTRY_MISMATCH', `${where}: canFill100AllSizes 不符`);
  }
}

function loadMixedModeManifest(manifestPath, options = {}) {
  if (options.verifyLines === false) {
    throw makeError('INVALID_OPTIONS', 'verifyLines=false 被禁止：load 必须核实原行/line/hash/tier/!/canonical 菜单规则');
  }
  const resolved = path.resolve(manifestPath);
  const raw = fs.readFileSync(resolved, 'utf8');
  let manifest;
  try {
    manifest = JSON.parse(raw);
  } catch (error) {
    throw makeError('INVALID_MANIFEST', `manifest 不是合法 JSON：${error.message}`);
  }
  if (!manifest || typeof manifest !== 'object' || Array.isArray(manifest) ||
      manifest.format !== FORMAT || !Array.isArray(manifest.groups)) {
    throw makeError('INVALID_MANIFEST', `unsupported manifest format: ${manifest && manifest.format}`);
  }
  if (manifest.mode !== undefined && manifest.mode !== '[+]') {
    throw makeError('INVALID_MANIFEST', `manifest.mode 必须为 [+]，收到 ${JSON.stringify(manifest.mode)}`);
  }
  if (!manifest.source || typeof manifest.source !== 'object' || Array.isArray(manifest.source) ||
      typeof manifest.source.sha256 !== 'string' || !/^[0-9a-f]{64}$/.test(manifest.source.sha256)) {
    throw makeError('SOURCE_SHA256_MISMATCH', 'manifest.source.sha256 缺失或不是 64 位小写十六进制 SHA-256');
  }
  const dataPath = path.resolve(options.dataPath || manifest.source.path || DEFAULT_DATA_PATH);
  const buffer = fs.readFileSync(dataPath);
  const sourceSha256 = sha256Text(buffer);
  if (manifest.source.sha256 !== sourceSha256) {
    throw makeError('SOURCE_SHA256_MISMATCH',
      `manifest source hash ${manifest.source.sha256} != ${sourceSha256} (${dataPath})`);
  }
  assertManifestNormalTier(manifest);
  if (!manifest.budget || typeof manifest.budget !== 'object' || Array.isArray(manifest.budget)) {
    throw makeError('INVALID_OPTIONS', 'manifest.budget 缺失或不是对象');
  }
  if (!Number.isInteger(manifest.budget.countPerGroup) || manifest.budget.countPerGroup < 0) {
    throw makeError('INVALID_OPTIONS',
      `manifest.budget.countPerGroup 必须是非负整数，收到 ${JSON.stringify(manifest.budget.countPerGroup)}`);
  }
  if (!Object.prototype.hasOwnProperty.call(manifest.budget, 'totalBudget') ||
      (manifest.budget.totalBudget !== null &&
       (!Number.isInteger(manifest.budget.totalBudget) || manifest.budget.totalBudget < 0))) {
    throw makeError('INVALID_OPTIONS',
      `manifest.budget.totalBudget 必须是非负整数或 null，收到 ${JSON.stringify(manifest.budget.totalBudget)}`);
  }
  if (!Array.isArray(manifest.budget.sizes)) {
    throw makeError('INVALID_OPTIONS', 'manifest.budget.sizes 必须是数组');
  }
  const budgetSizes = normalizeSizes(manifest.budget.sizes);
  if (typeof manifest.budget.supportedOnly !== 'boolean') {
    throw makeError('INVALID_OPTIONS', 'manifest.budget.supportedOnly 必须是布尔值');
  }
  const analysis = getSourceAnalysis(sourceSha256, buffer);
  const lines = analysis.lines;
  if (manifest.source.lineCount !== undefined && manifest.source.lineCount !== lines.length) {
    throw makeError('MANIFEST_ENTRY_MISMATCH', 'manifest.source.lineCount 与冻结题库不符');
  }
  if (manifest.source.puzzleRows !== undefined &&
      manifest.source.puzzleRows !== analysis.parsed.records.length) {
    throw makeError('MANIFEST_ENTRY_MISMATCH', 'manifest.source.puzzleRows 与冻结题库不符');
  }
  if (manifest.source.clearedHeader !== undefined &&
      manifest.source.clearedHeader !== analysis.parsed.clearedHeader) {
    throw makeError('MANIFEST_ENTRY_MISMATCH', 'manifest.source.clearedHeader 与冻结题库不符');
  }

  const budgetCount = manifest.budget.countPerGroup;
  const budgetTotal = manifest.budget.totalBudget;
  let remainingBudget = budgetTotal;
  let verifiedPuzzles = 0;
  let verifiedGroups = 0;
  const seenGroupIds = new Set();
  const seenPuzzleKeys = new Set();
  const seenLineNos = new Set();
  const seenTaskSigs = new Set();
  let lastComboIndex = -1;
  let lastSizeIndex = -1;

  for (let gi = 0; gi < manifest.groups.length; gi++) {
    const group = manifest.groups[gi];
    const where = `groups[${gi}]`;
    assertManifestNormalGroup(group, where);
    if (typeof group.id === 'string' && seenGroupIds.has(group.id)) {
      throw makeError('DUPLICATE_GROUP', `${where}: 重复 group.id ${group.id}`);
    }
    const combo = typeof group.rowMetadata === 'string'
      ? COMBO_BY_METADATA.get(group.rowMetadata) || null : null;
    if (!combo) {
      throw makeError('CANONICAL_MENU_MISMATCH',
        `${where}: rowMetadata 不是 canonical 154 组合之一：${JSON.stringify(group.rowMetadata)}`);
    }
    const size = group.size;
    if (!Number.isInteger(size) || size < 5 || size > 8 || !budgetSizes.includes(size)) {
      throw makeError('CANONICAL_MENU_MISMATCH',
        `${where}: size=${JSON.stringify(size)} 不在 manifest.budget.sizes=${JSON.stringify(budgetSizes)}`);
    }
    const comboIndex = COMBINATIONS.indexOf(combo);
    const sizeIndex = budgetSizes.indexOf(size);
    if (comboIndex < lastComboIndex ||
        (comboIndex === lastComboIndex && sizeIndex <= lastSizeIndex)) {
      throw makeError('MANIFEST_GROUP_ORDER_MISMATCH',
        `${where}: group 顺序不符合 canonical 组合/尺寸顺序`);
    }
    lastComboIndex = comboIndex;
    lastSizeIndex = sizeIndex;
    if (typeof group.id !== 'string' || group.id.includes('!')) {
      throw makeError('BANG_TIER_EXCLUDED', `${where}: group.id 缺失或含 !`);
    }
    if (seenGroupIds.has(group.id)) {
      throw makeError('DUPLICATE_GROUP', `${where}: 重复 group.id ${group.id}`);
    }
    seenGroupIds.add(group.id);

    const support = assertManifestUsesFrozenCanonicalRules(group, combo, size, analysis, where);
    const pools = analysis.getPools(combo, size);
    const {records, ranked} = pools;
    const matching = ranked.length;
    const selectedLimit = remainingBudget === null
      ? budgetCount
      : Math.max(0, Math.min(budgetCount, remainingBudget));
    const expectedSelectedRecords = ranked.slice(0, selectedLimit);
    const expectedSelected = expectedSelectedRecords.length;
    if (remainingBudget !== null) remainingBudget -= expectedSelected;

    if (!group.pages || typeof group.pages !== 'object' || Array.isArray(group.pages)) {
      throw makeError('INVALID_MANIFEST', `${where}: pages 缺失`);
    }
    const expectedPagesCore = {
      available: records.length,
      matchingBeforeTake: matching,
      selected100: Math.min(100, matching),
      canFill100: matching >= 100,
    };
    for (const [field, expected] of Object.entries(expectedPagesCore)) {
      if (group.pages[field] !== expected) {
        throw makeError('MANIFEST_ENTRY_MISMATCH',
          `${where}: pages.${field} 与冻结题库/canonical 选择重算不符（manifest=${JSON.stringify(group.pages[field])}, canonical=${JSON.stringify(expected)}）`);
      }
    }
    assertManifestPoolsMatch(group.pages, pools, `${where}.pages`);
    const expectedGroupFields = {
      requested: budgetCount,
      allowedByBudget: selectedLimit,
      selected: expectedSelected,
      shortfall: Math.max(0, budgetCount - expectedSelected),
      complete: expectedSelected >= budgetCount,
      matchingBeforeTake: matching,
      selected100: Math.min(100, matching),
      canFill100: matching >= 100,
    };
    for (const [field, expected] of Object.entries(expectedGroupFields)) {
      if (group[field] !== expected) {
        throw makeError('MANIFEST_ENTRY_MISMATCH',
          `${where}: ${field} 与 canonical normal 选择重算不符（manifest=${JSON.stringify(group[field])}, canonical=${JSON.stringify(expected)}）`);
      }
    }
    assertManifestPoolsMatch(group, pools, where);
    if (!Array.isArray(group.puzzles)) {
      throw makeError('INVALID_MANIFEST', `${where}: puzzles 缺失或不是数组`);
    }
    if (group.puzzles.length !== expectedSelected) {
      throw makeError('MANIFEST_ENTRY_MISMATCH',
        `${where}: puzzles 数 ${group.puzzles.length} != canonical 选中数 ${expectedSelected}`);
    }
    for (let pi = 0; pi < group.puzzles.length; pi++) {
      const puzzle = group.puzzles[pi];
      const pwhere = `${where}.puzzles[${pi}]`;
      if (!puzzle || typeof puzzle !== 'object' || Array.isArray(puzzle) ||
          typeof puzzle.rawLine !== 'string') {
        throw makeError('INVALID_MANIFEST', `${pwhere}: puzzle 条目缺失 rawLine`);
      }
      if (/!/.test(puzzle.rawLine) || /!/.test(String(puzzle.name || '')) ||
          /!/.test(String(puzzle.id || '')) || /!/.test(String(puzzle.metadata || '')) ||
          /!/.test(String(puzzle.key || ''))) {
        throw makeError('BANG_TIER_EXCLUDED', `${pwhere}: 任务条目含 !，不属于 normal 无叹号档`);
      }
      if (!Number.isInteger(puzzle.lineNo) || puzzle.lineNo < 0) {
        throw makeError('MANIFEST_ENTRY_MISMATCH', `${pwhere}: lineNo 非法`);
      }
      if (lines[puzzle.lineNo] !== puzzle.rawLine) {
        throw makeError('MANIFEST_LINE_MISMATCH',
          `${pwhere}: rawLine 与冻结题库第 ${puzzle.lineNo} 行不一致`);
      }
      if (puzzle.sourceSha256 !== sourceSha256) {
        throw makeError('PUZZLE_SOURCE_SHA_MISMATCH',
          `${pwhere}: puzzle.sourceSha256 ${JSON.stringify(puzzle.sourceSha256)} != 来源 ${sourceSha256}`);
      }
      if (puzzle.rawLineSha256 !== undefined &&
          puzzle.rawLineSha256 !== sha256Text(puzzle.rawLine)) {
        throw makeError('MANIFEST_ENTRY_MISMATCH', `${pwhere}: rawLineSha256 不匹配`);
      }
      let rec;
      try {
        rec = SL.parsePuzzleLine(puzzle.rawLine, puzzle.lineNo);
      } catch (error) {
        throw makeError('MANIFEST_ENTRY_MISMATCH',
          `${pwhere}: rawLine 解析失败：${error && error.message ? error.message : String(error)}`);
      }
      const expectedRec = expectedSelectedRecords[pi];
      if (!expectedRec) {
        throw makeError('MANIFEST_ENTRY_MISMATCH',
          `${pwhere}: 超出 canonical 选择池（非确定性选中的行）`);
      }
      const fieldChecks = [
        ['name', puzzle.name, rec.name],
        ['id', puzzle.id, rec.id],
        ['size', puzzle.size, rec.size],
        ['mines', puzzle.mines, rec.mineCount],
        ['metadata', puzzle.metadata, rec.metadata],
        ['vanillaFlag', Boolean(puzzle.vanillaFlag), Boolean(rec.vanillaFlag)],
        ['metadata/group', rec.metadata, group.rowMetadata],
        ['size/group', rec.size, group.size],
        ['lineNo/canonical', puzzle.lineNo, expectedRec.lineNo],
        ['name/canonical', puzzle.name, expectedRec.name],
        ['id/canonical', puzzle.id, expectedRec.id],
        ['size/canonical', puzzle.size, expectedRec.size],
        ['mines/canonical', puzzle.mines, expectedRec.mineCount],
        ['metadata/canonical', puzzle.metadata, expectedRec.metadata],
        ['vanillaFlag/canonical', Boolean(puzzle.vanillaFlag), Boolean(expectedRec.vanillaFlag)],
        ['rawLine/canonical', puzzle.rawLine, lines[expectedRec.lineNo]],
        ['key', puzzle.key, `${group.id}/${rec.name}`],
      ];
      for (const [field, actual, expected] of fieldChecks) {
        if (actual !== expected) {
          throw makeError('MANIFEST_ENTRY_MISMATCH',
            `${pwhere}: ${field} 与 rawLine/canonical 重算不符（manifest=${JSON.stringify(actual)}, canonical=${JSON.stringify(expected)}）`);
        }
      }
      if (seenPuzzleKeys.has(puzzle.key)) {
        throw makeError('DUPLICATE_PUZZLE', `${pwhere}: 重复 puzzle.key ${puzzle.key}`);
      }
      seenPuzzleKeys.add(puzzle.key);
      if (seenLineNos.has(puzzle.lineNo)) {
        throw makeError('DUPLICATE_TASK', `${pwhere}: 重复行任务 lineNo=${puzzle.lineNo}`);
      }
      seenLineNos.add(puzzle.lineNo);
      const taskSig = `${puzzle.lineNo}|${puzzle.name}|${rec.metadata}|${group.size}`;
      if (seenTaskSigs.has(taskSig)) {
        throw makeError('DUPLICATE_TASK', `${pwhere}: 重复任务 ${taskSig}`);
      }
      seenTaskSigs.add(taskSig);
      verifiedPuzzles++;
    }
    verifiedGroups++;
  }

  if (manifest.combinations !== undefined) {
    if (!Array.isArray(manifest.combinations)) {
      throw makeError('INVALID_MANIFEST', 'manifest.combinations 必须是数组');
    }
    let lastCombo = -1;
    const seenCombos = new Set();
    for (let ci = 0; ci < manifest.combinations.length; ci++) {
      const entry = manifest.combinations[ci];
      validateCombinationEntry(entry, analysis, budgetSizes, `combinations[${ci}]`);
      const combo = COMBO_BY_METADATA.get(entry.rowMetadata);
      const idx = COMBINATIONS.indexOf(combo);
      if (idx <= lastCombo || seenCombos.has(entry.rowMetadata)) {
        throw makeError('MANIFEST_GROUP_ORDER_MISMATCH',
          `combinations[${ci}]: 组合顺序/重复不符合 canonical 矩阵`);
      }
      lastCombo = idx;
      seenCombos.add(entry.rowMetadata);
    }
  }

  if (manifest.unsupported !== undefined) {
    if (!manifest.unsupported || typeof manifest.unsupported !== 'object' ||
        !Array.isArray(manifest.unsupported.combinations)) {
      throw makeError('INVALID_MANIFEST', 'manifest.unsupported 结构非法');
    }
    const expectedUnsupported = new Set();
    for (const combo of COMBINATIONS) {
      if (!analysis.getSupport(combo).supported) expectedUnsupported.add(combo.rowMetadata);
    }
    const seenUnsupported = new Set();
    for (let ui = 0; ui < manifest.unsupported.combinations.length; ui++) {
      const entry = manifest.unsupported.combinations[ui];
      const combo = entry && typeof entry.rowMetadata === 'string'
        ? COMBO_BY_METADATA.get(entry.rowMetadata) || null : null;
      if (!combo || !expectedUnsupported.has(combo.rowMetadata)) {
        throw makeError('CANONICAL_MENU_MISMATCH',
          `unsupported.combinations[${ui}]: 非 canonical unsupported 组合`);
      }
      if (seenUnsupported.has(combo.rowMetadata)) {
        throw makeError('DUPLICATE_TASK',
          `unsupported.combinations[${ui}]: 重复 unsupported 组合 ${combo.rowMetadata}`);
      }
      seenUnsupported.add(combo.rowMetadata);
      if (!entry.tags || !sameJson(entry.tags, combo.tags) ||
          !entry.scopes || !sameJson(entry.scopes, combo.scopes) ||
          !entry.support || !sameJson(entry.support, supportSnapshot(analysis.getSupport(combo)))) {
        throw makeError('CANONICAL_MENU_MISMATCH',
          `unsupported.combinations[${ui}]: scopes/tags/support 不符 ${combo.rowMetadata}`);
      }
    }
    if (manifest.unsupported.count !== undefined &&
        manifest.unsupported.count !== seenUnsupported.size) {
      throw makeError('MANIFEST_ENTRY_MISMATCH', 'unsupported.count 不符');
    }
  }

  if (manifest.summary !== undefined) {
    if (!manifest.summary || typeof manifest.summary !== 'object' ||
        Array.isArray(manifest.summary)) {
      throw makeError('INVALID_MANIFEST', 'manifest.summary 结构非法');
    }
    const completeGroups = manifest.groups.filter(g => g.complete).length;
    const summaryChecks = [
      ['groupCount', manifest.summary.groupCount, verifiedGroups],
      ['selectedPuzzles', manifest.summary.selectedPuzzles, verifiedPuzzles],
      ['completeGroups', manifest.summary.completeGroups, completeGroups],
      ['incompleteGroups', manifest.summary.incompleteGroups, verifiedGroups - completeGroups],
      ['countPerGroup', manifest.summary.countPerGroup, budgetCount],
      ['totalBudget', manifest.summary.totalBudget, budgetTotal],
      ['supportedOnly', manifest.summary.supportedOnly, manifest.budget.supportedOnly],
      ['sizes', manifest.summary.sizes, budgetSizes],
    ];
    for (const [field, actual, expected] of summaryChecks) {
      const same = field === 'sizes' ? sameJson(actual, expected) : actual === expected;
      if (!same) {
        throw makeError('MANIFEST_ENTRY_MISMATCH',
          `manifest.summary.${field} 与 manifest 内容/预算不符（manifest=${JSON.stringify(actual)}, canonical=${JSON.stringify(expected)}）`);
      }
    }
  }

  let integrityVerified = false;
  if (Object.prototype.hasOwnProperty.call(manifest, 'integrity')) {
    const integrity = manifest.integrity;
    if (!integrity || typeof integrity !== 'object' || Array.isArray(integrity) ||
        integrity.schema !== INTEGRITY_SCHEMA ||
        typeof integrity.sha256 !== 'string' ||
        !/^[0-9a-f]{64}$/.test(integrity.sha256)) {
      throw makeError('MANIFEST_INTEGRITY_MISMATCH', 'manifest.integrity 缺失或格式错误');
    }
    const actualIntegrity = computeManifestIntegrity(manifest);
    if (integrity.sha256 !== actualIntegrity) {
      throw makeError('MANIFEST_INTEGRITY_MISMATCH',
        `manifest.integrity 不符：声明 ${integrity.sha256}，重算 ${actualIntegrity}`);
    }
    integrityVerified = true;
  }

  return Object.freeze({
    manifest,
    manifestPath: resolved,
    manifestSha256: sha256Text(raw),
    dataPath,
    sourceSha256,
    verifiedPuzzles,
    verifiedGroups,
    integrityVerified,
    canonicalSelectionVerified: true,
  });
}

function decodeReject(base, code, message, unsupported) {
  return Object.freeze({
    ...base,
    ok: false,
    supported: false,
    code,
    message,
    unsupported: Object.freeze(Array.isArray(unsupported) && unsupported.length
      ? unsupported.slice() : [code]),
    fallbackToV: false,
    decoded: null,
    proofBoard: null,
    diagnostic: null,
  });
}

function assertDecodeNormalTier(task, options) {
  assertNoBangOptions(options);
  for (const key of ['tier', 'difficulty', 'tierName']) {
    if (task[key] !== undefined && task[key] !== 'normal') {
      throw makeError('BANG_TIER_EXCLUDED',
        `task.${key}=${JSON.stringify(task[key])} 被排除：只允许无叹号 normal 档`);
    }
  }
  for (const key of ['suffix', 'tierSuffix']) {
    if (task[key] !== undefined && task[key] !== '') {
      throw makeError('BANG_TIER_EXCLUDED',
        `task.${key}=${JSON.stringify(task[key])} 被排除：不使用 ! / !! 后缀`);
    }
  }
  if (task.bang === true || task.includeBang === true || task.allowBangTiers === true) {
    throw makeError('BANG_TIER_EXCLUDED', 'task 不允许包含 ! / !! 档');
  }
  for (const field of ['rawLine', 'name', 'id', 'metadata', 'key', 'combo', 'rowMetadata', 'menuKey', 'displayTags']) {
    const value = task[field];
    if (typeof value === 'string' && value.includes('!')) {
      throw makeError('BANG_TIER_EXCLUDED', `task.${field} 含 !，不属于 normal 无叹号档`);
    }
  }
}

function assertOptionalBudgetFields(obj, where) {
  if (!obj || typeof obj !== 'object') return;
  for (const key of ['countPerGroup', 'budgetPerGroup', 'budget', 'maxResults']) {
    if (obj[key] !== undefined &&
        (!Number.isInteger(obj[key]) || obj[key] < 0)) {
      throw makeError('INVALID_OPTIONS',
        `${where}.${key} 必须是非负整数，收到 ${JSON.stringify(obj[key])}`);
    }
  }
  if (obj.totalBudget !== undefined && obj.totalBudget !== null &&
      (!Number.isInteger(obj.totalBudget) || obj.totalBudget < 0)) {
    throw makeError('INVALID_OPTIONS',
      `${where}.totalBudget 必须是非负整数或 null，收到 ${JSON.stringify(obj.totalBudget)}`);
  }
}

function decodeMixedTask(task, options = {}) {
  const earlyBase = {
    ok: false, supported: false, fallbackToV: false, combo: null, scopes: null, source: null,
    decoded: null, proofBoard: null, diagnostic: null,
  };
  if (!task || typeof task !== 'object' || Array.isArray(task) ||
      typeof task.rawLine !== 'string') {
    return decodeReject(earlyBase, 'INVALID_TASK', '需要包含 rawLine 的任务条目');
  }
  try {
    assertDecodeNormalTier(task, options);
    assertOptionalBudgetFields(task, 'task');
    assertOptionalBudgetFields(options, 'options');
  } catch (error) {
    return decodeReject(earlyBase, error.code || 'INVALID_OPTIONS',
      error.message || String(error), [error.code || 'INVALID_OPTIONS']);
  }
  const decoder = options.decoder || Decoder;
  const dataPath = path.resolve(options.dataPath || DEFAULT_DATA_PATH);
  let buffer;
  let lines;
  let actualSourceSha256;
  try {
    buffer = fs.readFileSync(dataPath);
    actualSourceSha256 = sha256Text(buffer);
    lines = buffer.toString('utf8').split('\n');
  } catch (error) {
    return decodeReject(earlyBase, 'SOURCE_READ_FAILED',
      `无法读取来源题库 ${dataPath}：${error && error.message ? error.message : String(error)}`);
  }
  const shaPattern = /^[0-9a-f]{64}$/;
  const declaredHashes = [];
  if (task.sourceSha256 !== undefined) {
    if (typeof task.sourceSha256 !== 'string' || !shaPattern.test(task.sourceSha256)) {
      return decodeReject(earlyBase, 'SOURCE_SHA256_MISMATCH',
        `task.sourceSha256 非法：${JSON.stringify(task.sourceSha256)}`);
    }
    declaredHashes.push(task.sourceSha256);
  }
  if (options.sourceSha256 !== undefined) {
    if (typeof options.sourceSha256 !== 'string' || !shaPattern.test(options.sourceSha256)) {
      return decodeReject(earlyBase, 'SOURCE_SHA256_MISMATCH',
        `options.sourceSha256 非法：${JSON.stringify(options.sourceSha256)}`);
    }
    declaredHashes.push(options.sourceSha256);
  }
  if (!declaredHashes.length) {
    return decodeReject(earlyBase, 'SOURCE_SHA256_REQUIRED',
      'decode 必须提供并与冻结来源核对的 sourceSha256（task 或 options）');
  }
  if (task.sourceSha256 !== undefined && options.sourceSha256 !== undefined &&
      task.sourceSha256 !== options.sourceSha256) {
    return decodeReject(earlyBase, 'SOURCE_SHA256_MISMATCH',
      `task.sourceSha256 ${task.sourceSha256} != options.sourceSha256 ${options.sourceSha256}`);
  }
  if (declaredHashes.some(value => value !== actualSourceSha256)) {
    return decodeReject(earlyBase, 'SOURCE_SHA256_MISMATCH',
      `声明的 sourceSha256 与来源题库 ${dataPath} 的实际 hash ${actualSourceSha256} 不一致`);
  }
  if (!Number.isInteger(task.lineNo) || task.lineNo < 0) {
    return decodeReject(earlyBase, 'TASK_LOCATION_MISMATCH',
      'decode 必须提供有效的 task.lineNo 以核对原始行位置');
  }
  if (lines[task.lineNo] !== task.rawLine) {
    return decodeReject(earlyBase, 'TASK_LOCATION_MISMATCH',
      `task.rawLine 与来源题库第 ${task.lineNo} 行不一致`);
  }
  let record;
  try {
    record = SL.parsePuzzleLine(task.rawLine, task.lineNo);
  } catch (error) {
    return decodeReject(earlyBase, 'INVALID_TASK_LINE',
      error && error.message ? error.message : String(error));
  }
  const parsedFieldChecks = [
    ['name', task.name, record.name],
    ['id', task.id, record.id],
    ['size', task.size, record.size],
    ['mines', task.mines, record.mineCount],
    ['metadata', task.metadata, record.metadata],
    ['vanillaFlag', task.vanillaFlag === undefined ? undefined : Boolean(task.vanillaFlag), record.vanillaFlag],
  ];
  for (const [field, actual, expected] of parsedFieldChecks) {
    if (actual !== undefined && actual !== expected) {
      return decodeReject(earlyBase, 'TASK_FIELD_MISMATCH',
        `task.${field}=${JSON.stringify(actual)} 与 rawLine 解析值 ${JSON.stringify(expected)} 不一致`);
    }
  }
  if (task.lineNo !== record.lineNo) {
    return decodeReject(earlyBase, 'TASK_FIELD_MISMATCH', 'task.lineNo 与解析行号不一致');
  }
  if (task.rawLineSha256 !== undefined &&
      task.rawLineSha256 !== sha256Text(task.rawLine)) {
    return decodeReject(earlyBase, 'TASK_FIELD_MISMATCH', 'task.rawLineSha256 与 rawLine 不一致');
  }
  if (task.key !== undefined &&
      (typeof task.key !== 'string' || !task.key.endsWith(`/${record.name}`))) {
    return decodeReject(earlyBase, 'TASK_FIELD_MISMATCH',
      'task.key 与 rawLine 的 name 不一致');
  }
  const source = Object.freeze({
    lineNo: record.lineNo,
    fileLine: record.lineNo + 1,
    name: record.name,
    id: record.id,
    size: record.size,
    mines: record.mineCount,
    vanillaFlag: record.vanillaFlag,
    metadata: record.metadata,
    sourceSha256: actualSourceSha256,
    rawLineSha256: sha256Text(task.rawLine),
  });
  const combo = COMBO_BY_METADATA.get(record.metadata) || null;
  if (!combo) {
    return decodeReject({
      ...earlyBase, combo: null, scopes: null, source,
    }, 'UNSUPPORTED_COMBINATION', `不是已登记的 [+] 组合标签：${record.metadata}`);
  }
  const comboFieldChecks = [
    ['combo', task.combo, record.metadata],
    ['rowMetadata', task.rowMetadata, record.metadata],
    ['displayTags', task.displayTags, combo.displayTags],
    ['menuKey', task.menuKey, comboMenuKey(combo, record.size)],
    ['groupId', task.groupId, groupIdFor(combo, record.size)],
    ['includeVanilla', task.includeVanilla, combo.includeVanilla],
    ['shiftedIndex', task.shiftedIndex, combo.shiftedIndex],
  ];
  for (const [field, actual, expected] of comboFieldChecks) {
    if (actual !== undefined && actual !== expected) {
      return decodeReject(earlyBase, 'TASK_FIELD_MISMATCH',
        `task.${field}=${JSON.stringify(actual)} 与 canonical 菜单规则 ${JSON.stringify(expected)} 不一致`);
    }
  }
  if (task.key !== undefined && task.groupId !== undefined &&
      task.key !== `${task.groupId}/${record.name}`) {
    return decodeReject(earlyBase, 'TASK_FIELD_MISMATCH',
      'task.key 与 task.groupId/name 不一致');
  }
  const base = {
    ok: false, supported: false, fallbackToV: false, combo, scopes: combo.scopes, source,
    decoded: null, proofBoard: null, diagnostic: null,
  };
  let decoded;
  try {
    decoded = decoder.decodeLevel({
      id: record.name, encoded: record.content, N: record.size, total: record.mineCount,
    });
  } catch (error) {
    return decodeReject(base, error && error.code ? error.code : 'DECODE_FAILED',
      error && error.message ? error.message : String(error),
      Array.isArray(error && error.unsupported)
        ? error.unsupported : [error && error.code || 'DECODE_FAILED']);
  }
  const optionProblems = compareOptions(decoded.options, combo.scopes.expectedOptions);
  if (optionProblems.length) {
    return Object.freeze({
      ...base,
      code: 'RULE_IDENTITY_MISMATCH',
      message: `解码选项与组合规则作用域不一致：${optionProblems.join('；')}`,
      unsupported: Object.freeze(optionProblems),
      diagnostic: Object.freeze({options: decoded.options}),
    });
  }
  const validation = decoder.validateRunnerOptions(decoded.options);
  if (!validation.ok) {
    return Object.freeze({
      ...base,
      code: 'UNSUPPORTED_RUNNER_OPTIONS',
      message: `已解码但当前 runner 明确拒绝：${validation.unsupported.join('、')}`,
      unsupported: Object.freeze(validation.unsupported.slice()),
      diagnostic: Object.freeze({
        rows: decoded.rows.slice(),
        options: decoded.options,
        note: '保留真实解码选项作诊断，不退回 V。',
      }),
    });
  }
  const rows = decoded.rows.slice();
  const proofBoard = Object.freeze({
    rows,
    options: decoded.options,
    rulesMetadata: record.metadata,
    tags: combo.tags.slice(),
    scopes: combo.scopes,
    evidence: null,
    targets: null,
    truthIncluded: false,
    clueRowsIncluded: false,
    solutionIncluded: false,
    rawLineIncluded: false,
    note: '仅含初始盘面与规则选项；不含真值/解摘要/全线索；本轮最小 evidence 必须由 runner 另算，禁止扩大或注入答案。',
  });
  return Object.freeze({
    ok: true,
    supported: true,
    code: null,
    message: null,
    unsupported: Object.freeze([]),
    fallbackToV: false,
    combo,
    scopes: combo.scopes,
    source,
    decoded: Object.freeze({rows, options: decoded.options}),
    proofBoard,
    diagnostic: null,
  });
}

const SAMPLE_SPECS = Object.freeze([
  Object.freeze({id: 'base-q-m', rowMetadata: '[Q][M][@c]', size: 5, purpose: 'base [+] global Q + local reading M + @c coloring'}),
  Object.freeze({id: 'extra-l-m', rowMetadata: '[L][M][@c]', size: 5, purpose: 'extra combination local reading L + local reading M + @c, vanillaFlag rows'}),
  Object.freeze({id: 'promotion-c-d', rowMetadata: '[C][D]', size: 6, purpose: 'changed key condition: two global constraints, no local reading, no @c, size 6'}),
  Object.freeze({id: 'unsupported-q-hash', rowMetadata: '[Q][#][@c]', size: 5, purpose: 'global Q + local rainbow #; decoder explicit unsupported'}),
  Object.freeze({id: 'runner-unsupported-m-x', rowMetadata: '[M][X][@c]', size: 5, purpose: 'two local reading rules; decoded but runner rejects cross+multi explicitly'}),
]);

function collectRealCombinationSamples(options = {}) {
  const combos = SAMPLE_SPECS.map(spec => spec.rowMetadata);
  const sizes = [...new Set(SAMPLE_SPECS.map(spec => spec.size))].sort((a, b) => a - b);
  const manifest = buildMixedModeManifest({
    ...options,
    combos,
    sizes,
    countPerGroup: 1,
    supportedOnly: false,
    totalBudget: null,
  });
  const groupByKey = new Map(manifest.groups.map(group => [`${group.rowMetadata}:${group.size}`, group]));
  const samples = SAMPLE_SPECS.map(spec => {
    const group = groupByKey.get(`${spec.rowMetadata}:${spec.size}`);
    if (!group || !group.puzzles.length) {
      return Object.freeze({
        id: spec.id,
        rowMetadata: spec.rowMetadata,
        size: spec.size,
        purpose: spec.purpose,
        ok: false,
        code: 'NO_SELECTED_PUZZLE',
        message: '冻结题库正常档没有选出该组合样本',
        unsupported: ['NO_SELECTED_PUZZLE'],
        task: null,
        decode: null,
      });
    }
    const task = group.puzzles[0];
    const decode = decodeMixedTask(task, {sourceSha256: manifest.source.sha256});
    return Object.freeze({
      id: spec.id,
      rowMetadata: spec.rowMetadata,
      size: spec.size,
      purpose: spec.purpose,
      menuGroup: group.menuGroup,
      menuKey: group.menuKey,
      task,
      decode,
    });
  });
  const byId = new Map(samples.map(sample => [sample.id, sample]));
  return Object.freeze({
    format: 'dsh-true-plus-data-samples-v1',
    source: manifest.source,
    tier: manifest.tier,
    menuMapping: manifest.menuMapping,
    samples: Object.freeze(samples),
    promotion: Object.freeze({
      from: 'base-q-m',
      to: 'promotion-c-d',
      changedKeyConditions: Object.freeze([
        'global scope: single global Q -> two global constraints C + D',
        'local reading: M (multi) -> baseline V ordinary reading (no local reading tag)',
        'coloring modifier: @c present (M) -> absent',
        'size: 5x5 -> 6x6',
        'selection includeVanilla: false -> true',
      ]),
      summary: Object.freeze({
        fromCombos: byId.get('base-q-m')?.decode?.ok === true,
        toCombos: byId.get('promotion-c-d')?.decode?.ok === true,
      }),
    }),
    boundary: manifest.boundary,
  });
}

function summarizeManifest(manifest) {
  return {
    format: manifest.format,
    mode: manifest.mode,
    source: manifest.source,
    tier: manifest.tier,
    budget: manifest.budget,
    summary: manifest.summary,
    feasibility: manifest.feasibility,
    unsupportedCount: manifest.unsupported.count,
    unsupportedCombinations: manifest.unsupported.combinations.map(entry => ({
      rowMetadata: entry.rowMetadata,
      menuGroup: entry.menuGroup,
      decoderCode: entry.support.decoderCode,
      unsupported: entry.support.unsupported,
      message: entry.support.message,
    })),
  };
}

function main(argv = process.argv.slice(2)) {
  let dataPath = DEFAULT_DATA_PATH;
  let outPath = null;
  let countPerGroup = 100;
  let sizes = [5, 6, 7, 8];
  let supportedOnly = true;
  let totalBudget = null;
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === '--data') dataPath = argv[++i];
    else if (arg === '--out') outPath = argv[++i];
    else if (arg === '--count') countPerGroup = Number(argv[++i]);
    else if (arg === '--sizes') sizes = argv[++i].split(',').map(Number);
    else if (arg === '--total-budget') totalBudget = Number(argv[++i]);
    else if (arg === '--supported-only') supportedOnly = true;
    else if (arg === '--include-unsupported') supportedOnly = false;
    else if (arg === '--summary') {
      const manifest = buildMixedModeManifest({dataPath, countPerGroup, sizes, supportedOnly, totalBudget});
      console.log(JSON.stringify(summarizeManifest(manifest), null, 2));
      return 0;
    } else if (arg === '-h' || arg === '--help') {
      console.log('用法：node hint-tool/mixed_mode_manifest.js [--data <题库>] [--out <manifest.json>] [--count N] [--sizes 5,6,7,8] [--total-budget N] [--supported-only|--include-unsupported] [--summary]');
      return 0;
    } else {
      throw new Error(`未知参数：${arg}`);
    }
  }
  const manifest = buildMixedModeManifest({dataPath, countPerGroup, sizes, supportedOnly, totalBudget});
  if (!outPath) {
    console.log(JSON.stringify(summarizeManifest(manifest), null, 2));
    return 0;
  }
  fs.mkdirSync(path.dirname(path.resolve(outPath)), {recursive: true});
  fs.writeFileSync(outPath, JSON.stringify(manifest, null, 2) + '\n', 'utf8');
  console.log(JSON.stringify({
    out: path.resolve(outPath),
    summary: manifest.summary,
    unsupportedCount: manifest.unsupported.count,
    sourceSha256: manifest.source.sha256,
  }, null, 2));
  return 0;
}

if (require.main === module) {
  try {
    process.exitCode = main();
  } catch (error) {
    console.error(error && error.stack ? error.stack : String(error));
    process.exitCode = 1;
  }
}

module.exports = {
  FORMAT,
  VERSION,
  DEFAULT_DATA_PATH,
  FROZEN_DATA_SHA256,
  IL_SETS,
  RULE_ROLES,
  COMBINATIONS,
  MENU_MAPPING,
  SAMPLE_SPECS,
  comboFromTag,
  comboMenuKey,
  isExcludedBangRecord,
  selectionParams,
  classifyCombinationSupport,
  buildMixedModeManifest,
  loadMixedModeManifest,
  decodeMixedTask,
  collectRealCombinationSamples,
  summarizeManifest,
  main,
};
