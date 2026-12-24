'use strict';

/*
 * Decode the installed game's puzzle-file encoding into the proof-board format.
 *
 * Evidence is from the current installed assemblies without executing them:
 *   MinesweeperAnalyzer.dll:
 *     MinesweeperSolver.GetInitialState  (RVA 0x2be8)
 *     MinesweeperSolver.GetClueNumber    (RVA 0x2ea4)
 *     MinesweeperSolver.GetClueAffectedRegion (RVA 0x31d0)
 *     MinesweeperSolver.InitializeColoring (RVA 0x29e4)
 *     TapaTemplate..cctor                (RVA 0x6894)
 *   Minesweeper Variants.dll:
 *     PuzzleGrid.SwitchPuzzle            (RVA 0x11c40)
 *     PuzzleGrid.PaintCell               (RVA 0x12058)
 *
 * This module only decodes puzzle data. It does not call or request a prover.
 */

const E = require('./engine.js');
const P = require('./wall2_core.js');
const Eye = require('./eye_core.js');

const DECODED_RULES = Object.freeze([
  'V', 'C', 'D', 'Q', 'O', 'T', 'W', 'L', 'M', 'N', 'X', 'P', 'E', 'S', 'B',
]);
const DECODER_MODIFIERS = Object.freeze(['@c']);
const SUPPORTED_TAGS = new Set([...DECODED_RULES, ...DECODER_MODIFIERS]);

const OPTION_KEYS = Object.freeze([
  'conn', 'outside', 'quad', 'triple', 'domino',
  'multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e', 'snake',
  'balance', 'coloring', 'reach',
]);
const OPTION_KEY_SET = new Set(OPTION_KEYS);

/*
 * P/E/S are connected to engine, IHS and the default proof entry.
 * IHS.buildCtx and engine.encodeConstraints still reject the semantic mixtures
 * listed below.
 *
 * Keep this list explicit so a runner can skip a level instead of silently
 * interpreting P/E/S (or a rejected mixture) as vanilla.
 */
// The decoder recognizes [B], but proof/search/scanner integration is not yet
// present, so the runner-facing validation must not claim B is supported.
const RUNNER_UNSUPPORTED_FLAGS = Object.freeze(['balance']);
// The installed game initializes every Coloring entry to 0 and only fills
// checker parity for [@c]. The production runner instead hard-codes checker
// parity for weighted multi and cancellation clues. A decoded board without
// [@c] therefore cannot be passed to those runner paths without changing the
// clue meanings.
const RUNNER_CHECKER_REQUIRED_FLAGS = Object.freeze(['multi', 'cancellation']);
const RUNNER_INCOMPATIBLE_FLAGS = Object.freeze([
  Object.freeze(['wall', 'multi']),
  Object.freeze(['wall', 'liar']),
  Object.freeze(['cancellation', 'multi']),
  Object.freeze(['cancellation', 'liar']),
  Object.freeze(['cancellation', 'wall']),
  Object.freeze(['cross', 'multi']),
  Object.freeze(['cross', 'liar']),
  Object.freeze(['cross', 'wall']),
  Object.freeze(['cross', 'cancellation']),
  Object.freeze(['cross', 'domino']),
  Object.freeze(['p', 'multi']),
  Object.freeze(['p', 'liar']),
  Object.freeze(['p', 'wall']),
  Object.freeze(['p', 'cancellation']),
  Object.freeze(['p', 'cross']),
  Object.freeze(['p', 'e']),
  Object.freeze(['e', 'multi']),
  Object.freeze(['e', 'liar']),
  Object.freeze(['e', 'wall']),
  Object.freeze(['e', 'cancellation']),
  Object.freeze(['e', 'cross']),
]);

function fail(code, message, extra = {}) {
  const error = new Error(`[${code}] ${message}`);
  error.code = code;
  Object.assign(error, extra);
  return error;
}

function parseId(id) {
  if (typeof id !== 'string' || !id.trim()) {
    throw fail('INVALID_INPUT', 'id 必须是非空字符串');
  }
  const text = id.trim();
  const tags = [];
  let pos = 0;
  while (text[pos] === '[') {
    const end = text.indexOf(']', pos + 1);
    if (end < 0) throw fail('INVALID_INPUT', `id 的规则标签未闭合：${id}`);
    tags.push(text.slice(pos + 1, end));
    pos = end + 1;
  }
  if (!tags.length) {
    throw fail('INVALID_INPUT', `无法从 id 读取规则标签：${id}`);
  }
  const suffix = text.slice(pos);
  let dims = null;
  if (suffix) {
    const m = /^(\d+)x(\d+)-(\d+)-(\d+)$/.exec(suffix);
    if (!m) throw fail('INVALID_INPUT', `id 后缀格式不符：${id}`);
    dims = {
      width: Number(m[1]),
      height: Number(m[2]),
      total: Number(m[3]),
      seed: Number(m[4]),
    };
  }
  return { tags, dims };
}

function collectSupportedTags(tags) {
  const unsupported = tags.filter(tag => !SUPPORTED_TAGS.has(tag));
  if (unsupported.length) {
    throw fail(
      'UNSUPPORTED_MODE',
      `不支持的规则标签：${unsupported.map(tag => `[${tag}]`).join('、')}；当前仅支持 ${DECODED_RULES.join(',')} 与 @c`,
      { unsupported,
        supported: [...SUPPORTED_TAGS] },
    );
  }
  return new Set(tags);
}

function validateInput(input) {
  if (!input || typeof input !== 'object') {
    throw fail('INVALID_INPUT', 'decodeLevel 需要一个 {id,encoded,N,total} 对象');
  }
  const { id, encoded, N, total } = input;
  if (!Number.isInteger(N) || N <= 0) {
    throw fail('INVALID_INPUT', 'N 必须是正整数');
  }
  if (typeof encoded !== 'string') {
    throw fail('INVALID_INPUT', 'encoded 必须是逐行编码后的字符串');
  }
  if (encoded.length !== N * N) {
    throw fail(
      'INVALID_INPUT',
      `encoded 长度为 ${encoded.length}，与 N=${N} 的 ${N * N} 格不符`,
    );
  }
  if (!Number.isInteger(total) || total < 0 || total > N * N) {
    throw fail('INVALID_INPUT', 'total 必须是 0 至 N*N 的整数');
  }
  const parsedId = parseId(id);
  if (parsedId.dims) {
    if (parsedId.dims.width !== N || parsedId.dims.height !== N) {
      throw fail(
        'INVALID_INPUT',
        `id 尺寸 ${parsedId.dims.width}x${parsedId.dims.height} 与 N=${N} 不符`,
      );
    }
    if (parsedId.dims.total !== total) {
      throw fail(
        'INVALID_INPUT',
        `id 总雷数 ${parsedId.dims.total} 与 total=${total} 不符`,
      );
    }
  }
  return { id, encoded, N, total, tags: parsedId.tags };
}

function mineAt(ch) {
  // Non-paper CellHasMine: RawProblem[r,c].ToUpperInvariant() == 'F'.
  // '$' (paper mode, where lowercase cells are mines) is intentionally unsupported.
  return ch === 'f' || ch === 'F';
}

function emptyAt(ch) {
  return ch === 'q' || ch === 'Q';
}

const CLUE_GLYPHS = new Map([
  ['o', 'standard'], ['O', 'standard'],
  ['m', 'multi'], ['M', 'multi'],
  ['n', 'negative'], ['N', 'negative'],
  ['g', 'errorPlus'], ['G', 'errorPlus'],
  ['l', 'errorMinus'], ['L', 'errorMinus'],
  ['t', 'wall'], ['T', 'wall'],
  ['s', 'wall2'], ['S', 'wall2'],
  ['i', 'cave'], ['I', 'cave'],
  ['z', 'cross'], ['Z', 'cross'],
]);

function isLowerAsciiLetter(ch) {
  return ch >= 'a' && ch <= 'z';
}

function isUpperAsciiLetter(ch) {
  return ch >= 'A' && ch <= 'Z';
}

function colorAt(r, c, checker) {
  // InitializeColoring: default C# int[,] entries are zero. With [@c],
  // Coloring[r,c] = (r+c)%2. [@s] is rejected as unsupported above.
  return checker ? ((r + c) & 1) : 0;
}

function regionCells(N, r, c, crossMode) {
  if (crossMode) return E.crossRegion(N, r * N + c, 2);
  const cells = [];
  for (let dr = -1; dr <= 1; dr++) {
    for (let dc = -1; dc <= 1; dc++) {
      if (dr === 0 && dc === 0) continue;
      const rr = r + dr;
      const cc = c + dc;
      if (rr >= 0 && rr < N && cc >= 0 && cc < N) cells.push(rr * N + cc);
    }
  }
  return cells;
}

function sumPlain(cells, truth) {
  let sum = 0;
  for (const cell of cells) sum += truth[cell] ? 1 : 0;
  return sum;
}

function sumMulti(cells, truth, N, checker) {
  let sum = 0;
  for (const cell of cells) {
    if (!truth[cell]) continue;
    const r = Math.floor(cell / N);
    const c = cell % N;
    // <GetClueNumber>b__47_0: mine * (1 + Coloring[r,c]).
    sum += 1 + colorAt(r, c, checker);
  }
  return sum;
}

function sumNegative(cells, truth, N, checker, withMulti) {
  let sum = 0;
  for (const cell of cells) {
    if (!truth[cell]) continue;
    const r = Math.floor(cell / N);
    const c = cell % N;
    const color = colorAt(r, c, checker);
    // <GetClueNumber>b__47_1 (with [M]): 1 - 3*color.
    // <GetClueNumber>b__47_2 (otherwise): 1 - 2*color.
    // GetClueNumber applies Math.Abs to the total.
    sum += withMulti ? (1 - 3 * color) : (1 - 2 * color);
  }
  return Math.abs(sum);
}

function clueCode(value) {
  const code = E.clueCode(value, false);
  if (!code) {
    throw fail('DECODE_FAILED', `普通线索值 ${value} 无法编码到证明棋盘`);
  }
  return code;
}

function decodeDisplay(kind, cell, N, truth, tags) {
  const r = Math.floor(cell / N);
  const c = cell % N;
  const checker = tags.has('@c');
  const withMulti = tags.has('M');
  const crossMode = tags.has('X');

  if (kind === 'wall2') {
    // PaintCell's raw S branch draws TapaNumberCount[mask] for [P].
    // Use the cyclic group count, including the all-eight-mines case.
    return clueCode(P.clue(truth, N, cell));
  }

  if (kind === 'cave') {
    // Native raw I counts the clue itself plus the safe prefixes of four
    // orthogonal rays. Only [E] is supported here, not [E'].
    return clueCode(Eye.clue(truth, N, cell));
  }

  if (kind === 'wall') {
    // PaintCell draws TapaStrings[mask] for T. TapaTemplate..cctor builds
    // the sorted cyclic run-length string from the eight neighbours.
    const value = E.wallClue(truth, N, N, cell);
    const code = E.clueCode(value, true);
    if (!code) {
      throw fail('DECODE_FAILED', `墙线索值 ${value} 无法编码到证明棋盘`);
    }
    return code;
  }

  if (kind === 'cross') {
    return clueCode(E.crossSum(truth, N, cell, 2));
  }

  const cells = regionCells(N, r, c, crossMode);
  if (kind === 'standard') {
    return clueCode(sumPlain(cells, truth));
  }
  if (kind === 'multi') {
    return clueCode(sumMulti(cells, truth, N, checker));
  }
  if (kind === 'negative') {
    return clueCode(sumNegative(cells, truth, N, checker, withMulti));
  }

  const base = withMulti
    ? sumMulti(cells, truth, N, checker)
    : sumPlain(cells, truth);
  if (kind === 'errorPlus') {
    // G/g: GetClueNumber returns base + 1.
    return clueCode(base + 1);
  }
  if (kind === 'errorMinus') {
    // L/l: GetClueNumber returns Math.Abs(base - 1).
    return clueCode(Math.abs(base - 1));
  }
  throw fail('DECODE_FAILED', `内部线索类型未知：${kind}`);
}

function buildOptions(tags) {
  const options = {
    conn: tags.has('C'),
    outside: tags.has('O'),
    quad: tags.has('Q'),
    triple: tags.has('T'),
    domino: tags.has('D'),
    multi: tags.has('M'),
    liar: tags.has('L'),
    wall: tags.has('W'),
    cancellation: tags.has('N'),
    cross: tags.has('X'),
    p: tags.has('P'),
    e: tags.has('E'),
    snake: tags.has('S'),
    balance: tags.has('B'),
  };
  if (tags.has('@c')) options.coloring = 'checker';
  if (options.cross) options.reach = 2;
  return options;
}

function normalizeOptions(options) {
  if (!options || typeof options !== 'object' || Array.isArray(options)) {
    throw fail('INVALID_OPTIONS', 'options 必须是对象');
  }
  const errors = [];
  for (const key of Object.keys(options)) {
    if (!OPTION_KEY_SET.has(key)) {
      errors.push(`未知选项 ${key}`);
    }
  }
  for (const key of OPTION_KEYS) {
    if (key === 'coloring' || key === 'reach' || options[key] === undefined) continue;
    if (typeof options[key] !== 'boolean') {
      errors.push(`选项 ${key} 必须是布尔值`);
    }
  }
  if (options.coloring !== undefined && options.coloring !== 'checker') {
    errors.push(`当前只支持 coloring='checker'，收到 ${JSON.stringify(options.coloring)}`);
  }
  if (options.reach !== undefined && (!Number.isInteger(options.reach) || options.reach !== 2)) {
    errors.push(`当前 [X] 只支持 reach=2，收到 ${JSON.stringify(options.reach)}`);
  }
  return errors;
}

/*
 * Validate the decoded options against current production runner support.
 * Returns {ok, unsupported, errors}. It never downgrades a rule to vanilla.
 */
function validateRunnerOptions(options) {
  let errors;
  try {
    errors = normalizeOptions(options);
  } catch (error) {
    return {
      ok: false,
      unsupported: ['invalid-options'],
      errors: [error.message],
    };
  }
  const unsupported = [];
  for (const flag of RUNNER_UNSUPPORTED_FLAGS) {
    if (options && options[flag] === true) unsupported.push(flag);
  }
  for (const flag of RUNNER_CHECKER_REQUIRED_FLAGS) {
    if (options && options[flag] === true && options.coloring !== 'checker') {
      unsupported.push(`${flag}-without-checker`);
    }
  }
  for (const pair of RUNNER_INCOMPATIBLE_FLAGS) {
    if (options && pair.every(flag => options[flag] === true)) {
      unsupported.push(pair.join('+'));
    }
  }
  if (errors.length) unsupported.push('invalid-options');
  return {
    ok: unsupported.length === 0,
    unsupported,
    errors,
  };
}

function assertRunnerOptions(options) {
  const result = validateRunnerOptions(options);
  if (!result.ok) {
    throw fail(
      'UNSUPPORTED_RUNNER_OPTIONS',
      `当前 runner 不能执行这些解码选项：${result.unsupported.join('、')}`,
      result,
    );
  }
  return result;
}

function decodeLevel({ id, encoded, N, total } = {}) {
  const input = validateInput({ id, encoded, N, total });
  const tags = collectSupportedTags(input.tags);
  const options = buildOptions(tags);
  const readingConflicts = RUNNER_INCOMPATIBLE_FLAGS
    .filter(pair => (pair[0] === 'p' || pair[0] === 'e') &&
      pair.every(flag => options[flag] === true))
    .map(pair => pair.join('+'));
  if (readingConflicts.length) {
    throw fail(
      'UNSUPPORTED_MODE',
      `[P]/[E] 不能与不同数字语义同时解释线索：${readingConflicts.join('、')}`,
      { unsupported: readingConflicts },
    );
  }

  const truth = new Uint8Array(N * N);
  for (let cell = 0; cell < truth.length; cell++) {
    const ch = encoded[cell];
    const kind = CLUE_GLYPHS.get(ch);
    // P/E each describe one reading mode for the whole board. Their raw
    // glyphs must agree with the tag, including on hidden lowercase clues.
    for (const [flag, expectedKind, tag] of [['p', 'wall2', 'P'], ['e', 'cave', 'E']]) {
      if ((kind === expectedKind && !options[flag]) ||
          (options[flag] && kind && kind !== expectedKind)) {
        throw fail(
          'UNSUPPORTED_CLUE_GLYPH',
          `[${tag}] 标签与线索字形 ${JSON.stringify(ch)} 不一致`,
          { cell, ch },
        );
      }
    }
    if (mineAt(ch)) {
      truth[cell] = 1;
    } else if (emptyAt(ch) || CLUE_GLYPHS.has(ch)) {
      truth[cell] = 0;
    } else {
      throw fail(
        'UNSUPPORTED_CLUE_GLYPH',
        `第 ${Math.floor(cell / N)} 行第 ${cell % N} 列含当前规则无法解释的字符 ${JSON.stringify(ch)}`,
        { cell, ch },
      );
    }
  }

  let mines = 0;
  for (let i = 0; i < truth.length; i++) mines += truth[i];
  if (mines !== total) {
    throw fail(
      'MINE_COUNT_MISMATCH',
      `编码中真雷数为 ${mines}，与 total=${total} 不符`,
      { mines, total },
    );
  }

  const initialGrid = Array.from({ length: N }, () => Array(N).fill('.'));
  const fullGrid = Array.from({ length: N }, () => Array(N).fill('.'));

  for (let cell = 0; cell < truth.length; cell++) {
    const ch = encoded[cell];
    const r = Math.floor(cell / N);
    const c = cell % N;

    if (mineAt(ch)) {
      fullGrid[r][c] = 'F';
      if (ch === 'F') initialGrid[r][c] = 'F';
      continue;
    }

    if (emptyAt(ch)) {
      // q is hidden safe blank; Q is initially revealed safe blank. Both display '?'.
      fullGrid[r][c] = '?';
      if (ch === 'Q') initialGrid[r][c] = '?';
      continue;
    }

    const kind = CLUE_GLYPHS.get(ch);
    const display = decodeDisplay(kind, cell, N, truth, tags);
    fullGrid[r][c] = display;

    // GetInitialState turns every lowercase a-z (and '1'..'9') into '#'.
    // Upper-case clue glyphs remain visible. Initial visible clues are rendered
    // with the same GetClueNumber rule as opened clues.
    if (isUpperAsciiLetter(ch)) {
      initialGrid[r][c] = display;
    }
  }

  return {
    rows: initialGrid.map(row => row.join('')),
    clueRows: fullGrid.map(row => row.join('')),
    truth,
    options,
  };
}

module.exports = {
  decodeLevel,
  validateRunnerOptions,
  assertRunnerOptions,
  DECODED_RULES,
  DECODER_MODIFIERS,
  RUNNER_UNSUPPORTED_FLAGS,
  RUNNER_CHECKER_REQUIRED_FLAGS,
  RUNNER_INCOMPATIBLE_FLAGS,
};
