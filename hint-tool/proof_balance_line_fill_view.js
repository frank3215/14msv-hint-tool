/*
 * Reader-facing cards for a complete [B] line-fill chain.
 *
 * One complete board line fixes the common row/column mine count.  A count
 * subgroup on another line already contains all mines needed by that line,
 * so every remaining unknown cell on the line is empty.
 *
 * The view reads only published replay facts and renders through the common
 * proof writer.  It recognizes the structural relation, not a sample id,
 * coordinate, board layout, fixed line count, or direction.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(
      require('./proof_core.js'),
      require('./proof_view.js'),
      require('./proof_balance_count_source.js')
    );
  } else {
    root.HintProofBalanceLineFillView = factory(
      root.HintProofCore,
      root.HintProofView,
      root.HintProofBalanceCountSource
    );
  }
})(typeof self !== 'undefined' ? self : this, function (Core, View, Source) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const LINE_OP = Source.OP;
  const COMPARE_OP = 'count.compare';
  const UPPER_OP = 'n.difference-upper-bound';
  const FILL_OP = 'count.fill';
  const BANNED = /名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|坐标|undefined|NaN|\u0001|\u0002/;
  const fail = message => { throw new Error('B 整线排空图卡：' + message); };

  const sorted = cells => Array.from(cells).sort((a, b) => a - b);
  const uniqueSorted = cells => sorted(new Set(cells));
  const stable = value => value === null || typeof value !== 'object' ? JSON.stringify(value)
    : Array.isArray(value) ? '[' + value.map(stable).join(',') + ']'
      : '{' + Object.keys(value).sort().map(key =>
        JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  const same = (a, b) => stable(a) === stable(b);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const stripHtml = value => String(value).replace(/<[^>]*>/g, '');
  const stateOf = (value, n, label) => {
    if (!Array.isArray(value) && !ArrayBuffer.isView(value))
      fail(label + '不是状态数组');
    const out = Array.from(value);
    if (out.length !== n || out.some(v => v !== UNK && v !== SAFE && v !== MINE))
      fail(label + '含非法格值');
    return out;
  };
  const normalizeRef = ref => {
    if (!ref || typeof ref !== 'object') return ref;
    if (ref.kind === 'prop' || ref.kind === undefined && Number.isInteger(ref.id))
      return { kind: 'prop', scope: ref.scope, id: ref.id };
    if (ref.kind === 'bound' && Number.isInteger(ref.id))
      return { kind: 'bound', scope: ref.scope, id: ref.id };
    return { ...ref };
  };
  const refKey = ref => {
    const normalized = normalizeRef(ref);
    if (!normalized || !['prop', 'bound'].includes(normalized.kind)) return null;
    return JSON.stringify([normalized.kind, normalized.scope, normalized.id]);
  };
  const asEntries = input => {
    if (!input) return null;
    if (Array.isArray(input)) return input;
    if (Array.isArray(input.steps)) return input.steps;
    if (Array.isArray(input.trace?.steps)) return input.trace.steps;
    return input.step ? [input] : null;
  };
  const recordProp = fact => {
    if (fact.kind === 'prop') return fact.content;
    if (fact.kind === 'bound') return { theory: 'count', body: structuredClone(fact.content) };
    return null;
  };

  function readReplay(proof, traceOrEntries) {
    if (!proof || proof.version !== 2 || proof.balance !== true ||
        ['multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e'].some(kind => proof[kind] === true) ||
        !Number.isInteger(proof.N) || proof.N < 1 ||
        !Core.validRows(proof.N, proof.rows, false) ||
        !Array.isArray(proof.clues) ||
        !Core.validTarget(proof.target, proof.N * proof.N))
      fail('需要带 balance:true、授权线索和目标的 v2 证明');
    const N = proof.N, n = N * N;
    const initial = Array.from(Core.parseRows(N, proof.rows, false));
    if (Core.clueEvidenceError(N, proof.rows, initial, proof.clues,
      false, false, false, false, false))
      fail('授权线索与盘面不符');
    const entries = asEntries(traceOrEntries);
    if (!entries?.length) fail('需要真实 replay 的步骤记录');
    const scope = entries[0]?.scope ?? 'root';
    if (proof.root?.scope !== undefined && proof.root.scope !== scope)
      fail('证明根作用域与重放记录不一致');

    const published = new Map();
    const records = [];
    const infoByEntry = new Map();
    let expected = initial.slice();
    for (const entry of entries) {
      const step = entry?.step;
      if (!step || step.kind !== 'operator' || !Array.isArray(step.claims) ||
          !step.claims.length)
        fail('重放记录不是原子算子步骤');
      if (entry.version !== 2) fail('重放记录不是 v2 步骤');
      if (entry.scope !== scope) fail('重放步骤不在同一作用域');
      if (Array.isArray(entry.children) && entry.children.length)
        fail('整线排空图卡不接受分支步骤');
      const before = stateOf(entry.before, n, '重放前状态');
      if (!same(before, expected)) fail('重放步骤的前后状态不连续');
      if (!Array.isArray(entry.premises)) fail('重放记录缺少已解析前提');
      if (!Array.isArray(entry.facts) || !entry.facts.length)
        fail('重放步骤没有发表事实');
      if (Array.isArray(step.premises)) {
        if (step.premises.length !== entry.premises.length)
          fail('证书前提与重放前提数量不一致');
        for (let i = 0; i < entry.premises.length; i++)
          if (!same(normalizeRef(step.premises[i]),
            normalizeRef(entry.premises[i]?.ref)))
            fail('证书前提与重放前提引用不一致');
      }

      const resolved = [];
      for (const item of entry.premises) {
        const ref = normalizeRef(item?.ref);
        if (!ref) fail('前提引用无效');
        if (ref.kind === 'total') fail('整线排空图卡不读取总雷数');
        if (ref.kind === 'clue') {
          const clue = proof.clues.find(q => q.cell === ref.cell &&
            (ref.value === undefined || q.value === ref.value));
          if (!clue) fail('前提引用了证据之外的线索');
          resolved.push({ kind: 'clue', clue });
          continue;
        }
        if (!['prop', 'bound'].includes(ref.kind))
          fail('前提引用不是已发表命题');
        const prior = published.get(refKey(ref));
        if (!prior) fail('步骤前提尚未发表');
        if (item.prop && !same(item.prop, prior.prop))
          fail('前提命题与已发表内容不一致');
        if (item.fact && prior.prop.theory === 'count' &&
            !same(item.fact, prior.prop.body))
          fail('前提计数与已发表内容不一致');
        resolved.push(prior);
      }

      const own = [];
      for (const fact of entry.facts) {
        if (!fact || !Number.isInteger(fact.id)) fail('发表事实缺少编号');
        if (fact.scope !== scope) fail('发表事实不在当前作用域');
        const prop = recordProp(fact);
        if (!prop) continue;
        const key = refKey({ kind: fact.kind, scope: fact.scope, id: fact.id });
        if (published.has(key)) fail('同一条事实被重复发表');
        const record = {
          ref: { kind: fact.kind, scope: fact.scope, id: fact.id },
          key,
          prop: structuredClone(prop),
          entry,
          index: entry.index ?? records.length,
        };
        published.set(key, record);
        records.push(record);
        own.push(record);
      }
      if (!own.length) fail('重放步骤没有可引用的已发表命题');
      for (const claim of step.claims) {
        const fact = entry.facts.find(item => item?.kind === 'prop' &&
          item.scope === scope && item.id === claim.id);
        if (!fact || !same(fact.content, claim.prop))
          fail('结论未在重放中发表');
      }
      infoByEntry.set(entry, { entry, before, resolved, records: own });
      expected = stateOf(entry.after, n, '重放后状态');
    }
    return {
      entries, records, published, infoByEntry, initial, scope, N, n,
      clues: proof.clues,
    };
  }

  function ancestors(record, replay) {
    const seenRecords = new Set();
    const seenEntries = new Set();
    const stack = [record];
    while (stack.length) {
      const current = stack.pop();
      if (!current?.entry || seenEntries.has(current.entry)) continue;
      seenEntries.add(current.entry);
      const info = replay.infoByEntry.get(current.entry);
      for (const premise of info?.resolved || []) {
        if (premise?.entry && !seenRecords.has(premise.key)) {
          seenRecords.add(premise.key);
          stack.push(premise);
        }
      }
    }
    return seenEntries;
  }

  function normalizeCountLike(record) {
    const prop = record?.prop, body = prop?.body;
    if (!prop || !body || body.side !== 'exact') return null;
    if (prop.theory === 'count') {
      if (!Array.isArray(body.cells) || !body.cells.length ||
          !Number.isInteger(body.value) || body.value < 0 ||
          body.value > body.cells.length) return null;
      const cells = sorted(body.cells);
      if (!sameCells(cells, body.cells) || new Set(cells).size !== cells.length)
        return null;
      return { cells, value: body.value, coeff: 1 };
    }
    if (prop.theory !== 'color-difference' ||
        !Array.isArray(body.positive) || !Array.isArray(body.negative) ||
        !Number.isInteger(body.value)) return null;
    const positive = sorted(body.positive), negative = sorted(body.negative);
    if (!sameCells(positive, body.positive) || !sameCells(negative, body.negative) ||
        new Set(positive).size !== positive.length ||
        new Set(negative).size !== negative.length ||
        positive.some(cell => negative.includes(cell))) return null;
    if (positive.length && !negative.length && body.value >= 0 &&
        body.value <= positive.length)
      return { cells: positive, value: body.value, coeff: 1 };
    if (negative.length && !positive.length && body.value <= 0 &&
        -body.value <= negative.length)
      return { cells: negative, value: -body.value, coeff: -1 };
    return null;
  }

  function directClueLeaf(proof, record) {
    const entry = record?.entry;
    if (entry?.step?.op !== 'count.source' ||
        record.prop?.theory !== 'count' ||
        record.prop.body?.side !== 'exact') return null;
    const cluePremises = (entry.premises || []).filter(item =>
      normalizeRef(item?.ref)?.kind === 'clue');
    if (cluePremises.length !== 1) return null;
    const ref = normalizeRef(cluePremises[0].ref);
    const clue = proof.clues.find(q => q.cell === ref.cell &&
      (ref.value === undefined || q.value === ref.value));
    if (!clue) fail('计数来源引用了证据之外的线索');
    const before = stateOf(entry.before, proof.N * proof.N, '计数来源前状态');
    if (before[clue.cell] !== SAFE) fail('线索格在计数前不是安全格');
    const adj = Core.buildAdj(proof.N)[clue.cell] || [];
    const cells = sorted(adj.filter(cell => before[cell] === UNK));
    const knownFlags = adj.filter(cell => before[cell] === MINE).length;
    const value = clue.value - knownFlags;
    if (!cells.length || value < 0 || value > cells.length ||
        !sameCells(cells, sorted(record.prop.body.cells)) ||
        record.prop.body.value !== value)
      fail('线索计数与重放前状态不一致');
    return {
      cells, value, clue, record,
    };
  }

  function leafFor(record, normalized, proof) {
    const clueLeaf = directClueLeaf(proof, record);
    if (clueLeaf) {
      if (!sameCells(clueLeaf.cells, normalized.cells) ||
          clueLeaf.value !== normalized.value)
        fail('线索计数与已发表计数不一致');
      return clueLeaf;
    }
    return { cells: normalized.cells.slice(), value: normalized.value, clue: null, record };
  }

  function validLeafUnion(result, normalized) {
    if (!result || !Array.isArray(result.leaves) || !result.leaves.length)
      return false;
    const seen = new Set();
    let total = 0;
    for (const leaf of result.leaves) {
      if (!Array.isArray(leaf.cells) || !leaf.cells.length ||
          !Number.isInteger(leaf.value) || leaf.value < 0 ||
          leaf.value > leaf.cells.length || !sameCells(leaf.cells, sorted(leaf.cells)))
        return false;
      for (const cell of leaf.cells) {
        if (seen.has(cell)) return false;
        seen.add(cell);
      }
      total += leaf.value;
    }
    return sameCells(sorted(seen), normalized.cells) && total === normalized.value &&
      result.coeff === normalized.coeff;
  }

  function decompose(record, proof, depth = 0) {
    const normalized = normalizeCountLike(record);
    if (!normalized) return null;
    const entry = record.entry, step = entry.step;
    if (depth < 16 && step.op === COMPARE_OP) {
      const signs = step.args?.signs;
      const info = proof.infoByEntry.get(entry);
      if (Array.isArray(signs) && Array.isArray(info?.resolved) &&
          signs.length === info.resolved.length && signs.length > 1 &&
          signs.every(sign => sign === 1 || sign === -1) &&
          info.resolved.every(item => item?.prop)) {
        const leaves = [];
        let ok = true;
        for (let i = 0; i < info.resolved.length; i++) {
          const prior = info.resolved[i];
          const priorNorm = normalizeCountLike(prior);
          if (!priorNorm || signs[i] * priorNorm.coeff !== normalized.coeff) {
            ok = false;
            break;
          }
          const part = decompose(prior, proof, depth + 1);
          if (!part || part.coeff !== priorNorm.coeff) {
            ok = false;
            break;
          }
          leaves.push(...part.leaves);
        }
        const result = ok ? { coeff: normalized.coeff, leaves } : null;
        if (validLeafUnion(result, normalized)) return result;
      }
    }
    if (depth < 16 && step.op === 'count.sum' &&
        record.prop.theory === 'count' && record.prop.body?.side === 'exact') {
      const info = proof.infoByEntry.get(entry);
      if (Array.isArray(info?.resolved) && info.resolved.length > 1 &&
          info.resolved.every(item => item?.prop)) {
        const leaves = [];
        let ok = normalized.coeff === 1;
        for (const prior of info.resolved) {
          const priorNorm = normalizeCountLike(prior);
          if (!priorNorm || priorNorm.coeff !== 1) {
            ok = false;
            break;
          }
          const part = decompose(prior, proof, depth + 1);
          if (!part || part.coeff !== 1) {
            ok = false;
            break;
          }
          leaves.push(...part.leaves);
        }
        const result = ok ? { coeff: 1, leaves } : null;
        if (validLeafUnion(result, normalized)) return result;
      }
    }
    return {
      coeff: normalized.coeff,
      leaves: [leafFor(record, normalized, proof)],
    };
  }

  function analyzeLine(proof, record) {
    const entry = record.entry, step = entry.step;
    if (step.op !== LINE_OP || record.prop?.theory !== 'color-difference')
      fail('线差步骤类型不符');
    const args = step.args;
    if (!args || !args.a || !args.b) fail('线差步骤缺少两条线');
    const lineOf = line => {
      if (!line || !['row', 'column'].includes(line.kind) ||
          !Number.isInteger(line.index) || line.index < 0 || line.index >= proof.N)
        fail('线参数无效');
      return { kind: line.kind, index: line.index,
        cells: Source.lineCells(proof.N, line.kind, line.index) };
    };
    const A = lineOf(args.a), B = lineOf(args.b);
    if (A.kind === B.kind && A.index === B.index) fail('线差比较了同一条线');
    const shared = new Set(A.cells.filter(cell => B.cells.includes(cell)));
    const before = stateOf(entry.before, proof.N * proof.N, '线差前状态');
    const positive = sorted(A.cells.filter(cell =>
      before[cell] === UNK && !shared.has(cell)));
    const negative = sorted(B.cells.filter(cell =>
      before[cell] === UNK && !shared.has(cell)));
    const flagsA = A.cells.filter(cell => before[cell] === MINE).length;
    const flagsB = B.cells.filter(cell => before[cell] === MINE).length;
    const value = flagsB - flagsA;
    const body = record.prop.body;
    if (body.side !== 'exact' || body.value !== value ||
        !sameCells(sorted(body.positive), positive) ||
        !sameCells(sorted(body.negative), negative))
      fail('线差结论与重放前盘面不符');

    const fixedA = A.cells.every(cell => before[cell] !== UNK);
    const fixedB = B.cells.every(cell => before[cell] !== UNK);
    if (fixedA === fixedB) fail('需要恰有一条整线已经完全定格');
    const fixedLine = fixedA ? A : B;
    const otherLine = fixedA ? B : A;
    const fixedFlags = fixedA ? flagsA : flagsB;
    const otherFlags = fixedA ? flagsB : flagsA;
    const need = fixedFlags - otherFlags;
    if (fixedFlags <= 0 || need <= 0) fail('已知雷数不能确定待排空的雷数');
    if (fixedB) {
      if (positive.length !== otherLine.cells.filter(cell => before[cell] === UNK).length ||
          negative.length || value !== need)
        fail('已定整线没有给出另一条线的全部未知格雷数');
    } else {
      if (negative.length !== otherLine.cells.filter(cell => before[cell] === UNK).length ||
          positive.length || value !== -need)
        fail('已定整线没有给出另一条线的全部未知格雷数');
    }
    return {
      record, entry, before, A, B, fixedLine, otherLine,
      fixedFlags, otherFlags, need,
      rawSign: fixedB ? 1 : -1,
      unknown: sorted(otherLine.cells.filter(cell => before[cell] === UNK)),
      positive, negative, value,
    };
  }

  function analyze(proof, traceOrEntries) {
    let replay, plan;
    try {
      replay = readReplay(proof, traceOrEntries);
      if (proof.target.value !== SAFE) return null;
      const target = proof.target;
      const finalEntry = replay.entries.at(-1);
      const finalInfo = replay.infoByEntry.get(finalEntry);
      if (!finalInfo || finalEntry.step.op !== FILL_OP) return null;

      // The cards may compress preparation steps, but only the final fill
      // step may change the board state.
      for (const entry of replay.entries.slice(0, -1)) {
        const info = replay.infoByEntry.get(entry);
        if (!info || !same(info.before, stateOf(entry.after, replay.n, '中间步骤后状态')))
          return null;
      }

      const finalBooleans = finalInfo.records.filter(record =>
        record.prop?.theory === 'bool' && record.prop.body?.val === SAFE);
      if (!finalBooleans.length ||
          finalInfo.records.length !== finalBooleans.length)
        return null;
      const remainder = sorted(finalBooleans.map(record => record.prop.body.cell));
      if (!remainder.includes(target.cell) ||
          new Set(remainder).size !== remainder.length ||
          finalEntry.step.claims.length !== remainder.length)
        return null;

      const assignments = new Map(finalInfo.before.map((value, cell) =>
        [cell, finalEntry.after[cell]]));
      for (const cell of remainder)
        if (finalInfo.before[cell] !== UNK || assignments.get(cell) !== SAFE)
          return null;
      for (let cell = 0; cell < replay.n; cell++)
        if (!remainder.includes(cell) &&
            assignments.get(cell) !== finalInfo.before[cell])
          return null;

      if (finalInfo.resolved.length !== 1) return null;
      const upper = finalInfo.resolved[0];
      if (!upper?.entry || upper.entry.step.op !== UPPER_OP ||
          upper.prop?.theory !== 'count' || upper.prop.body?.side !== 'max' ||
          upper.prop.body.value !== 0 ||
          !sameCells(sorted(upper.prop.body.cells), remainder))
        return null;
      const upperInfo = replay.infoByEntry.get(upper.entry);
      if (!upperInfo || upperInfo.resolved.length !== 1) return null;
      const comparison = upperInfo.resolved[0];
      if (!comparison?.entry || comparison.entry.step.op !== COMPARE_OP ||
          comparison.prop?.theory !== 'color-difference' ||
          comparison.prop.body?.side !== 'exact' ||
          comparison.prop.body.value !== 0)
        return null;
      const compareInfo = replay.infoByEntry.get(comparison.entry);
      if (!compareInfo || compareInfo.resolved.length !== 2)
        return null;
      const signs = comparison.entry.step.args?.signs;
      if (!Array.isArray(signs) || signs.length !== 2 ||
          signs.some(sign => sign !== 1 && sign !== -1))
        return null;

      const lineIndex = compareInfo.resolved.findIndex(record =>
        record?.entry?.step?.op === LINE_OP);
      const countIndex = compareInfo.resolved.findIndex((record, index) =>
        index !== lineIndex &&
        (record?.prop?.theory === 'count' || record?.prop?.theory === 'color-difference'));
      if (lineIndex < 0 || countIndex < 0 || lineIndex === countIndex)
        return null;
      const lineRecord = compareInfo.resolved[lineIndex];
      const countRecord = compareInfo.resolved[countIndex];
      const line = analyzeLine(proof, lineRecord);
      const countNorm = normalizeCountLike(countRecord);
      if (!countNorm || countNorm.value <= 0 ||
          countNorm.value !== line.need)
        return null;
      const countCoeff = signs[countIndex] * countNorm.coeff;
      const lineCoeff = signs[lineIndex] * line.rawSign;
      if (countCoeff + lineCoeff !== 0) return null;
      const sourceCells = countNorm.cells;
      if (!sourceCells.length || sourceCells.some(cell => !line.unknown.includes(cell)))
        return null;
      const expectedRemainder = line.unknown.filter(cell => !sourceCells.includes(cell));
      if (!expectedRemainder.length ||
          !sameCells(expectedRemainder, remainder))
        return null;

      // Recompute the compare result from the two exact relations and check
      // that every cell of the source subgroup cancels, leaving only the
      // other line's remaining unknown cells.
      const weights = new Map();
      const add = (cell, delta) => weights.set(cell, (weights.get(cell) || 0) + delta);
      for (const cell of sourceCells) add(cell, signs[countIndex] * countNorm.coeff);
      for (const cell of sorted(lineRecord.prop.body.positive))
        add(cell, signs[lineIndex]);
      for (const cell of sorted(lineRecord.prop.body.negative))
        add(cell, -signs[lineIndex]);
      let sum = signs[countIndex] * countNorm.coeff * countNorm.value +
        signs[lineIndex] * lineRecord.prop.body.value;
      for (const cell of sourceCells)
        if ((weights.get(cell) || 0) !== 0) return null;
      for (const cell of remainder)
        if ((weights.get(cell) || 0) !== lineCoeff) return null;
      for (const [cell, weight] of weights)
        if (!sourceCells.includes(cell) && !remainder.includes(cell) && weight !== 0)
          return null;
      if (sum !== 0 || sum !== comparison.prop.body.value) return null;
      const expectedPositive = sorted([...weights].filter(([, w]) => w === 1).map(([c]) => c));
      const expectedNegative = sorted([...weights].filter(([, w]) => w === -1).map(([c]) => c));
      if (!sameCells(expectedPositive, sorted(comparison.prop.body.positive)) ||
          !sameCells(expectedNegative, sorted(comparison.prop.body.negative)))
        return null;

      const decomposed = decompose(countRecord, replay) || {
        coeff: countNorm.coeff,
        leaves: [leafFor(countRecord, countNorm, proof)],
      };
      if (!validLeafUnion(decomposed, countNorm)) return null;
      // Other derived counts need their own displayed derivation.
      if (!decomposed.leaves.every(part => part.clue)) return null;

      plan = {
        kind: 'line-fill',
        target,
        fixedLine: line.fixedLine,
        otherLine: line.otherLine,
        fixedFlags: line.fixedFlags,
        otherFlags: line.otherFlags,
        need: line.need,
        sourceCells,
        sourceParts: decomposed.leaves,
        remainder,
        finalRecord: finalBooleans.find(record => record.prop.body.cell === target.cell) || finalBooleans[0],
        finalRecords: finalBooleans,
        lineRecord,
        countRecord,
        comparisonRecord: comparison,
        upperRecord: upper,
        lineEntry: line.entry,
        finalEntry,
        entries: replay.entries,
        records: replay.records,
        published: replay.published,
      };

      const explained = new Set();
      const cardRefs = [
        [lineRecord.ref],
        [countRecord.ref, lineRecord.ref, comparison.ref, upper.ref, ...finalBooleans.map(r => r.ref)],
      ];
      for (const refs of cardRefs) for (const ref of refs) {
        const record = replay.published.get(refKey(ref));
        if (!record) return null;
        for (const entry of ancestors(record, replay)) explained.add(entry);
      }
      if (replay.entries.some(entry => !explained.has(entry))) return null;
    } catch (error) {
      if (typeof process !== 'undefined' && process.env?.HINT_B_LINE_FILL_VIEW_DEBUG)
        console.error('B line-fill view:', error.message);
      return null;
    }
    return plan;
  }

  function lineWord(line) {
    return line.kind === 'row' ? '横行' : '竖列';
  }

  function namedGroup(api, cells) {
    return cells.length === 1 ? api.letter(cells[0]) : api.group(cells);
  }

  function render(proof, traceOrEntries, options = {}) {
    const info = analyze(proof, traceOrEntries);
    if (!info) return null;
    const writer = options.writer || View.createProofWriter(proof);
    const target = info.target.cell;
    const orderRemainder = [target, ...info.remainder.filter(cell => cell !== target)];
    const fixedLine = sorted(info.fixedLine.cells);
    const sourceCells = sorted(info.sourceCells);
    const remainder = sorted(info.remainder);
    const otherWord = lineWord(info.otherLine);
    const firstNumber = Number.isInteger(options.number) ? options.number : 1;
    const scope = options.scope || info.lineEntry.scope || 'root';
    const reservedLine = [{ cells: fixedLine, color: 'blue' }];

    // Bound the information on one card, not the mathematical relation.
    // Longer source lists need a separate presentation.
    if (info.sourceParts.length > 3) return null;

    const conclusions = remainder.map(cell => ({ cell, val: SAFE }));
    const fillCard = writer.card({
      number: firstNumber,
      before: Array.from(info.finalEntry.before),
      conclusions,
      reserved: reservedLine,
      css: 'punified-card b-line-fill-empty',
      describe: api => {
        const fullLine = api.group(fixedLine);
        const sourceGroup = namedGroup(api, sourceCells);
        const remainderGroup = remainder.length > 1 ? api.group(remainder) : null;
        const cellNames = orderRemainder.length <= 2
          ? orderRemainder.map(cell => api.letter(cell)).join('、')
          : api.letter(target);
        const title = orderRemainder.length === 1
          ? `${cellNames}是空`
          : orderRemainder.length === 2 ? `${cellNames}都是空` : `${remainderGroup}全为空`;
        const intro = info.otherFlags
          ? `按 [B]，每行、每列的雷数相同。${fullLine}这条整线已经全部确定，有${info.fixedFlags}面旗，` +
            `所以每行、每列各有${info.fixedFlags}颗雷。` +
            `另一条${otherWord}已有${info.otherFlags}面旗，所以这条线上余下的未知格还要放${info.need}颗雷。`
          : `按 [B]，每行、每列的雷数相同。${fullLine}这条整线已经全部确定，有${info.fixedFlags}面旗，` +
            `所以每行、每列各有${info.fixedFlags}颗雷，` +
            `另一条${otherWord}的未知格也要放${info.need}颗雷。`;
        const sourceClauses = info.sourceParts.map(part => {
          const group = namedGroup(api, part.cells);
          if (part.clue)
            return `${api.clue(part.clue.cell)}周围除已知旗外，${group}恰有${part.value}颗雷`;
          return `前面已经得到的计数说明，${group}恰有${part.value}颗雷`;
        });
        const sourceText = sourceClauses.join('；') + '。' +
          (info.sourceParts.length > 1
            ? `这些格组互不重叠，合起来是${sourceGroup}，共有${info.need}颗雷。`
            : '');
        const emptyText = remainder.length === 1
          ? `所以同一${otherWord}余下的${cellNames}是空。`
          : `所以同一${otherWord}余下的${remainderGroup}（包括${cellNames}）全是空。`;
        return {
          title,
          text: [
            intro,
            sourceText,
            `${sourceGroup}里的这${info.need}颗雷都在同一${otherWord}上，` +
              `正好是这条线还要放的${info.need}颗雷。` + emptyText,
          ],
        };
      },
    });
    fillCard.before = Array.from(info.finalEntry.before);
    fillCard.scope = scope;
    fillCard.role = 'derive';
    const citedClues = uniqueSorted(info.sourceParts
      .filter(part => part.clue).map(part => part.clue.cell));
    fillCard.proof = {
      conclusions: info.finalRecords.map(record => structuredClone(record.ref)),
      premises: [
        structuredClone(info.countRecord.ref),
        structuredClone(info.lineRecord.ref),
        structuredClone(info.comparisonRecord.ref),
        structuredClone(info.upperRecord.ref),
      ],
      clues: citedClues,
      groups: [fixedLine.slice(), sourceCells.slice(), remainder.slice(),
        ...info.sourceParts.map(part => part.cells.slice())],
      number: firstNumber,
      scope,
      role: 'derive',
      cardReferences: [],
    };

    const cards = [fillCard];
    if (!same(fillCard.after, info.finalEntry.after))
      fail('图卡的状态与重放结果不一致');
    if (fillCard.before[target] !== UNK || fillCard.after[target] !== proof.target.value)
      fail('图卡提前泄露了目标结论');
    if (fillCard.opts.letters.get(target) !== 'A')
      fail('目标格没有固定显示为 A');
    for (const cell of (remainder.length <= 2 ? remainder : [target]))
      if (!fillCard.references.singles.includes(cell) ||
          !fillCard.opts.letters.has(cell))
        fail('空格的单格字母缺失');
    for (const card of cards) {
      for (const group of card.references.groups) {
        if (group.length < 2) continue;
        if (!group.every(cell => card.opts.regionColors.has(cell)))
          fail('多格格组没有完整着色');
      }
      const plain = stripHtml(card.title) + stripHtml(card.text);
      if (BANNED.test(plain)) fail('图卡含有禁用措辞或坐标');
      if (/[?？]\s*$/.test(stripHtml(card.title)))
        fail('标题必须直接写结论');
    }
    for (const clue of citedClues)
      if (!fillCard.references.clues.includes(clue) ||
          !fillCard.opts.clueBadges.has(clue))
        fail('线索编号没有显示');

    const html = writer.html(proof, cards, options.assumedCells || []);
    const text = writer.text(cards);
    if (BANNED.test(text)) fail('文本含有禁用措辞或坐标');
    return { analysis: info, writer, cards, html, text };
  }

  return Object.freeze({
    OP: LINE_OP,
    readReplay,
    analyze,
    render,
    html: (proof, trace, options) => render(proof, trace, options)?.html || null,
    text: (proof, trace, options) => render(proof, trace, options)?.text || null,
  });
});
