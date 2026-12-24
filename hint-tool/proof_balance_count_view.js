/* Reader-facing cards for the basic [B] row/column balance chain.
 *
 * The view reads only published replay facts and writes every card through
 * the common proof writer. It recognizes structural combinations of
 * b.line-difference, authorized clue counts, and existing count/boolean
 * operators; no sample id, target coordinate, or fixed board layout is used.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./proof_view.js'), require('./proof_balance_count_source.js'));
  } else {
    root.HintProofBalanceCountView = factory(root.HintProofView, root.HintProofBalanceCountSource);
  }
})(typeof self !== 'undefined' ? self : this, function (View, Source) {
  'use strict';

  const OP = Source.OP;
  const BANNED = /名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|undefined|NaN|\u0001|\u0002/;
  const stable = value => value === null || typeof value !== 'object' ? JSON.stringify(value)
    : Array.isArray(value) ? '[' + value.map(stable).join(',') + ']'
      : '{' + Object.keys(value).sort().map(key =>
        JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  const sorted = cells => Array.from(cells).sort((a, b) => a - b);
  const same = (a, b) => stable(a) === stable(b);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const minus = (a, b) => a.filter(cell => !b.includes(cell));
  const intersect = (a, b) => a.filter(cell => b.includes(cell));
  const union = (...groups) => sorted(new Set(groups.flat()));
  const fail = message => { throw new Error('B 可读卡：' + message); };
  const keyOf = ref => JSON.stringify([ref.kind || 'prop', ref.scope, ref.id]);
  const normalizeRef = ref => {
    if (!ref || typeof ref !== 'object') return ref;
    if (ref.kind === 'prop' || ref.kind === undefined && Number.isInteger(ref.id)) {
      return { kind: 'prop', scope: ref.scope, id: ref.id };
    }
    return { ...ref };
  };
  const asEntries = input => {
    if (!input) return null;
    if (Array.isArray(input)) return input;
    if (Array.isArray(input.steps)) return input.steps;
    if (Array.isArray(input.trace?.steps)) return input.trace.steps;
    return input.step ? [input] : null;
  };
  const bodyOf = record => record?.prop?.body || null;
  const recordsOfEntry = (records, entry) => records.filter(record => record.entry === entry);

  function readReplay(proof, traceOrEntries) {
    if (!proof || proof.version !== 2 || proof.balance !== true ||
        !Array.isArray(proof.clues) || !proof.target) {
      fail('需要带 balance:true、授权线索和目标的 v2 证明');
    }
    const entries = asEntries(traceOrEntries);
    if (!entries?.length) fail('需要真实 replay 的步骤记录');
    const records = [], published = new Map();
    for (const entry of entries) {
      const step = entry?.step;
      if (!step || step.kind !== 'operator' || !Array.isArray(step.claims) ||
          !step.claims.length) fail('重放记录不是原子算子步骤');
      if (!Array.isArray(entry.premises)) fail('重放记录缺少已解析前提');
      if (!Array.isArray(entry.before) || !Array.isArray(entry.after)) {
        fail('重放步骤缺少前后状态');
      }
      const premises = entry.premises.map(item => {
        const ref = normalizeRef(item?.ref);
        if (!ref || (ref.kind || 'prop') !== 'prop') return null;
        const prior = published.get(keyOf(ref));
        if (!prior) fail('步骤前提尚未发表');
        if (item.prop && !same(item.prop, prior.prop)) fail('前提内容与已发表事实不一致');
        return prior;
      }).filter(Boolean);
      for (const claim of step.claims) {
        const ref = { kind: 'prop', scope: entry.scope, id: claim.id };
        const fact = (entry.facts || []).find(item => item.kind === 'prop' &&
          item.scope === entry.scope && item.id === claim.id);
        if (!fact || !same(fact.content, claim.prop)) fail('结论未在重放中发表');
        const key = keyOf(ref);
        if (published.has(key)) fail('同一条事实被重复发表');
        const record = {
          ref,
          key,
          prop: structuredClone(claim.prop),
          entry,
          index: entry.index ?? records.length,
          premises: premises.slice(),
        };
        published.set(key, record);
        records.push(record);
      }
    }
    return { entries, records, published };
  }

  function ancestors(record) {
    const seen = new Set(), stack = [record];
    while (stack.length) {
      const current = stack.pop();
      if (!current || seen.has(current)) continue;
      seen.add(current);
      for (const premise of current.premises || []) stack.push(premise);
    }
    return [...seen];
  }

  function isCount(record, side, value) {
    const body = bodyOf(record);
    return record?.prop?.theory === 'count' && body &&
      (side == null || body.side === side) &&
      (value == null || body.value === value) &&
      Array.isArray(body.cells);
  }

  function isDiff(record, side = 'exact') {
    const body = bodyOf(record);
    return record?.prop?.theory === 'color-difference' && body && body.side === side &&
      Array.isArray(body.positive) && Array.isArray(body.negative);
  }

  function clueOf(proof, record) {
    const clue = (record.entry.step.premises || []).find(ref => ref?.kind === 'clue');
    if (!clue) fail('计数来源缺少授权线索前提');
    const authorized = (proof.clues || []).find(item =>
      item.cell === clue.cell && item.value === clue.value);
    if (!authorized) fail('计数来源引用了证据之外的线索');
    return authorized;
  }

  function linePairName(args) {
    if (args.a.kind === args.b.kind)
      return args.a.kind === 'row' ? '两条横行' : '两条竖列';
    return '这条横行与这条竖列';
  }

  function lineShared(N, args) {
    const A = Source.lineCells(N, args.a.kind, args.a.index);
    const B = Source.lineCells(N, args.b.kind, args.b.index);
    return A.filter(cell => B.includes(cell));
  }

  // Cells are always written through the common writer. The target keeps the
  // fixed letter A in every card in which it appears; other multi-cell groups
  // receive region colors.
  function cellsRef(api, cells, target, joiner = '和') {
    const list = sorted(cells);
    if (!list.length) return '';
    const parts = [];
    if (target && list.includes(target.cell)) parts.push(api.letter(target.cell));
    const rest = target ? list.filter(cell => cell !== target.cell) : list;
    if (rest.length === 1) parts.push(api.cell(rest[0]));
    else if (rest.length > 1) parts.push(api.group(rest));
    if (parts.length === 2) return parts[0] + joiner + parts[1];
    return parts.join('、');
  }

  function singleList(api, cells, target) {
    return sorted(cells).map(cell =>
      target && cell === target.cell ? api.letter(cell) : api.cell(cell)).join('、');
  }

  function setRef(api, cells, target) {
    const list = sorted(cells);
    if (!list.length) return '';
    if (list.length === 1)
      return target && list[0] === target.cell ? api.letter(list[0]) : api.cell(list[0]);
    return api.group(list);
  }

  function diffWords(value) {
    if (value === 0) return null;
    return value > 0 ? `多${value}颗雷` : `少${-value}颗雷`;
  }

  function lineDifferenceSentence(api, record, N, target) {
    const body = bodyOf(record);
    const args = record.entry.step.args;
    const shared = lineShared(N, args).filter(cell => record.entry.before[cell] !== 0);
    const left = cellsRef(api, body.positive, target);
    const right = cellsRef(api, body.negative, target);
    const relation = body.value === 0
      ? `${left}与${right}雷数相同`
      : body.value > 0 ? `${left}比${right}多${body.value}颗雷`
        : `${left}比${right}少${-body.value}颗雷`;
    let prefix = `${linePairName(args)}雷数相同`;
    if (shared.length) {
      prefix += `；两线共有的${cellsRef(api, shared, target)}在两边各算一次，相互抵消`;
    } else {
      prefix += '；已知安全格不算';
    }
    return `${prefix}，所以${relation}`;
  }

  // Split a line-difference group into two disjoint pieces before naming
  // them. This keeps every reader-visible color a single disjoint region,
  // while still allowing the proof to project an upper bound onto one piece.
  function splitLineSentence(api, record, proof, partCells, target) {
    const body = bodyOf(record), side = sideData(body);
    const args = record.entry.step.args;
    const shared = lineShared(proof.N, args).filter(cell =>
      record.entry.before[cell] !== 0);
    const extra = sorted(minus(side.group, partCells));
    const single = target && side.single === target.cell
      ? api.letter(side.single) : api.cell(side.single);
    const combined = extra.length
      ? `${setRef(api, partCells, target)}和${setRef(api, extra, target)}合起来`
      : setRef(api, partCells, target);
    const removed = shared.length
      ? `两线共有的${cellsRef(api, shared, target)}在两边各算一次，相互抵消`
      : '已知安全格不算';
    return `${linePairName(args)}雷数相同；${removed}，所以${single}的雷数等于${combined}的雷数`;
  }

  function sideData(body) {
    const positive = sorted(body.positive), negative = sorted(body.negative);
    if (positive.length === 1 && negative.length > 1) {
      return { single: positive[0], group: negative, singleSide: 'positive', groupSide: 'negative' };
    }
    if (negative.length === 1 && positive.length > 1) {
      return { single: negative[0], group: positive, singleSide: 'negative', groupSide: 'positive' };
    }
    return null;
  }

  function entryAssignments(entry) {
    const conclusions = [];
    for (let cell = 0; cell < entry.before.length; cell++) {
      if (entry.before[cell] === entry.after[cell]) continue;
      if (entry.before[cell] !== -1 || ![0, 1].includes(entry.after[cell])) {
        fail('结论步骤修改了非未定格');
      }
      conclusions.push({ cell, val: entry.after[cell] });
    }
    return conclusions;
  }

  function planTargetMine(proof, replay, target) {
    const final = replay.records.filter(record =>
      record.prop.theory === 'bool' && bodyOf(record).cell === target.cell &&
      bodyOf(record).val === 1 && record.entry.step.op === 'bool.cover').at(-1);
    if (!final) return null;
    const finalPremises = final.premises;
    const floors = finalPremises.filter(record =>
      isCount(record) && ['min', 'exact'].includes(bodyOf(record).side) &&
      bodyOf(record).value > 0);
    if (floors.length !== 1) return null;
    const floor = floors[0], F = sorted(bodyOf(floor).cells);
    const routes = new Map(), routeRecords = [];
    for (const cell of F) {
      const route = finalPremises.find(record =>
        record.prop.theory === 'implication' &&
        bodyOf(record).when?.cell === cell && bodyOf(record).when?.val === 1 &&
        bodyOf(record).then?.cell === target.cell && bodyOf(record).then?.val === 1);
      if (!route) return null;
      routes.set(cell, route);
      routeRecords.push(route);
    }
    if (F.length - routes.size >= bodyOf(floor).value) return null;
    if (floor.entry.step.op !== 'count.remainder') return null;

    const floorInputs = floor.premises;
    const base = floorInputs.find(record => isCount(record) &&
      ['exact', 'min'].includes(bodyOf(record).side));
    const part = floorInputs.find(record => isCount(record, 'max'));
    if (!base || !part || base.entry.step.op !== 'count.source') return null;
    const U = sorted(bodyOf(base).cells);
    const partCells = sorted(bodyOf(part).cells);
    if (!subsetOf(partCells, U) || partCells.length >= U.length ||
        !sameCells(sorted(minus(U, partCells)), F) ||
        bodyOf(part).value >= bodyOf(base).value ||
        bodyOf(floor).value !== bodyOf(base).value - bodyOf(part).value) return null;
    if (part.entry.step.op !== 'count.project') return null;
    const capUpper = (part.premises || []).find(record =>
      isCount(record, 'max') && bodyOf(record).cells.length > partCells.length);
    const capDiff = capUpper && (capUpper.premises || []).find(record =>
      record.entry.step.op === OP && isDiff(record));
    const capCells = capUpper ? sorted(bodyOf(capUpper).cells) : [];
    if (!capUpper || !capDiff || bodyOf(capDiff).value !== 0 ||
        bodyOf(capUpper).value !== 1 ||
        !subsetOf(partCells, capCells) ||
        bodyOf(part).value !== Math.min(partCells.length, bodyOf(capUpper).value)) return null;
    const capSide = sideData(bodyOf(capDiff));
    if (!capSide || !sameCells(capCells, sorted(capSide.group))) return null;

    const targetDiffList = routeRecords.map(route =>
      (route.premises || []).find(record => record.entry.step.op === OP && isDiff(record)));
    const targetDiff = targetDiffList[0];
    if (!targetDiff || targetDiffList.some(record => !record || record.key !== targetDiff.key) ||
        bodyOf(targetDiff).value !== 0) return null;
    const targetSide = sideData(bodyOf(targetDiff));
    if (!targetSide || targetSide.single !== target.cell ||
        !subsetOf(F, sorted(targetSide.group)) || capDiff.key === targetDiff.key) return null;

    const baseClue = clueOf(proof, base);
    const definitions = [];

    definitions.push({
      key: 'b-balance-project-upper',
      css: 'punified-card pcount-card b-balance-project-upper',
      entry: part.entry,
      describe: api => {
        const removed = sorted(minus(capCells, partCells));
        const single = target && capSide.single === target.cell
          ? api.letter(capSide.single) : api.cell(capSide.single);
        const partName = setRef(api, partCells, target);
        const removedName = setRef(api, removed, target);
        return {
          title: `${partName}至多${bodyOf(part).value}颗雷`,
          text: [
            `${api.wiki('b-line-difference', '[B] 行列雷数相同')}。`,
            `${splitLineSentence(api, capDiff, proof, partCells, target)}。`,
            `${single}只有一格，至多一颗雷，所以${partName}和${removedName}` +
              `合起来至多一颗雷；因此${partName}至多${bodyOf(part).value}颗雷。`,
          ],
        };
      },
      proof: {
        conclusions: [part.ref],
        premises: [capUpper.ref, capDiff.ref],
        clues: [],
      },
    });

    definitions.push({
      key: 'b-balance-remainder',
      css: 'punified-card pcount-card b-balance-remainder',
      entry: floor.entry,
      describe: api => ({
        title: `${api.group(F)}至少有${bodyOf(floor).value}颗雷`,
        text: [
          `${api.clue(baseClue.cell)}看到${api.group(U)}恰有${bodyOf(base).value}颗雷；` +
            `其中${api.group(partCells)}至多${bodyOf(part).value}颗雷，` +
            `其余${api.group(F)}至少有${bodyOf(floor).value}颗雷。`,
        ],
      }),
      proof: {
        conclusions: [floor.ref],
        premises: [base.ref, part.ref],
        clues: [baseClue.cell],
      },
    });

    definitions.push({
      key: 'b-balance-target-mine',
      css: 'punified-card pcount-card b-balance-target-mine',
      entry: final.entry,
      describe: api => {
        const floorName = setRef(api, F, target);
        const extra = sorted(minus(targetSide.group, F));
        const extraName = setRef(api, extra, target);
        const wholeName = extra.length ? `${floorName}和${extraName}合起来` : floorName;
        return {
          title: `${api.letter(target.cell)}是雷`,
          text: [
            `${splitLineSentence(api, targetDiff, proof, F, target)}。`,
            `${floorName}至少有${bodyOf(floor).value}颗雷，` +
              `因此${wholeName}至少有一颗雷。`,
            `${api.letter(target.cell)}只有一格，并且与${wholeName}雷数相同，` +
              `所以${api.letter(target.cell)}是雷。`,
          ],
        };
      },
      proof: {
        conclusions: [final.ref],
        premises: [floor.ref, targetDiff.ref, ...routeRecords.map(record => record.ref)],
        clues: [],
      },
    });

    return {
      kind: 'mine', target, definitions,
      reserved: [
        { cells: F, color: 'blue' },
        { cells: partCells, color: 'orange' },
      ],
    };
  }

  function subsetOf(part, whole) {
    return part.length > 0 && part.every(cell => whole.includes(cell));
  }

  function orientedDifference(record) {
    if (!isDiff(record)) return null;
    const body = bodyOf(record);
    return body.value < 0
      ? { positive: sorted(body.negative), negative: sorted(body.positive), value: -body.value }
      : { positive: sorted(body.positive), negative: sorted(body.negative), value: body.value };
  }

  // Two clue groups may share cells, and a balanced line may replace one
  // side of their comparison. The pieces below are read from replay facts;
  // their sizes, locations and clue readings are unrestricted.
  function planBalancedClueDifference(proof, replay, target) {
    const final = replay.records.filter(record =>
      record.prop.theory === 'bool' && bodyOf(record).cell === target.cell &&
      bodyOf(record).val === 0 && record.entry.step.op === 'count.fill').at(-1);
    const upper = final?.premises.find(record => isCount(record, 'max', 0) &&
      sameCells(sorted(bodyOf(record).cells), [target.cell]));
    const finalDiff = upper?.premises.find(record =>
      record.entry.step.op === 'count.compare' && isDiff(record));
    const fd = orientedDifference(finalDiff);
    if (!fd || fd.value < 1 || fd.value !== fd.positive.length ||
        !sameCells(fd.negative, [target.cell]) || finalDiff.premises.length !== 2) return null;
    const middle = finalDiff.premises.find(record =>
      record.entry.step.op === 'count.compare' && isDiff(record));
    const line = finalDiff.premises.find(record =>
      record.entry.step.op === OP && isDiff(record, 'exact') && bodyOf(record).value === 0);
    if (!middle || !line || middle.premises.length !== 2) return null;
    const sources = middle.premises;
    if (!sources.every(record => record.entry.step.op === 'count.source' &&
        isCount(record, 'exact'))) return null;
    const mid = orientedDifference(middle);
    let story = null;
    for (const [big, small] of [[sources[0], sources[1]], [sources[1], sources[0]]]) {
      const bigBody = bodyOf(big), smallBody = bodyOf(small);
      const X = sorted(minus(bigBody.cells, smallBody.cells));
      const Y = sorted(minus(smallBody.cells, bigBody.cells));
      if (!X.length || !Y.length || bigBody.value - smallBody.value !== mid.value ||
          !sameCells(X, mid.positive) || !sameCells(Y, mid.negative)) continue;
      const lb = bodyOf(line);
      for (const [U, V] of [[lb.positive, lb.negative], [lb.negative, lb.positive]]) {
        const shared = sorted(intersect(X, U));
        const left = sorted(minus(X, U));
        const extra = sorted(minus(V, Y));
        const goalSide = sorted(minus(U, X));
        if (!subsetOf(Y, V) ||
            !sameCells(goalSide, fd.negative) ||
            !sameCells(union(left, extra), fd.positive) ||
            mid.value !== fd.value ||
            X.some(cell => V.includes(cell)) || U.some(cell => Y.includes(cell))) continue;
        story = { big, small, X, Y, shared, left, extra,
          common: sorted(intersect(bigBody.cells, smallBody.cells)) };
        break;
      }
      if (story) break;
    }
    if (!story) return null;
    const bigClue = clueOf(proof, story.big), smallClue = clueOf(proof, story.small);
    const names = api => ({
      shared: setRef(api, story.shared, target),
      left: setRef(api, story.left, target),
      extra: setRef(api, story.extra, target),
      other: setRef(api, story.Y, target),
      goal: api.letter(target.cell),
    });
    const combined = parts => {
      const present = parts.filter(Boolean);
      if (present.length < 2) return present[0] || '';
      return present.slice(0, -1).join('、') + '和' + present.at(-1) + '合起来';
    };
    const definitions = [{
      key: 'b-clues-exclusive-difference',
      css: 'punified-card pcount-card b-clues-exclusive-difference',
      entry: middle.entry,
      describe: api => ({
        title: `${setRef(api, story.X, target)}比${setRef(api, story.Y, target)}多${mid.value}颗雷`,
        text: [
          `${api.clue(bigClue.cell)}周围还要${bodyOf(story.big).value}颗雷，` +
            `${api.clue(smallClue.cell)}周围还要${bodyOf(story.small).value}颗雷。` +
            (story.common.length
              ? `两条线索共同看到的${setRef(api, story.common, target)}在两边各算一次，可以一起去掉。`
              : '两条线索没有共同的未定格。'),
          `剩下${setRef(api, story.X, target)}只由${api.clue(bigClue.cell)}看到，` +
            `${setRef(api, story.Y, target)}只由${api.clue(smallClue.cell)}看到，` +
            `前者比后者多${mid.value}颗雷。`,
        ],
      }),
      proof: {
        conclusions: [middle.ref],
        premises: [story.big.ref, story.small.ref],
        clues: [bigClue.cell, smallClue.cell],
      },
    }, {
      key: 'b-lines-replace-exclusive-group',
      css: 'punified-card pcount-card b-lines-replace-exclusive-group',
      entry: finalDiff.entry,
      describe: api => {
        const n = names(api);
        const crossing = lineShared(proof.N, line.entry.step.args).filter(cell =>
          line.entry.before[cell] !== 0);
        const removal = crossing.length
          ? `去掉两线共同的${setRef(api, crossing, target)}，已知空格不算，`
          : '已知空格不算，';
        const lineLeft = combined([n.goal, n.shared]);
        const lineRight = combined([n.extra, n.other]);
        const priorLeft = combined([n.shared, n.left]);
        const nextLeft = combined([n.shared, n.left, n.extra]);
        const comparison = `${nextLeft}，比${lineLeft}多${fd.value}颗雷。`;
        return {
          title: `${setRef(api, fd.positive, target)}比${n.goal}多${fd.value}颗雷`,
          text: [
            `${api.wiki('b-line-difference', '[B] 行列雷数相同')}。` +
              `${removal}${lineLeft}，与${lineRight}雷数相同。`,
            `上一张说明${priorLeft}，比${n.other}多${mid.value}颗雷。` +
              (n.extra ? `两边再带上${n.extra}：${comparison}` :
                `刚才的行列比较把${n.other}换成${lineLeft}，仍多${fd.value}颗雷。`),
            (n.shared ? `两边共同的${n.shared}一起去掉，剩下` : '因此') +
              `${setRef(api, fd.positive, target)}比${n.goal}多${fd.value}颗雷。`,
          ],
        };
      },
      proof: {
        conclusions: [finalDiff.ref],
        premises: [middle.ref, line.ref],
        clues: [],
      },
    }, {
      key: 'b-balance-target-safe',
      css: 'punified-card pcount-card b-balance-target-safe',
      entry: final.entry,
      describe: api => ({
        title: `${api.letter(target.cell)}是空`,
        text: [
          `${setRef(api, fd.positive, target)}比${api.letter(target.cell)}多${fd.value}颗雷。` +
            `它只有${fd.positive.length}格，全部是雷也恰好只有${fd.positive.length}颗雷。`,
          `这${fd.value}颗雷已经把${setRef(api, fd.positive, target)}放满，` +
            `所以${api.letter(target.cell)}是空。`,
        ],
      }),
      proof: {
        conclusions: [final.ref],
        premises: [upper.ref, finalDiff.ref],
        clues: [],
      },
    }];
    return { kind: 'safe', target, definitions };
  }

  function planTargetSafe(proof, replay, target) {
    return planBalancedClueDifference(proof, replay, target) ||
      planTargetSafeLegacy(proof, replay, target);
  }

  function planTargetSafeLegacy(proof, replay, target) {
    const final = replay.records.filter(record =>
      record.prop.theory === 'bool' && bodyOf(record).cell === target.cell &&
      bodyOf(record).val === 0 && record.entry.step.op === 'count.fill').at(-1);
    if (!final || !final.premises.length) return null;
    const upper = final.premises.find(record => isCount(record, 'max', 0));
    if (!upper || !(upper.premises || []).length) return null;
    const finalDiff = upper.premises.find(record => isDiff(record));
    if (!finalDiff || finalDiff.entry.step.op !== 'count.compare') return null;
    const fd = bodyOf(finalDiff);
    if (fd.value < 1 || fd.value !== fd.positive.length || !fd.negative.includes(target.cell)) return null;
    if (finalDiff.premises.length !== 2) return null;
    const lineCross = finalDiff.premises.find(record =>
      record.entry.step.op === OP && isDiff(record));
    const middle = finalDiff.premises.find(record =>
      record.entry.step.op === 'count.compare' && isDiff(record));
    if (!lineCross || !middle || lineCross === middle) return null;
    const cross = bodyOf(lineCross), mid = bodyOf(middle);
    if (cross.value !== 0) return null;
    let dropPos = null, dropNeg = null;
    if (subsetOf(cross.positive, mid.positive) && subsetOf(cross.negative, mid.negative)) {
      dropPos = sorted(cross.positive);
      dropNeg = sorted(cross.negative);
    } else if (subsetOf(cross.negative, mid.positive) && subsetOf(cross.positive, mid.negative)) {
      dropPos = sorted(cross.negative);
      dropNeg = sorted(cross.positive);
    } else return null;
    const leftPos = sorted(minus(mid.positive, dropPos));
    const leftNeg = sorted(minus(mid.negative, dropNeg));
    if (!leftPos.length || !leftNeg.length ||
        !sameCells(leftPos, sorted(fd.positive)) ||
        !sameCells(leftNeg, sorted(fd.negative)) ||
        fd.value !== mid.value - cross.value) return null;

    const ancestry = ancestors(middle);
    const pairLines = ancestry.filter(record =>
      record.entry.step.op === OP && record !== lineCross);
    const sources = ancestry.filter(record => record.entry.step.op === 'count.source');
    if (pairLines.length !== 1 || sources.length !== 2) return null;
    const pair = pairLines[0], pairBody = bodyOf(pair);
    if (pairBody.value !== 0) return null;
    const pairArgs = pair.entry.step.args;
    const lineSides = [
      { name: 'positive', cells: sorted(pairBody.positive), line: pairArgs.a, other: pairArgs.b },
      { name: 'negative', cells: sorted(pairBody.negative), line: pairArgs.b, other: pairArgs.a },
    ];
    let story = null;
    for (const [big, small] of [[sources[0], sources[1]], [sources[1], sources[0]]]) {
      if (!isCount(big, 'exact') || !isCount(small, 'exact') ||
          bodyOf(big).value <= bodyOf(small).value) continue;
      const Cbig = sorted(bodyOf(big).cells), Csmall = sorted(bodyOf(small).cells);
      const common = intersect(Cbig, Csmall);
      const X = sorted(minus(Cbig, Csmall));
      const Y = sorted(minus(Csmall, Cbig));
      const delta = bodyOf(big).value - bodyOf(small).value;
      if (!X.length || !Y.length || delta !== mid.value) continue;
      for (const sideB of lineSides) {
        if (!subsetOf(Y, sideB.cells)) continue;
        const extra = sorted(minus(sideB.cells, Y));
        if (!extra.length || extra.some(cell => X.includes(cell))) continue;
        const P = union(X, extra), N = sorted(sideB.name === 'positive'
          ? pairBody.negative : pairBody.positive);
        if (!sameCells(P, sorted(mid.positive)) ||
            !sameCells(N, sorted(mid.negative)) ||
            !sameCells(N, sorted(sideB.name === 'positive' ? pairBody.negative : pairBody.positive))) continue;
        story = {
          big, small, Cbig, Csmall, common, X, Y, delta, extra, P, N,
          sideB, otherLine: sideB.other,
          sideBGroup: sideB.cells,
        };
        break;
      }
      if (story) break;
    }
    if (!story) return null;
    const bigClue = clueOf(proof, story.big), smallClue = clueOf(proof, story.small);
    const definitions = [];
    const NTarget = story.N;

    definitions.push({
      key: 'b-balance-clue-lines',
      css: 'punified-card pcount-card b-balance-clue-lines',
      entry: middle.entry,
      describe: api => {
        const commonText = story.common.length
          ? `两组共有的${cellsRef(api, story.common, target)}相消后，`
          : '';
        const lineSentence = `${linePairName(pairArgs)}雷数相同；` +
          `已知安全格不算，${api.group(story.Y)}和${api.group(story.extra)}合起来与` +
          `${cellsRef(api, story.N, target)}雷数相同。`;
        return {
          title: `${api.group(story.P)}比${cellsRef(api, NTarget, target)}多${mid.value}颗雷`,
          text: [
            `${api.clue(bigClue.cell)}看到${api.group(story.Cbig)}恰有${bodyOf(story.big).value}颗雷；` +
              `${api.clue(smallClue.cell)}看到${api.group(story.Csmall)}恰有${bodyOf(story.small).value}颗雷。` +
              `${commonText}${api.group(story.X)}比${api.group(story.Y)}多${story.delta}颗雷。`,
            lineSentence,
            `${api.group(story.X)}比${api.group(story.Y)}多${story.delta}颗雷，两边再加上` +
              `${api.group(story.extra)}，就得到${api.group(story.P)}比` +
              `${cellsRef(api, story.N, target)}多${mid.value}颗雷。`,
          ],
        };
      },
      proof: {
        conclusions: [middle.ref],
        premises: [story.big.ref, story.small.ref, pair.ref],
        clues: [bigClue.cell, smallClue.cell],
      },
    });

    definitions.push({
      key: 'b-balance-combine-final',
      css: 'punified-card pcount-card b-balance-combine-final',
      entry: finalDiff.entry,
      describe: api => ({
        title: `${cellsRef(api, fd.positive, target)}比${cellsRef(api, fd.negative, target)}多${fd.value}颗雷`,
        text: [
          `${cellsRef(api, mid.positive, target)}比` +
            `${cellsRef(api, mid.negative, target)}多${mid.value}颗雷。`,
          `${lineDifferenceSentence(api, lineCross, proof.N, target)}。`,
          `${cellsRef(api, mid.positive, target)}中包含${cellsRef(api, dropPos, target)}，` +
            `${cellsRef(api, mid.negative, target)}中包含${cellsRef(api, dropNeg, target)}；` +
            `这两组雷数相同。把${cellsRef(api, dropPos, target)}换成` +
            `${cellsRef(api, dropNeg, target)}，再和右边已有的` +
            `${cellsRef(api, dropNeg, target)}相消，就得到` +
            `${cellsRef(api, fd.positive, target)}比${cellsRef(api, fd.negative, target)}` +
            `多${fd.value}颗雷。`,
        ],
      }),
      proof: {
        conclusions: [finalDiff.ref],
        premises: [middle.ref, lineCross.ref],
        clues: [],
      },
    });

    definitions.push({
      key: 'b-balance-target-safe',
      css: 'punified-card pcount-card b-balance-target-safe',
      entry: final.entry,
      describe: api => {
        const posCount = fd.positive.length;
        return {
          title: `${api.letter(target.cell)}是空`,
          text: [
            `${cellsRef(api, fd.positive, target)}比` +
              `${api.letter(target.cell)}多${fd.value}颗雷。`,
            `比${api.letter(target.cell)}多出的${fd.value}颗雷，已经占满` +
              `${cellsRef(api, fd.positive, target)}的${posCount}格。`,
            `所以${api.letter(target.cell)}是空。`,
          ],
        };
      },
      proof: {
        conclusions: [final.ref],
        premises: [upper.ref, finalDiff.ref],
        clues: [],
      },
    });

    return { kind: 'safe', target, definitions };
  }

  function analyze(proof, traceOrEntries) {
    let replay;
    try {
      replay = readReplay(proof, traceOrEntries);
    } catch (error) {
      if (typeof process !== 'undefined' && process.env?.HINT_B_VIEW_DEBUG) {
        console.error('B-view:', error.message);
      }
      return null;
    }
    const target = proof.target;
    const plan = target.value === 1
      ? planTargetMine(proof, replay, target)
      : planTargetSafe(proof, replay, target);
    if (!plan) {
      if (typeof process !== 'undefined' && process.env?.HINT_B_VIEW_DEBUG) {
        console.error('B-view: 未识别出平衡规则的可读链');
      }
      return null;
    }
    // A compact view may merge atomic preparation into a card, but it must
    // explain every checked step that it replaces.
    const explained = new Set();
    for (const definition of plan.definitions) {
      for (const ref of [...definition.proof.conclusions, ...definition.proof.premises]) {
        const record = replay.published.get(keyOf(ref));
        if (!record) return null;
        for (const ancestor of ancestors(record)) explained.add(ancestor.entry);
      }
    }
    if (replay.entries.some(entry => !explained.has(entry))) return null;
    return { ...plan, entries: replay.entries, records: replay.records, published: replay.published };
  }

  function stripHtml(value) {
    return String(value).replace(/<[^>]*>/g, '');
  }

  function render(proof, traceOrEntries, options = {}) {
    const analysis = analyze(proof, traceOrEntries);
    if (!analysis) return null;
    const writer = options.writer || View.createProofWriter(proof);
    const cards = analysis.definitions.map((definition, index) => {
      const number = Number.isInteger(options.number) ? options.number + index : index + 1;
      const entry = definition.entry;
      const state = {
        before: Array.from(entry.before),
        after: Array.from(entry.after),
        conclusions: entryAssignments(entry),
        scope: entry.scope,
      };
      const card = writer.card({
        number,
        before: state.before.slice(),
        conclusions: state.conclusions.slice(),
        reserved: analysis.reserved || [],
        css: definition.css,
        describe: api => definition.describe(api),
      });
      if (!same(card.after, state.after)) {
        fail(`第${number}张卡的盘面状态与其结论步骤不一致`);
      }
      card.before = state.before.slice();
      card.scope = state.scope;
      card.role = 'derive';
      card.proof = {
        ...structuredClone(definition.proof),
        number,
        scope: state.scope,
        role: 'derive',
        cardReferences: [],
      };
      return card;
    });

    for (const card of cards) {
      if (card.opts.letters.has(analysis.target.cell) &&
          card.opts.letters.get(analysis.target.cell) !== 'A') {
        fail(`第${card.number}张卡的目标没有固定显示为A`);
      }
      for (const group of card.references.groups) {
        if (group.length < 2) continue;
        if (!group.every(cell => card.opts.regionColors.has(cell))) {
          fail(`第${card.number}张卡的多格格组没有完整着色`);
        }
      }
      const plain = stripHtml(card.title) + stripHtml(card.text);
      if (BANNED.test(plain)) fail(`第${card.number}张卡含有抽象或禁止措辞`);
      if (/[?？]\s*$/.test(stripHtml(card.title))) fail('标题必须直接写结论');
    }

    const html = writer.html(proof, cards, options.assumedCells || []);
    const text = writer.text(cards);
    if (BANNED.test(text)) fail('图卡正文含有抽象或禁止措辞');
    return { analysis, writer, cards, html, text };
  }

  return {
    OP,
    readReplay,
    analyze,
    render,
    html: (proof, trace, options) => render(proof, trace, options)?.html || null,
    text: (proof, trace, options) => render(proof, trace, options)?.text || null,
  };
});
