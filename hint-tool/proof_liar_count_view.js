/* Reader-facing cards for the authorized [L] count comparison chain.
 * The view consumes replay entries, follows their published premises, and
 * writes every card through the common proof writer. No board geometry or
 * sample identity is encoded here.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_view.js'), require('./proof_liar_count_source.js'));
  else root.HintProofLiarCountView = factory(root.HintProofView, root.HintProofLiarCountSource);
})(typeof self !== 'undefined' ? self : this, function (View, Source) {
  'use strict';

  const COLORS = Object.freeze({
    exact: 'blue',
    shared: 'orange',
    remainder: 'violet',
    extra: 'mint',
  });
  const REGION_NAMES = View.PROOF_REGION_NAMES || {
    blue: '蓝区', orange: '橙区', violet: '紫区', mint: '青区',
  };
  const BANNED = /名额|容量|份雷|联立后必然/;
  const stable = value => value === null || typeof value !== 'object' ? JSON.stringify(value)
    : Array.isArray(value) ? '[' + value.map(stable).join(',') + ']'
      : '{' + Object.keys(value).sort().map(key =>
        JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  const sorted = cells => Array.from(cells).sort((a, b) => a - b);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const intersects = (a, b) => a.some(cell => b.includes(cell));
  const union = (a, b) => sorted(new Set([...a, ...b]));
  const minus = (a, b) => a.filter(cell => !b.includes(cell));
  const intersect = (a, b) => a.filter(cell => b.includes(cell));
  const xor = (a, b) => sorted(new Set([...minus(a, b), ...minus(b, a)]));
  const fail = message => { throw new Error('L 可读卡：' + message); };
  const propRef = (entry, claim) => ({ kind: 'prop', scope: entry.scope, id: claim.id });
  const refKey = ref => {
    if (!ref || typeof ref !== 'object') fail('缺少事实引用');
    const kind = ref.kind || 'prop';
    return kind === 'prop' ? stable({ kind, scope: ref.scope, id: ref.id }) : stable({ kind, ...ref });
  };
  const normalizeRef = ref => {
    if (!ref || typeof ref !== 'object') return ref;
    if (ref.kind === 'prop' || ref.kind === undefined && Number.isInteger(ref.id))
      return { kind: 'prop', scope: ref.scope, id: ref.id };
    return { ...ref };
  };
  const asEntries = input => {
    if (!input) return null;
    if (Array.isArray(input)) return input;
    if (Array.isArray(input.steps)) return input.steps;
    if (Array.isArray(input.trace?.steps)) return input.trace.steps;
    return input.step ? [input] : null;
  };
  const claimRecord = (entry, index, claim) => ({
    ref: propRef(entry, claim),
    key: refKey(propRef(entry, claim)),
    index, entry, claim, prop: structuredClone(claim.prop),
  });
  const bodyOf = record => record?.prop?.body || null;
  const isCount = (record, side, value) => {
    const body = bodyOf(record);
    return record?.prop?.theory === 'count' && body &&
      (side == null || body.side === side) &&
      (value == null || body.value === value);
  };
  const isExactOne = record => isCount(record, 'exact', 1) && Array.isArray(bodyOf(record).cells);
  const isImplication = (record, from, to, toVal) => {
    const body = bodyOf(record);
    return record?.prop?.theory === 'implication' && body &&
      body.when?.cell === from && body.when?.val === 1 &&
      body.then?.cell === to && (toVal == null || body.then?.val === toVal);
  };
  const sameProp = (a, b) => a && b && stable(a) === stable(b);
  const imageName = color => REGION_NAMES[color] || color;

  function readReplay(proof, traceOrEntries) {
    if (!proof || proof.version !== 2 || !Array.isArray(proof.clues) || !proof.target)
      fail('需要带授权线索与目标的 v2 证明');
    const entries = asEntries(traceOrEntries);
    if (!entries?.length) fail('需要真实 replay 的步骤记录');
    const records = [], published = new Map();
    for (let index = 0; index < entries.length; index++) {
      const entry = entries[index], step = entry?.step;
      if (!step || step.kind !== 'operator' || !Array.isArray(step.claims) || !step.claims.length)
        fail('重放记录不是原子算子步骤');
      if (!Array.isArray(entry.premises))
        fail('重放记录缺少已解析前提');
      const refs = step.premises || [], resolved = Array.from(entry.premises);
      if (refs.length !== resolved.length)
        fail('步骤引用与重放前提数量不一致');
      for (let i = 0; i < refs.length; i++) {
        if (stable(normalizeRef(refs[i])) !== stable(normalizeRef(resolved[i]?.ref)))
          fail('步骤引用与重放前提不一致');
        const ref = normalizeRef(refs[i]);
        if ((ref.kind || 'prop') === 'prop') {
          const prior = published.get(refKey(ref));
          if (!prior) fail('前提没有在更早的步骤发表');
          if (!sameProp(prior.prop, resolved[i].prop))
            fail('重放前提内容与已发表事实不符');
        }
      }
      const facts = Array.isArray(entry.facts) ? entry.facts : [];
      for (const claim of step.claims) {
        const ref = propRef(entry, claim), key = refKey(ref);
        const fact = facts.find(item => (item.kind || 'prop') === 'prop' &&
          item.id === claim.id && item.scope === entry.scope);
        if (!fact || !sameProp(fact.content, claim.prop))
          fail('结论没有按重放记录发表');
        if (published.has(key)) fail('同一条事实被重复发表');
        const record = claimRecord(entry, index, claim);
        records.push(record);
        published.set(key, record);
      }
    }
    return { entries, records, published };
  }

  function resolvedRecords(entry, published) {
    return (entry.premises || []).map(item => {
      const ref = normalizeRef(item.ref);
      if ((ref.kind || 'prop') !== 'prop') return null;
      return published.get(refKey(ref)) || null;
    });
  }

  function sourceInfo(proof, entry, clue) {
    const authorized = (proof.clues || []).filter(item => item.cell === clue.cell);
    if (authorized.length !== 1 || authorized[0].value !== clue.value) return null;
    const ctx = {
      ...proof, liar: true, multi: false, wall: false, cross: false, cancellation: false,
      clues: (proof.clues || []).map(item => ({ ...item })),
      rows: proof.rows ? proof.rows.slice() : undefined,
    };
    const snapshot = {
      st: Array.from(entry.before),
      facts: [],
      scope: entry.scope,
      version: 2,
    };
    return Source.analyze(ctx, snapshot, { cell: clue.cell, value: clue.value });
  }

  function findSourceExact(records, published, proof, cells, value) {
    const candidates = records.filter(record => isCount(record, 'exact', value) &&
      sameCells(bodyOf(record).cells, sorted(cells)) &&
      record.entry.step.op === Source.OPERATOR);
    for (const record of candidates) {
      const clue = record.entry.step.args?.clue;
      const info = sourceInfo(proof, record.entry, clue);
      if (!info || !sameCells(info.cells, sorted(cells)) ||
          info.remaining.length !== 1 || info.remaining[0] !== value) continue;
      const premises = resolvedRecords(record.entry, published);
      if (premises.length) continue;
      return { record, clue, info };
    }
    return null;
  }

  function exactFromPremise(item) {
    return item && item.prop && isExactOne(item) ? item : null;
  }

  function analyze(proof, traceOrEntries) {
    const reject = why => {
      if (typeof process !== 'undefined' && process.env?.HINT_L_VIEW_DEBUG)
        console.error('L-view:', why);
      return null;
    };
    const target = proof?.target;
    if (!target || target.value !== 0 || !Number.isInteger(target.cell))
      return reject('目标或模式不符');
    let replay;
    try { replay = readReplay(proof, traceOrEntries); } catch (error) { return reject(error.message); }
    const { entries, records, published } = replay;

    const finalRecord = records.filter(record =>
      record.prop.theory === 'bool' && record.prop.body?.cell === target.cell &&
      record.prop.body?.val === 0 && record.entry.step.op === 'bool.cover')
      .at(-1);
    if (!finalRecord) return reject('找不到目标覆盖结论');
    const finalEntry = finalRecord.entry;

    const finalPremises = finalEntry.premises.map(item => {
      const ref = normalizeRef(item.ref);
      if ((ref.kind || 'prop') !== 'prop') return null;
      const rec = published.get(refKey(ref));
      return rec && item.prop && sameProp(rec.prop, item.prop) ? rec : null;
    }).filter(Boolean);
    const remainderPremises = finalPremises.filter(record =>
      isCount(record) && ['min', 'exact'].includes(bodyOf(record).side) &&
      bodyOf(record).value >= 1);
    if (remainderPremises.length !== 1) return reject('找不到唯一余区');
    const remainderRecord = remainderPremises[0];
    const R = sorted(bodyOf(remainderRecord).cells);
    if (!R.length || R.includes(target.cell)) return reject('余区为空或含目标');
    const routeFor = new Map();
    for (const cell of R) {
      const routes = finalPremises.filter(record => isImplication(record, cell, target.cell, 0));
      if (!routes.length) return reject('余区格缺少推出目标的蕴含');
      routeFor.set(cell, routes[0]);
    }

    const remainderEntry = remainderRecord.entry;
    if (remainderEntry.step.op !== 'count.remainder') return reject('余区不是减法关系');
    const remainderInputs = resolvedRecords(remainderEntry, published).filter(Boolean);
    const lowerInputs = remainderInputs.filter(record => isCount(record, 'min'));
    const upperInputs = remainderInputs.filter(record => isCount(record, 'max'));
    if (lowerInputs.length !== 1 || upperInputs.length !== 1) return reject('余区输入不唯一');
    const sourceLower = lowerInputs[0], extraCap = upperInputs[0];
    const Z = sorted(bodyOf(extraCap).cells);
    if (!Z.length || intersects(R, Z) || !sameCells(union(R, Z), sorted(bodyOf(sourceLower).cells)))
      return reject('余区与额外格未拼成来源组');
    if (bodyOf(extraCap).value !== Z.length ||
        bodyOf(sourceLower).value - bodyOf(extraCap).value !== bodyOf(remainderRecord).value)
      return reject('余区数值关系不符');
    if (bodyOf(sourceLower).value <= Z.length) return reject('剩余组不能保证有雷');
    if (intersects(Z, [target.cell])) return reject('额外格含目标');

    const sourceLowerPublisher = records.filter(record => record.key === sourceLower.key &&
      record.entry.step.op === Source.OPERATOR)[0];
    if (!sourceLowerPublisher) return reject('下界不是授权 L 来源');
    const sourceClue = sourceLowerPublisher.entry.step.args?.clue;
    const sourceLowerInfo = sourceInfo(proof, sourceLowerPublisher.entry, sourceClue);
    if (!sourceLowerInfo || !sameCells(sourceLowerInfo.cells, sorted(bodyOf(sourceLower).cells)) ||
        sourceLowerInfo.remaining[0] !== bodyOf(sourceLower).value) return reject('L 下界重算不符');
    const extraCapPublisher = records.filter(record => record.key === extraCap.key)[0];
    if (!extraCapPublisher || extraCapPublisher.entry.step.op !== 'count.source')
      return reject('额外格上界不是物理上界');

    let comparison = null;
    for (const compareRecord of records) {
      if (compareRecord.entry.step.op !== 'count.compare') continue;
      const diff = compareRecord.prop;
      if (diff.theory !== 'color-difference' || diff.body?.side !== 'exact' ||
          diff.body?.value !== 0) continue;
      const positive = sorted(diff.body.positive || []);
      const negative = sorted(diff.body.negative || []);
      if (!positive.length || !negative.length || intersects(positive, negative)) continue;
      const candidates = [];
      if (negative.length === 1 && positive.length >= 1) candidates.push({ C: positive, y: negative[0] });
      if (positive.length === 1 && negative.length >= 1) candidates.push({ C: negative, y: positive[0] });
      const exactPremises = resolvedRecords(compareRecord.entry, published)
        .filter(Boolean).map(exactFromPremise).filter(Boolean);
      if (exactPremises.length !== 2) continue;
      for (const candidate of candidates) {
        const { C, y } = candidate;
        if (C.includes(y)) continue;
        for (const orientation of [[exactPremises[0], exactPremises[1]],
          [exactPremises[1], exactPremises[0]]]) {
          const G = orientation[0], F = orientation[1];
          const Gcells = sorted(bodyOf(G).cells), Fcells = sorted(bodyOf(F).cells);
          const Hcells = intersect(Gcells, Fcells);
          if (!Hcells.length || !Hcells.includes(target.cell)) continue;
          if (!sameCells(minus(Gcells, Fcells), C) || !sameCells(minus(Fcells, Gcells), [y]))
            continue;
          const sourceAnchor = findSourceExact(records, published, proof, Gcells, 1);
          if (!sourceAnchor || sourceAnchor.record.key !== G.key) continue;
          if (F.entry.step.op !== 'group-parity.tight') continue;
          const upperRecs = resolvedRecords(F.entry, published).filter(Boolean);
          const parity = upperRecs.find(record => record.prop?.theory === 'group-parity' &&
            sameCells(sorted(record.prop.body?.cells || []), Fcells) &&
            record.prop.body?.value === 1);
          const upper = upperRecs.find(record => isCount(record, 'max', 2) &&
            sameCells(sorted(bodyOf(record).cells), Fcells));
          if (!parity || !upper) continue;

          const parityEntry = parity.entry;
          if (parityEntry.step.op !== 'group-parity.combine') continue;
          const parityPremises = resolvedRecords(parityEntry, published).filter(Boolean);
          if (!parityPremises.some(record => record.key === G.key)) continue;
          const extraClues = Array.isArray(parityEntry.step.args?.clues)
            ? parityEntry.step.args.clues : [];
          let extra = null;
          for (const clue of extraClues) {
            const info = sourceInfo(proof, parityEntry, clue);
            if (!info) continue;
            if (!sameCells(info.cells, union(C, [y]))) continue;
            if (!info.remaining.length || info.remaining.some(value => value % 2 !== 0)) continue;
            if (!sameCells(xor(Gcells, info.cells), Fcells)) continue;
            extra = { clue: { ...clue }, info };
            break;
          }
          if (!extra) continue;

          if (upper.entry.step.op !== 'count.sum') continue;
          const upperParts = resolvedRecords(upper.entry, published).filter(Boolean);
          if (upperParts.length !== 2 || upperParts.some(record => !isCount(record, 'max')))
            continue;
          const hm = upperParts.find(record => sameCells(sorted(bodyOf(record).cells), Hcells));
          const ym = upperParts.find(record => sameCells(sorted(bodyOf(record).cells), [y]));
          if (!hm || !ym || bodyOf(hm).value !== 1 || bodyOf(ym).value !== 1) continue;
          if (hm.entry.step.op !== 'count.project') continue;
          if (!resolvedRecords(hm.entry, published).some(record => record &&
              (record.key === G.key ||
                (isCount(record, 'max', 1) && sameCells(sorted(bodyOf(record).cells), Gcells) &&
                  record.entry === G.entry))))
            continue;
          if (ym.entry.step.op !== 'count.source') continue;

          const diffImplicationEntries = entries.filter(entry =>
            entry.step.op === 'bool.difference-implication' &&
            (entry.step.premises || []).some(ref => refKey(normalizeRef(ref)) === compareRecord.key));
          const diffImpByCell = new Map(), diffImpRecords = [];
          for (const entry of diffImplicationEntries) {
            for (const claim of entry.step.claims) {
              const record = published.get(refKey(propRef(entry, claim)));
              if (!record || record.prop.theory !== 'implication') continue;
              const body = record.prop.body;
              if (body.when?.val !== 1 || body.then?.val !== 1 || body.then?.cell !== y ||
                  !C.includes(body.when?.cell)) continue;
              if (!diffImpByCell.has(body.when.cell)) diffImpByCell.set(body.when.cell, record);
              diffImpRecords.push(record);
            }
          }
          if (!C.every(cell => diffImpByCell.has(cell))) continue;

          comparison = {
            compare: compareRecord,
            C, y, H: Hcells, G, F,
            sourceAnchor,
            extra,
            parity, upper,
            hMax: hm, yMax: ym,
            diffImplications: diffImpByCell,
            diffImplicationRecords: diffImpRecords,
          };
          break;
        }
        if (comparison) break;
      }
      if (comparison) break;
    }
    if (!comparison) return reject('找不到可用的同雷数比较链');

    const Fcells = sorted(bodyOf(comparison.F).cells);
    const directImplications = new Map();
    const directEntries = entries.filter(entry => entry.step.op === 'bool.count-implication' &&
      (entry.step.premises || []).some(ref =>
        refKey(normalizeRef(ref)) === comparison.F.key));
    for (const entry of directEntries) {
      for (const claim of entry.step.claims) {
        const record = published.get(refKey(propRef(entry, claim)));
        if (!record || !isImplication(record, record.prop.body?.when?.cell, target.cell, 0))
          continue;
        const from = record.prop.body.when.cell;
        if (Fcells.includes(from) && from !== target.cell && !directImplications.has(from))
          directImplications.set(from, record);
      }
    }
    const yDirect = directImplications.get(comparison.y);
    if (!yDirect) return reject('缺少 y 推出目标空的蕴含');

    for (const cell of R) {
      if (comparison.C.includes(cell)) {
        const viaY = comparison.diffImplications.get(cell);
        const route = routeFor.get(cell);
        if (!viaY || !route || route.entry.step.op !== 'bool.transitive')
          return reject('C 格到目标的传递链不符');
        const parts = resolvedRecords(route.entry, published).filter(Boolean);
        if (!parts.some(item => item.key === viaY.key) ||
            !parts.some(item => item.key === yDirect.key))
          return reject('传递蕴含没有接到真实前提');
      } else if (cell === comparison.y || comparison.H.includes(cell)) {
        if (cell === target.cell || !directImplications.has(cell))
          return reject('余区其余格没有直接蕴含');
        if (routeFor.get(cell).key !== directImplications.get(cell).key)
          return reject('覆盖蕴含与直接蕴含不同');
      } else {
        return reject('余区格不属于任何可推出目标的格组');
      }
    }

    const before = Array.from(finalEntry.before);
    return {
      target: { ...target },
      before,
      anchor: {
        cells: Fcells,
        H: comparison.H,
        y: comparison.y,
        exact: comparison.F,
        parity: comparison.parity,
        upper: comparison.upper,
        hMax: comparison.hMax,
        yMax: comparison.yMax,
        base: comparison.G,
        baseClue: comparison.sourceAnchor.clue,
        evenClue: comparison.extra.clue,
      },
      comparison: {
        C: comparison.C,
        y: comparison.y,
        H: comparison.H,
        difference: comparison.compare,
        implications: comparison.diffImplications,
        implicationRecords: comparison.diffImplicationRecords,
      },
      remainder: {
        cells: R,
        extra: Z,
        result: remainderRecord,
        source: sourceLower,
        sourceClue,
        extraCap,
      },
      finish: {
        result: finalRecord,
        routes: routeFor,
        directImplications,
      },
      entries,
      records,
      published,
    };
  }

  function liarLine(api, clue, info) {
    const clueToken = api.clue(clue.cell);
    let intro;
    if (clue.value === 0 && sameCells(info.allowed, [1])) {
      intro = `按 [L]，${clueToken}显示 0；按规则，它周围恰有 1 颗雷。`;
    } else if (clue.value === 1 && info.allowed.length &&
        info.allowed.every(value => value % 2 === 0)) {
      intro = `按 [L]，${clueToken}显示 1；按规则，它周围雷数是偶数。`;
    } else {
      const actual = info.allowed.join(' 或 ');
      intro = `按 [L]，${clueToken}显示 ${clue.value}；按规则，实际只能比显示值少 1 颗或多 1 颗，所以周围会有 ${actual} 颗雷。`;
    }
    if (!info.flags.length) return intro;
    const remaining = info.remaining.join(' 或 ');
    return intro + `扣去已有的 ${info.flags.length} 颗旗，未知邻格里有 ${remaining} 颗雷。`;
  }

  function publicCardReference(api, number) {
    if (typeof api.citation === 'function') return api.citation(number);
    return `<button type="button" class="proof-ref" data-proof-ref="${number}" ` +
      `aria-label="跳转到结论 ${number}">结论 ${number}</button>`;
  }

  const sameState = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((value, cell) => value === b[cell]);

  function entryCardState(entry) {
    if (!entry || !entry.before || !entry.after) fail('结论步骤缺少前后盘面状态');
    const before = Array.from(entry.before), after = Array.from(entry.after);
    if (!before.length || before.length !== after.length)
      fail('结论步骤的前后盘面长度不一致');
    const conclusions = [];
    for (let cell = 0; cell < before.length; cell++) {
      if (before[cell] === after[cell]) continue;
      if (before[cell] !== -1 || ![0, 1].includes(after[cell]))
        fail('结论步骤改动了非未定格');
      conclusions.push({ cell, val: after[cell] });
    }
    return { before, after, conclusions, scope: entry.scope };
  }

  function sourceInfoAt(proof, record, clue) {
    return sourceInfo(proof, record.entry, clue);
  }

  function cardPlan(plan, proof) {
    const A = plan.target.cell;
    const { H, y, baseClue, evenClue } = plan.anchor;
    const C = plan.comparison.C;
    const R = plan.remainder.cells, Z = plan.remainder.extra;
    const baseInfo = sourceInfoAt(proof, plan.anchor.base, baseClue);
    const evenInfo = sourceInfoAt(proof, plan.anchor.parity, evenClue);
    if (!baseInfo || !evenInfo) fail('授权线索没有通过重算');
    const definitions = [];

    definitions.push({
      css: 'punified-card pliar-count-anchor',
      reserved: [
        { cells: H, color: COLORS.exact },
        { cells: C, color: COLORS.shared },
      ],
      entry: plan.anchor.exact.entry,
      describe: api => {
        const a = api.letter(A);
        const b = api.cell(y);
        const h = api.group(H);
        const c = api.group(C);
        const lines = [
          `目标${a}在${h}中。`,
          liarLine(api, baseClue, baseInfo) +
            `这条线索看到的未知邻格正是${h}和${c}，所以${h}与${c}合起来恰有 1 颗雷。`,
          liarLine(api, evenClue, evenInfo) +
            `它看到的未知邻格是${c}和${b}，所以${c}与${b}合起来有偶数颗雷。`,
          `${h}与${c}合起来是奇数颗，${b}与${c}合起来是偶数颗。两边共同含有${c}；共同的雷一样多，去掉后两边的奇偶变化也相同，所以剩下的${h}与${b}仍然一奇一偶，合起来是奇数颗雷。`,
          `奇偶比较的通用说明：${api.wiki('l-parity-comparison','独有的两侧仍然一奇一偶')}。`,
          `${api.clue(baseClue.cell)}的这些未知邻格总共只有 1 颗雷，所以${h}至多 1 颗；${b}只有一格，也至多 1 颗。${h}与${b}合起来最多 2 颗，又必须是奇数颗，因此恰有 1 颗雷。`,
        ];
        return { title: `${a}所在的${h}与${b}合起来恰有一颗雷`, text: lines };
      },
      proof: {
        conclusions: [plan.anchor.exact.ref],
        premises: [
          plan.anchor.base.ref,
          plan.anchor.parity.ref,
          plan.anchor.hMax.ref,
          plan.anchor.yMax.ref,
          plan.anchor.upper.ref,
        ],
        clues: [baseClue.cell, evenClue.cell],
        groups: [
          { cells: H, color: COLORS.exact },
          { cells: C, color: COLORS.shared },
          { cells: [y], color: 'letter' },
        ],
      },
    });

    definitions.push({
      css: 'punified-card pliar-count-compare',
      reserved: [
        { cells: H, color: COLORS.exact },
        { cells: C, color: COLORS.shared },
      ],
      entry: plan.comparison.difference.entry,
      describe: api => {
        const a = api.letter(A);
        const b = api.cell(y);
        const c = api.group(C);
        const h = api.group(H);
        return {
          title: `${c}与${b}的雷数相同`,
          text: [
            `目标${a}在${h}中。`,
            `${api.clue(baseClue.cell)}看到的${c}与${h}合起来恰有 1 颗雷；前面推出的${h}与${b}合起来也恰有 1 颗雷。`,
            `两边共同含有${h}，${h}里的雷在两边相同，所以${c}与${b}的雷数相同。`,
            `${b}只有一格，因此${c}与${b}只能同为 0 颗或同为 1 颗；${c}中只要有一格是雷，${b}就也是雷。`,
          ],
        };
      },
      proof: {
        conclusions: [
          plan.comparison.difference.ref,
          ...plan.comparison.implicationRecords.map(record => record.ref),
        ],
        premises: [plan.anchor.base.ref, plan.anchor.exact.ref],
        clues: [baseClue.cell],
        groups: [
          { cells: H, color: COLORS.exact },
          { cells: C, color: COLORS.shared },
          { cells: [y], color: 'letter' },
        ],
      },
    });

    definitions.push({
      css: 'punified-card pliar-count-remainder',
      reserved: [
        { cells: R, color: COLORS.remainder },
        { cells: Z, color: COLORS.extra },
      ],
      entry: plan.remainder.result.entry,
      describe: api => {
        const a = api.letter(A);
        const r = api.group(R);
        const z = api.group(Z);
        const q = api.clue(plan.remainder.sourceClue.cell);
        const need = plan.remainder.source.prop.body.value;
        return {
          title: `${r}中至少有一颗雷`,
          text: [
            `按 [L]，${q}看到的未知邻格至少有 ${need} 颗雷。`,
            `${q}还看到${z}，这里只有 ${Z.length} 格；这些格全放雷也只有 ${Z.length} 颗，仍不到 ${need} 颗。`,
            `所以${q}其余看到的${r}中至少有一颗雷。目标${a}不在这两组里。`,
          ],
        };
      },
      proof: {
        conclusions: [plan.remainder.result.ref],
        premises: [
          plan.remainder.source.ref,
          plan.remainder.extraCap.ref,
        ],
        clues: [plan.remainder.sourceClue.cell],
        groups: [
          { cells: R, color: COLORS.remainder },
          { cells: Z, color: COLORS.extra },
          { cells: [A], color: 'letter' },
        ],
      },
    });

    definitions.push({
      css: 'punified-card pliar-count-finish',
      reserved: [{ cells: R, color: COLORS.remainder }],
      entry: plan.finish.result.entry,
      describe: (api, refs) => {
        const a = api.letter(A);
        const b = api.cell(y);
        const r = api.group(R);
        const blueName = imageName(COLORS.exact);
        const orangeName = imageName(COLORS.shared);
        const fromRemainder = refs.cite(api, plan.remainder.result.ref);
        const fromAnchor = refs.cite(api, plan.anchor.exact.ref);
        const fromComparison = refs.cite(api, plan.comparison.difference.ref);
        return {
          title: `${a}为空`,
          text: [
            `由${fromRemainder}，${r}中至少有一颗雷。`,
            `由${fromAnchor}，${blueName}与${b}合起来恰有 1 颗雷。因为${a}在${blueName}中：只要${b}有雷，或${blueName}中除${a}外的格有雷，${a}就一定为空。`,
            `由${fromComparison}，${orangeName}中有雷时，${b}也是雷；所以${orangeName}中的雷也会先带出${b}，再推出${a}为空。`,
            `${r}的每一格都在${orangeName}、${b}或${blueName}中除${a}外的位置里。因此${r}里保证存在的那颗雷，已经由前面的关系推出${a}为空。`,
          ],
        };
      },
      proof: {
        conclusions: [plan.finish.result.ref],
        premises: [
          plan.remainder.result.ref,
          plan.anchor.exact.ref,
          plan.comparison.difference.ref,
          ...R.map(cell => plan.finish.routes.get(cell).ref),
        ],
        clues: [],
        groups: [
          { cells: R, color: COLORS.remainder },
          { cells: [y], color: 'letter' },
          { cells: [A], color: 'letter' },
        ],
      },
    });
    return definitions;
  }

  function assertPlain(result, definitions) {
    for (const card of result.cards) {
      if (/[?？]$/.test(card.title.replace(/<[^>]*>/g, '')))
        fail('标题必须直接写结论，不能写成问句');
      if (BANNED.test(card.title) || BANNED.test(card.text))
        fail('卡片正文含有妨碍直接看盘的抽象术语');
    }
    if (result.cards.length !== definitions.length) fail('卡片数量与计划不一致');
  }

  function render(proof, traceOrEntries, options = {}) {
    const analysis = analyze(proof, traceOrEntries);
    if (!analysis) return null;
    const definitions = cardPlan(analysis, proof);
    const writer = options.writer || View.createProofWriter(proof);
    const states = definitions.map(definition => entryCardState(definition.entry));
    const numbers = definitions.map((_, index) =>
      Number.isInteger(options.number) ? options.number + index : index + 1);
    const owners = new Map();
    for (const [index, definition] of definitions.entries()) {
      for (const ref of definition.proof.conclusions) {
        if (!owners.has(refKey(ref))) owners.set(refKey(ref), numbers[index]);
      }
    }
    const cards = definitions.map((definition, index) => {
      const number = numbers[index];
      const state = states[index];
      const cardReferences = [];
      const refs = {
        cite(api, ref) {
          const owner = owners.get(refKey(ref));
          if (!Number.isInteger(owner) || owner >= number)
            fail('最终卡只能引用前面已经渲染的实际卡');
          if (!cardReferences.includes(owner)) cardReferences.push(owner);
          return publicCardReference(api, owner);
        },
      };
      const card = writer.card({
        number,
        before: state.before.slice(),
        conclusions: state.conclusions.slice(),
        reserved: definition.reserved,
        css: definition.css,
        describe: api => definition.describe(api, refs),
      });
      if (!sameState(card.after, state.after))
        fail(`第 ${number} 张卡的盘面状态与其结论步骤不一致`);
      card.before = state.before.slice();
      card.scope = state.scope;
      card.role = 'derive';
      card.proof = structuredClone(definition.proof);
      card.proof.number = number;
      card.proof.scope = state.scope;
      card.proof.role = 'derive';
      card.proof.cardReferences = cardReferences.slice();
      return card;
    });

    const targetLetter = cards[0]?.opts?.letters?.get(analysis.target.cell);
    if (targetLetter !== 'A') fail('目标必须固定显示为 A');
    for (const card of cards) {
      if (card.opts.letters.get(analysis.target.cell) !== 'A')
        fail('每张卡都要把目标保持为 A');
      for (const group of card.references.groups) {
        if (group.length < 2) continue;
        if (!group.every(cell => card.opts.regionColors.has(cell)))
          fail('多格格组必须着色');
      }
    }
    const colorChecks = [
      [cards[0], analysis.anchor.H, COLORS.exact],
      [cards[0], analysis.comparison.C, COLORS.shared],
      [cards[1], analysis.anchor.H, COLORS.exact],
      [cards[1], analysis.comparison.C, COLORS.shared],
      [cards[2], analysis.remainder.cells, COLORS.remainder],
      [cards[2], analysis.remainder.extra, COLORS.extra],
      [cards[3], analysis.remainder.cells, COLORS.remainder],
    ];
    for (const [card, cells, color] of colorChecks) {
      if (cells.length < 2) continue;
      if (!cells.every(cell => card.opts.regionColors.get(cell) === color))
        fail('格组颜色与计划不一致');
    }

    const result = {
      analysis,
      writer,
      cards,
      html: writer.html(proof, cards, options.assumedCells || []),
      text: writer.text(cards),
    };
    assertPlain(result, definitions);
    return result;
  }

  return {
    COLORS,
    readReplay,
    analyze,
    render,
    html: (proof, trace, options) => render(proof, trace, options)?.html || null,
    text: (proof, trace, options) => render(proof, trace, options)?.text || null,
  };
});
