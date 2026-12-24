/*
 * Strict reader for complete [D] partner-exclusion direct chains.
 *
 * Two complete, publicly replayable v2 direct shapes are recognized:
 *
 * 1. Remainder-cover chain
 *   clue exact count  -  known-mine contact cap  ->  remainder floor
 *   partner implication -> partner exclusion -> count implication
 *   same for a known-mine contact cap -> count implication
 *   partner implication + safe implication     ->  transitive safe implication
 *   floor + one safe implication per floor cell -> bool.cover target empty
 *
 * 2. Count-derived partner-exclusion chain
 *   four exact clue counts -> two compared exact sums -> zero difference
 *   zero difference -> mine implication -> partner exclusion
 *   contact cap + partner exclusion -> partner cover -> target empty
 *
 * All cells, clue numbers, bounds, and route order are read from the verified
 * replay. Nothing about any sample board is stored here. Every replay step
 * must be used by exactly one reader card, and every intermediate published
 * fact must feed a later step; fragments, branches, extra steps, and tampered
 * traces are rejected.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(
      require('./proof_core.js'),
      require('./proof_view.js'),
      require('./proof_certificate.js'),
      require('./proof_domino_implication.js'),
      require('./proof_domino_partner_exclusion.js'),
      require('./proof_domino_known_mine_contact.js'),
      require('./proof_domino_partner_exclusion_view.js'),
      require('./proof_domino_known_mine_contact_view.js'),
      require('./proof_domino_partner_cover_view.js')
    );
  else
    root.HintProofDominoPartnerExclusionChainView = factory(
      root.HintProofCore,
      root.HintProofView,
      root.HintProofCertificate,
      root.HintProofDominoImplication,
      root.HintProofDominoPartnerExclusion,
      root.HintProofDominoKnownMineContact,
      root.HintProofDominoPartnerExclusionView,
      root.HintProofDominoKnownMineContactView,
      root.HintProofDominoPartnerCoverView
    );
})(typeof self !== 'undefined' ? self : this,
function (Core, View, Certificate, DominoImplication, Exclusion, Contact,
  ExclusionView, ContactView, PartnerCoverView) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const OTHER_RULES = [
    'multi', 'liar', 'wall', 'cancellation', 'cross', 'conn', 'outside',
    'quad', 'triple', 'p', 'e', 'snake', 'balance',
  ];
  const MAX_FLOOR_CELLS = 8;
  const BANNED = /名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|矛盾|如果|undefined|NaN|\u0001|\u0002|[=≤≥+−]/;
  const fail = message => { throw new Error('[D] 搭档排斥整链图卡：' + message); };

  const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const empty = value => Array.isArray(value) && value.length === 0;
  const sorted = cells => cells.slice().sort((a, b) => a - b);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const same = (a, b) => stable(a) === stable(b);
  const plainText = value => String(value).replace(/<[^>]*>/g, '');

  function normalize(value) {
    if (value === null || typeof value !== 'object') return value;
    if (ArrayBuffer.isView(value)) return Array.from(value);
    if (Array.isArray(value)) return value.map(normalize);
    const out = {};
    for (const key of Object.keys(value).sort()) {
      if (value[key] === undefined) continue;
      out[key] = normalize(value[key]);
    }
    return out;
  }
  const stable = value => JSON.stringify(normalize(value));

  const validState = (cells, n) => Array.isArray(cells) && cells.length === n &&
    cells.every(value => value === UNK || value === SAFE || value === MINE);

  function canonicalRef(ref) {
    if (!plain(ref)) return null;
    const keys = Object.keys(ref);
    if (ref.kind === 'clue') {
      if (keys.some(key => !['kind', 'cell'].includes(key)) ||
          !Number.isInteger(ref.cell) || ref.cell < 0) return null;
      return { kind: 'clue', cell: ref.cell };
    }
    if (keys.some(key => !['kind', 'scope', 'id'].includes(key))) return null;
    if ((ref.kind === undefined || ref.kind === 'prop') &&
        typeof ref.scope === 'string' && Number.isSafeInteger(ref.id) && ref.id >= 1)
      return { kind: 'prop', scope: ref.scope, id: ref.id };
    return null;
  }
  const refKey = ref => stable({ kind: ref.kind, scope: ref.scope, id: ref.id });

  function isOrthogonal(N, a, b) {
    const ar = Math.floor(a / N), ac = a % N;
    const br = Math.floor(b / N), bc = b % N;
    return Math.abs(ar - br) + Math.abs(ac - bc) === 1;
  }

  const countBody = record =>
    record?.prop?.theory === 'count' && plain(record.prop.body) ? record.prop.body : null;
  const implicationBody = record =>
    record?.prop?.theory === 'implication' && plain(record.prop.body) &&
    plain(record.prop.body.when) && plain(record.prop.body.then)
      ? record.prop.body : null;

  function cnNumber(number) {
    return ['零', '一', '两', '三', '四', '五', '六', '七', '八'][number] || String(number);
  }

  function verifiedTrace(proof, suppliedTrace) {
    if (!plain(proof) || proof.version !== 2 || proof.mode !== 'direct' ||
        proof.domino !== true)
      fail('需要完整的 v2 [D] 直接证明');
    if (proof.total != null) fail('严格整链不读取总雷数');
    for (const key of OTHER_RULES)
      if (proof[key] === true) fail('严格整链不接受混合规则：' + key);
    if (proof.coloring !== undefined && proof.coloring !== 'checker')
      fail('不支持的棋盘染色');
    const N = proof.N, n = N * N;
    if (!Number.isInteger(N) || N < 1 || !Core.validRows(N, proof.rows))
      fail('盘面行无效');
    if (!Core.validTarget(proof.target, n)) fail('目标格无效');
    if (proof.target.value !== SAFE) fail('当前整链视图只解释目标为空');
    if (!validState(proof.facts, n) ||
        !same(proof.facts, Array.from(Core.parseRows(N, proof.rows))))
      fail('证明初始事实与盘面不符');
    const root = proof.root;
    if (!plain(root) || root.scope !== 'root' || root.direct !== true)
      fail('需要根作用域的直接证明');
    if (!empty(root.imports) || !empty(root.assumptions))
      fail('严格整链不接受导入或假设');
    if (!plain(root.finish) || root.finish.type !== 'goal')
      fail('证明终点不是目标结论');
    if (!Array.isArray(root.steps) || !root.steps.length)
      fail('证明没有步骤');
    for (const step of root.steps) {
      if (!plain(step) || step.kind !== 'operator' ||
          !Array.isArray(step.children) || step.children.length)
        fail('严格整链只接受无分支的原子步骤');
      if (!plain(step.args)) fail('步骤缺少参数对象');
      if (!Array.isArray(step.claims) || step.claims.length !== 1)
        fail('严格整链每步必须只发表一条结论');
    }

    const checked = Certificate.verifyProof(structuredClone(proof));
    if (!checked.ok)
      fail('公共重放失败：' + (checked.errors || []).join('；'));
    const trace = checked.trace;
    if (!plain(trace) || trace.scope !== 'root' || trace.version !== 2 ||
        trace.status !== 'proved')
      fail('公共重放轨迹不是已完成的根直接证明');
    if (!empty(trace.imports) || !empty(trace.assumptions) ||
        trace.children !== undefined && !empty(trace.children))
      fail('公共重放轨迹带有导入、假设或子分支');
    if (!plain(trace.finish) || trace.finish.type !== 'goal' ||
        !same(trace.target, proof.target))
      fail('公共重放目标不符');
    if (!validState(trace.before, n) || !validState(trace.assumed, n) ||
        !validState(trace.after, n))
      fail('重放状态无效');
    if (!same(trace.before, proof.facts) || !same(trace.assumed, trace.before))
      fail('重放初始状态不符');
    if (!Array.isArray(trace.steps) || trace.steps.length !== root.steps.length)
      fail('重放步骤数与证明不符');
    if (suppliedTrace !== undefined && suppliedTrace !== null &&
        !same(trace, suppliedTrace))
      fail('传入的轨迹与公共重放不一致');
    return { trace, initial: Array.from(proof.facts), target: { ...proof.target }, N, n };
  }

  function readRecords(proof, info) {
    const { trace, initial, target, N, n } = info;
    const ctx = {
      N, n, rows: proof.rows.slice(), facts: initial.slice(), adj: Core.buildAdj(N),
      clues: (proof.clues || []).map(clue => ({ ...clue })),
      target: { ...target }, domino: true, version: 2,
    };
    const entries = trace.steps, records = [], byKey = new Map();
    let previousAfter = initial.slice();
    if (!same(entries[0].before, initial)) fail('首步状态与初始盘面不符');
    for (let index = 0; index < entries.length; index++) {
      const entry = entries[index], step = entry.step;
      if (entry.index !== index) fail('重放步骤序号错位');
      if (entry.scope !== 'root' || entry.version !== 2)
        fail('重放步骤不在根作用域');
      if (!Array.isArray(entry.children) || entry.children.length)
        fail('重放步骤带有子分支');
      if (!same(entry.before, previousAfter)) fail('重放前后状态不连续');
      if (!validState(entry.before, n) || !validState(entry.after, n))
        fail('重放状态无效');
      if (!plain(step) || step.kind !== 'operator' ||
          !Array.isArray(step.children) || step.children.length)
        fail('步骤不是无分支的原子算子');
      if (!plain(step.args)) fail('严格整链步骤缺少参数对象');
      if (!Array.isArray(step.claims) || step.claims.length !== 1)
        fail('步骤结论数不为 1');
      if (!Array.isArray(step.premises) || !Array.isArray(entry.premises) ||
          step.premises.length !== entry.premises.length)
        fail('前提引用数量不符');
      const premises = [];
      for (let i = 0; i < step.premises.length; i++) {
        const raw = canonicalRef(step.premises[i]);
        const resolved = entry.premises[i];
        if (!raw || !plain(resolved)) fail('无法规范前提引用');
        const resolvedRef = canonicalRef(resolved.ref);
        if (!resolvedRef || !same(raw, resolvedRef))
          fail('步骤前提与重放解析出的引用不一致');
        if (raw.kind === 'prop') {
          const prior = byKey.get(refKey(raw));
          if (!prior) fail('引用了尚未发表的结论');
          if (!same(prior.prop, resolved.prop))
            fail('重放前提内容与已发表结论不符');
          premises.push({ record: prior });
        } else {
          if (resolved.prop) fail('线索前提不应解析为命题');
          premises.push({ clue: raw.cell });
        }
      }
      const claim = step.claims[0];
      if (!plain(claim) || !Number.isInteger(claim.id) || !plain(claim.prop))
        fail('结论结构无效');
      const ref = { kind: 'prop', scope: entry.scope, id: claim.id };
      const key = refKey(ref);
      if (byKey.has(key)) fail('重复发表同一结论');
      const facts = Array.isArray(entry.facts) ? entry.facts : [];
      const fact = facts.find(item => item && (item.kind || 'prop') === 'prop' &&
        item.scope === entry.scope && item.id === claim.id);
      if (!fact || !same(fact.content, claim.prop))
        fail('重放记录没有按步骤发表该结论');
      const record = {
        index, entry, step, ref, key, op: step.op,
        prop: structuredClone(claim.prop),
        body: structuredClone(claim.prop.body),
        premises,
      };
      records.push(record);
      byKey.set(key, record);
      previousAfter = Array.from(entry.after);
    }
    if (!same(previousAfter, trace.after)) fail('末步状态与重放终点不符');
    return { ctx, entries, records, byKey, initial, target };
  }

  function analyzeRemainderStrict(proof, suppliedTrace) {
    const checked = verifiedTrace(proof, suppliedTrace);
    const { ctx, entries, records, initial, target } = readRecords(proof, checked);
    const n = ctx.n;

    const last = records[records.length - 1];
    if (!last) fail('证明没有步骤');
    for (let i = 0; i < records.length - 1; i++)
      if (!same(entries[i].before, entries[i].after))
        fail('最后一步之前不得改变盘面');
    const beforeLast = Array.from(last.entry.before);
    const afterLast = Array.from(last.entry.after);
    if (beforeLast[target.cell] !== UNK || afterLast[target.cell] !== SAFE)
      fail('末步没有把目标从未定推出为空');
    for (let cell = 0; cell < n; cell++)
      if (cell !== target.cell && beforeLast[cell] !== afterLast[cell])
        fail('末步改变了目标之外的盘面');
    if (last.step.op !== 'bool.cover' || last.prop.theory !== 'bool' ||
        !plain(last.body) || last.body.cell !== target.cell || last.body.val !== SAFE)
      fail('末步不是目标为空的覆盖结论');
    for (const record of records)
      if (Object.keys(record.step.args).length)
        fail('严格整链步骤参数必须为空');

    const coverPremises = last.premises.map(item => {
      if (!item.record) fail('覆盖步骤引用了尚未发表的线索');
      return item.record;
    });
    if (coverPremises.length < 2) fail('覆盖步骤前提不足');
    const floorRecord = coverPremises[0];
    const floorBody = countBody(floorRecord);
    if (!floorBody || !['min', 'exact'].includes(floorBody.side) ||
        !Number.isInteger(floorBody.value) || floorBody.value < 1 ||
        !Array.isArray(floorBody.cells))
      fail('覆盖步骤第一条前提不是至少一颗雷的下界');
    const R = sorted(floorBody.cells);
    if (!R.length || !R.every(cell => Number.isInteger(cell) && cell >= 0 &&
        cell < n && initial[cell] === UNK))
      fail('下界格组无效或不在初始未知格中');
    if (R.includes(target.cell)) fail('下界格组包含目标');
    if (R.length > MAX_FLOOR_CELLS) fail('严格整链卡片数超过上限');

    const safeImps = new Map();
    for (let i = 1; i < coverPremises.length; i++) {
      const record = coverPremises[i];
      const body = implicationBody(record);
      if (!body || body.when.val !== MINE ||
          body.then.cell !== target.cell || body.then.val !== SAFE)
        fail('覆盖步骤包含不指向目标为空的蕴含');
      const cell = body.when.cell;
      if (!R.includes(cell)) fail('覆盖蕴含引用了下界格组之外的格');
      if (safeImps.has(cell)) fail('同一格出现多条覆盖蕴含');
      safeImps.set(cell, record);
    }
    if (safeImps.size !== R.length || coverPremises.length !== R.length + 1)
      fail('覆盖蕴含没有逐一覆盖下界格组');

    if (floorRecord.step.op !== 'count.remainder' || !floorBody ||
        floorBody.side !== 'min')
      fail('下界不是计数余量结论');
    const floorPremises = floorRecord.premises.map(item => {
      if (!item.record) fail('余量步骤引用了线索而非计数');
      return item.record;
    });
    if (floorPremises.length !== 2) fail('余量步骤必须由两条已发表计数推出');
    const whole = floorPremises.find(record => {
      const body = countBody(record);
      return body && body.side === 'exact';
    });
    const cap = floorPremises.find(record => record !== whole && (() => {
      const body = countBody(record);
      return body && body.side === 'max' && body.value === 1;
    })());
    if (!whole || !cap) fail('余量步骤缺少精确总数或至多一颗的上界');
    if (whole.step.op !== 'count.source' || cap.step.op !== Contact.OPERATOR)
      fail('余量步骤的来源不是线索计数加已发表接触上界');
    const wholeBody = countBody(whole), capBody = countBody(cap);
    const W = sorted(wholeBody.cells), C = sorted(capBody.cells);
    if (!W.length || !C.length || C.some(cell => !W.includes(cell)))
      fail('上界格组不在线索计数格组内');
    if (R.some(cell => C.includes(cell)))
      fail('余下格组与上界格组重叠');
    if (!sameCells(sorted([...C, ...R]), W))
      fail('上界格组与余下格组没有恰好拼成线索格组');
    if (wholeBody.value - capBody.value !== floorBody.value ||
        wholeBody.value <= capBody.value)
      fail('余量数值关系不符');

    if (whole.premises.length !== 1 || whole.premises[0].clue === undefined)
      fail('线索计数必须只引用一条授权线索');
    if (!Array.isArray(proof.clues) || proof.clues.length !== 1)
      fail('严格整链只接受一条授权线索');
    const clueCell = whole.premises[0].clue, clue = proof.clues[0];
    if (!plain(clue) || clue.cell !== clueCell || !Number.isInteger(clue.value))
      fail('线索计数引用的线索不在授权证据中');
    const adj = ctx.adj[clueCell];
    const unknownNeighbors = sorted(adj.filter(cell => initial[cell] === UNK));
    const flagCount = adj.filter(cell => initial[cell] === MINE).length;
    if (!sameCells(unknownNeighbors, W))
      fail('线索计数格组不是该线索当前看到的全部未知格');
    if (wholeBody.value !== clue.value - flagCount)
      fail('线索计数没有扣除相邻已知雷');
    const capInfo = ContactView.inspect(proof, cap.entry);
    if (!capInfo) fail('接触上界步骤没有通过独立接触检查');
    if (!sameCells(sorted(capInfo.cells), C))
      fail('接触上界格组与结论不符');

    const routesByCell = new Map();
    for (const cell of R) {
      const safeImp = safeImps.get(cell);
      if (safeImp.step.op === 'bool.count-implication') {
        if (safeImp.premises.length !== 1 || !safeImp.premises[0].record)
          fail('计数蕴含前提无效');
        const routeCap = safeImp.premises[0].record;
        const routeBody = countBody(routeCap);
        if (!routeBody || routeBody.side !== 'max' || routeBody.value !== 1 ||
            !Array.isArray(routeBody.cells) || routeBody.cells.length !== 2)
          fail('计数蕴含前提不是两格至多一雷');
        const pair = sorted(routeBody.cells);
        if (!sameCells(pair, sorted([cell, target.cell])))
          fail('计数蕴含的至多一雷对子没有包含该格和目标');
        if (routeCap.step.op === Contact.OPERATOR) {
          const contact = ContactView.inspect(proof, routeCap.entry);
          if (!contact) fail('接触上界没有通过独立检查');
          if (!sameCells(sorted(contact.cells), pair))
            fail('接触上界格组不符');
          routesByCell.set(cell, {
            cell, kind: 'contact', safeImp, cap: routeCap, contact,
            owned: [routeCap, safeImp],
          });
        } else if (routeCap.step.op === Exclusion.OPERATOR) {
          const exclusion = ExclusionView.inspect(proof, routeCap.entry);
          if (!exclusion) fail('搭档排斥上界没有通过独立检查');
          if (!sameCells(sorted(exclusion.cells), pair))
            fail('排斥上界格组不符');
          if (routeCap.premises.length !== 1 || !routeCap.premises[0].record)
            fail('排斥步骤缺少已发表搭档关系');
          const partnerImp = routeCap.premises[0].record;
          if (partnerImp.step.op !== DominoImplication.OPERATOR)
            fail('排斥步骤的前提不是 [D] 唯一搭档关系');
          const partnerInfo = DominoImplication.inspect(ctx, {
            st: Array.from(partnerImp.entry.before), facts: [],
            scope: 'root', version: 2,
          }, partnerImp.prop);
          if (!partnerInfo) fail('搭档蕴含没有通过 [D] 唯一可行搭档检查');
          if (partnerInfo.when.cell !== exclusion.x ||
              partnerInfo.then.cell !== exclusion.y)
            fail('排斥前提的端点与蕴含不符');
          routesByCell.set(cell, {
            cell, kind: 'exclusion', safeImp, cap: routeCap,
            exclusion, partnerImp, partnerInfo,
            owned: [partnerImp, routeCap, safeImp],
          });
        } else {
          fail('未知的至多一雷来源：' + routeCap.step.op);
        }
      } else if (safeImp.step.op === 'bool.transitive') {
        if (safeImp.premises.length !== 2 ||
            !safeImp.premises[0].record || !safeImp.premises[1].record)
          fail('传递蕴含必须由两条已发表蕴含推出');
        const first = safeImp.premises[0].record;
        const second = safeImp.premises[1].record;
        const firstBody = implicationBody(first), secondBody = implicationBody(second);
        if (!firstBody || firstBody.when.val !== MINE ||
            firstBody.then.val !== MINE || firstBody.when.cell !== cell)
          fail('传递前件不是该格的雷推出雷');
        const middle = firstBody.then.cell;
        if (!secondBody || secondBody.when.cell !== middle ||
            secondBody.when.val !== MINE || secondBody.then.cell !== target.cell ||
            secondBody.then.val !== SAFE)
          fail('传递后件没有接到目标为空');
        if (!R.includes(middle) || middle === cell)
          fail('传递中间格不在下界格组内或成环');
        if (safeImps.get(middle) !== second)
          fail('传递后件不是该中间格用于覆盖的同一条结论');
        if (first.step.op !== DominoImplication.OPERATOR)
          fail('传递前件不是 [D] 唯一可行搭档关系');
        const partnerInfo = DominoImplication.inspect(ctx, {
          st: Array.from(first.entry.before), facts: [],
          scope: 'root', version: 2,
        }, first.prop);
        if (!partnerInfo) fail('传递前件没有通过 [D] 唯一可行搭档检查');
        routesByCell.set(cell, {
          cell, kind: 'transitive', safeImp, partnerImp: first,
          partnerInfo, dependency: middle, second,
          owned: [first, safeImp],
        });
      } else {
        fail('格到目标的蕴含既不是计数蕴含也不是传递蕴含：' + safeImp.step.op);
      }
    }
    if (routesByCell.size !== R.length) fail('下界格组没有逐一得到蕴含路线');

    const direct = [...routesByCell.values()]
      .filter(route => route.kind !== 'transitive')
      .sort((a, b) => {
        const rank = route => route.kind === 'exclusion' ? 0 : 1;
        return rank(a) - rank(b) || a.cell - b.cell;
      });
    const transitive = [...routesByCell.values()]
      .filter(route => route.kind === 'transitive');
    const placed = new Set(direct.map(route => route.cell));
    const pending = new Map(transitive.map(route => [route.cell, route]));
    const ordered = direct.slice();
    while (pending.size) {
      const ready = [...pending.values()].filter(route =>
        placed.has(route.dependency) || !routesByCell.has(route.dependency))
        .sort((a, b) => a.cell - b.cell);
      if (!ready.length) fail('传递蕴含路线成环');
      const next = ready[0];
      if (!placed.has(next.dependency))
        fail('传递路线的中间格缺少已排在前面的路线');
      ordered.push(next);
      placed.add(next.cell);
      pending.delete(next.cell);
    }
    if (ordered.length !== R.length) fail('蕴含路线数量不符');

    const routeCard = new Map();
    ordered.forEach((route, index) => {
      route.cardNumber = index + 2;
      routeCard.set(route.cell, route.cardNumber);
    });
    const coverNumber = ordered.length + 2;

    const ownership = new Map();
    const own = (recordsList, label) => {
      for (const record of recordsList) {
        if (ownership.has(record.index))
          fail('同一步被两张图卡重复使用：' + record.index);
        ownership.set(record.index, label);
      }
    };
    own([whole, cap, floorRecord], 1);
    ordered.forEach(route => own(route.owned, route.cardNumber));
    own([last], coverNumber);
    if (ownership.size !== records.length)
      fail('严格整链没有恰好覆盖全部重放步骤');
    for (let index = 0; index < records.length; index++)
      if (!ownership.has(index)) fail('重放步骤未被图卡覆盖：' + index);
    const consumed = new Set();
    for (const record of records)
      for (const premise of record.premises)
        if (premise.record) consumed.add(premise.record.key);
    for (const record of records)
      if (record !== last && !consumed.has(record.key))
        fail('存在没有后续使用的已发表结论：' + record.key);

    return {
      N: ctx.N, n, target, initial, finalAfter: afterLast,
      clue: { cell: clueCell, value: clue.value },
      floor: {
        record: floorRecord, source: whole, cap, capInfo,
        R, C, W, wholeValue: wholeBody.value, value: floorBody.value,
        owned: [whole, cap, floorRecord],
      },
      routes: ordered,
      routeCard,
      cover: { record: last, cardNumber: coverNumber, owned: [last] },
      kind: 'remainder-cover', records, entries, ctx,
    };
  }

  const COUNT_SOURCE = 'count.source';
  const COUNT_COMPARE = 'count.compare';
  const DIFFERENCE_IMPLICATION = 'bool.difference-implication';

  function hasEmptyArgs(record) {
    return plain(record.step.args) && Object.keys(record.step.args).length === 0;
  }

  function validCells(cells, n, allowEmpty = false) {
    if (!Array.isArray(cells) || !allowEmpty && !cells.length ||
        cells.some(cell => !Number.isInteger(cell) || cell < 0 || cell >= n))
      return null;
    const ordered = sorted(cells);
    return new Set(ordered).size === ordered.length ? ordered : null;
  }

  function exactRelation(record, n) {
    const prop = record?.prop, body = record?.body;
    if (!plain(prop) || !plain(body) || body.side !== 'exact' ||
        !Number.isInteger(body.value))
      return null;
    if (prop.theory === 'count') {
      const positive = validCells(body.cells, n);
      if (!positive || body.value < 0 || body.value > positive.length) return null;
      return { positive, negative: [], side: 'exact', value: body.value };
    }
    if (prop.theory === 'color-difference') {
      const positive = validCells(body.positive, n, true);
      const negative = validCells(body.negative, n, true);
      if (!positive || !negative) return null;
      return { positive, negative, side: 'exact', value: body.value };
    }
    return null;
  }

  function sameRelation(a, b) {
    return !!a && !!b && a.side === 'exact' && b.side === 'exact' &&
      a.value === b.value && sameCells(a.positive, b.positive) &&
      sameCells(a.negative, b.negative);
  }

  function combineRelations(relations, signs) {
    const weights = new Map();
    let value = 0;
    for (let index = 0; index < relations.length; index++) {
      const relation = relations[index], sign = signs[index];
      if (!relation || sign !== 1 && sign !== -1) return null;
      value += sign * relation.value;
      for (const cell of relation.positive)
        weights.set(cell, (weights.get(cell) || 0) + sign);
      for (const cell of relation.negative)
        weights.set(cell, (weights.get(cell) || 0) - sign);
    }
    const positive = [], negative = [];
    for (const [cell, weight] of weights) {
      if (weight === 0) continue;
      if (weight === 1) positive.push(cell);
      else if (weight === -1) negative.push(cell);
      else return null;
    }
    return { positive: sorted(positive), negative: sorted(negative), side: 'exact', value };
  }

  function inspectCountSource(proof, record, initial, n) {
    if (record.step.op !== COUNT_SOURCE || !hasEmptyArgs(record) ||
        record.premises.length !== 1 || record.premises[0].clue === undefined)
      fail('线索计数步骤结构不符');
    const relation = exactRelation(record, n);
    if (!relation || relation.negative.length || !relation.positive.length ||
        relation.positive.some(cell => initial[cell] !== UNK))
      fail('线索计数结论不是初始未知格的恰有雷数');
    const clueCell = record.premises[0].clue;
    const clue = (proof.clues || []).find(item => item?.cell === clueCell);
    if (!plain(clue) || !Number.isInteger(clue.value))
      fail('线索计数引用了证据之外的线索');
    return {
      record, clue: { cell: clue.cell, value: clue.value },
      cells: relation.positive.slice(), value: relation.value,
    };
  }

  function inspectCountCompare(record, kind, n) {
    if (record.step.op !== COUNT_COMPARE ||
        !plain(record.step.args) ||
        Object.keys(record.step.args).length !== 1 ||
        !Array.isArray(record.step.args.signs))
      fail('计数比较步骤参数不符');
    const signs = record.step.args.signs;
    if (record.premises.length !== signs.length || !signs.length ||
        signs.some(sign => sign !== 1 && sign !== -1) ||
        !record.premises.every(item => item.record))
      fail('计数比较前提与符号不符');
    if (kind === 'add-two' &&
        !(signs.length === 2 && signs[0] === 1 && signs[1] === 1))
      fail('合成计数必须把两条计数一起相加');
    if (kind === 'zero-two' &&
        !(signs.length === 2 &&
          (signs[0] === 1 && signs[1] === -1 || signs[0] === -1 && signs[1] === 1)))
      fail('零差步骤必须比较两条计数');
    const relations = record.premises.map(item => exactRelation(item.record, n));
    if (relations.some(relation => !relation)) fail('计数比较前提不是恰有计数');
    const relation = combineRelations(relations, signs);
    const claimed = exactRelation(record, n);
    if (!relation || !claimed || !sameRelation(relation, claimed))
      fail('计数比较结论与前提不符');
    return {
      record, premises: record.premises.map(item => item.record),
      signs: signs.slice(), relation,
    };
  }

  function inspectCombinedCount(proof, record, initial, n) {
    const compared = inspectCountCompare(record, 'add-two', n);
    if (compared.premises.length !== 2 || compared.relation.negative.length)
      fail('两张来源计数必须合成为只增不减的格组');
    const sources = compared.premises.map(item => inspectCountSource(proof, item, initial, n));
    if (sources[0].record.index === sources[1].record.index)
      fail('合成计数重复使用同一条来源');
    return {
      record, sources, cells: compared.relation.positive.slice(),
      value: compared.relation.value,
    };
  }

  function analyzeCountDerivedStrict(proof, suppliedTrace) {
    const checked = verifiedTrace(proof, suppliedTrace);
    const loaded = readRecords(proof, checked);
    const { ctx, entries, records, initial, target } = loaded;
    const n = ctx.n;
    const last = records[records.length - 1];
    if (!last) fail('证明没有步骤');
    for (let i = 0; i < records.length - 1; i++)
      if (!same(entries[i].before, entries[i].after))
        fail('最后一步之前不得改变盘面');
    const beforeLast = Array.from(last.entry.before);
    const afterLast = Array.from(last.entry.after);
    if (beforeLast[target.cell] !== UNK || afterLast[target.cell] !== SAFE)
      fail('末步没有把目标从未定推出为空');
    for (let cell = 0; cell < n; cell++)
      if (cell !== target.cell && beforeLast[cell] !== afterLast[cell])
        fail('末步改变了目标之外的盘面');
    if (last.step.op !== PartnerCoverView.OP || last.prop.theory !== 'bool' ||
        !plain(last.body) || last.body.cell !== target.cell || last.body.val !== SAFE)
      fail('末步不是搭档覆盖推出的目标为空');

    const allowed = new Set([
      ContactView.OP, COUNT_SOURCE, COUNT_COMPARE, DIFFERENCE_IMPLICATION,
      ExclusionView.OP, PartnerCoverView.OP,
    ]);
    const byOp = new Map();
    for (const record of records) {
      if (!allowed.has(record.step.op)) fail('计数整链含未支持算子：' + record.step.op);
      if (!byOp.has(record.step.op)) byOp.set(record.step.op, []);
      byOp.get(record.step.op).push(record);
    }
    const count = op => (byOp.get(op) || []).length;
    const only = op => {
      const list = byOp.get(op) || [];
      if (list.length !== 1) fail('计数整链中 ' + op + ' 数量不符');
      return list[0];
    };
    if (records.length !== 11 || count(ContactView.OP) !== 1 ||
        count(COUNT_SOURCE) !== 4 || count(COUNT_COMPARE) !== 3 ||
        count(DIFFERENCE_IMPLICATION) !== 1 || count(ExclusionView.OP) !== 1 ||
        count(PartnerCoverView.OP) !== 1)
      fail('计数整链没有恰好包含十一步目标依赖');

    const contact = only(ContactView.OP);
    if (!hasEmptyArgs(contact) || contact.premises.length)
      fail('已知雷接触步骤不能带前提或参数');
    const contactInfo = ContactView.inspect(proof, contact.entry);
    if (!contactInfo) fail('已知雷接触步骤未通过独立图卡检查');

    const implication = only(DIFFERENCE_IMPLICATION);
    if (!hasEmptyArgs(implication) || implication.premises.length !== 1 ||
        !implication.premises[0].record)
      fail('差分蕴含步骤必须消费一条零差结论');
    const zeroRecord = implication.premises[0].record;
    if (zeroRecord.step.op !== COUNT_COMPARE)
      fail('差分蕴含前提不是计数比较');
    const zero = inspectCountCompare(zeroRecord, 'zero-two', n);
    if (zero.relation.value !== 0 ||
        zero.relation.positive.length !== 1 ||
        zero.relation.negative.length !== 1)
      fail('零差步骤没有恰好比较两个单格');
    const plusIndex = zero.signs[0] === 1 ? 0 : 1;
    const minusIndex = 1 - plusIndex;
    const plus = inspectCombinedCount(proof, zero.premises[plusIndex], initial, n);
    const minus = inspectCombinedCount(proof, zero.premises[minusIndex], initial, n);
    plus.sources.sort((a, b) => a.record.index - b.record.index);
    minus.sources.sort((a, b) => a.record.index - b.record.index);

    const common = plus.cells.filter(cell => minus.cells.includes(cell));
    const onlyPlus = plus.cells.filter(cell => !minus.cells.includes(cell));
    const onlyMinus = minus.cells.filter(cell => !plus.cells.includes(cell));
    if (plus.value !== minus.value || common.length + onlyPlus.length !== plus.cells.length ||
        common.length + onlyMinus.length !== minus.cells.length ||
        onlyPlus.length !== 1 || onlyMinus.length !== 1 ||
        !sameCells([onlyPlus[0]], zero.relation.positive) ||
        !sameCells([onlyMinus[0]], zero.relation.negative))
      fail('两张合成计数没有共同部分加一个独有格的结构');

    if (!plain(implication.body) || !plain(implication.body.when) ||
        !plain(implication.body.then) ||
        implication.body.when.val !== MINE || implication.body.then.val !== MINE)
      fail('差分蕴含不是雷推出雷');
    const when = implication.body.when.cell, then = implication.body.then.cell;
    if (!(when === onlyPlus[0] && then === onlyMinus[0] ||
          when === onlyMinus[0] && then === onlyPlus[0]))
      fail('差分蕴含的两端不是两张合成计数的独有格');

    const exclusion = only(ExclusionView.OP);
    if (!hasEmptyArgs(exclusion) || exclusion.premises.length !== 1 ||
        exclusion.premises[0].record !== implication)
      fail('搭档排斥必须消费刚发表的差分蕴含');
    const exclusionInfo = ExclusionView.inspect(proof, exclusion.entry);
    if (!exclusionInfo) fail('搭档排斥步骤未通过独立图卡检查');
    if (exclusionInfo.x !== when || exclusionInfo.y !== then ||
        !same(exclusionInfo.premiseRef, implication.ref))
      fail('搭档排斥没有使用已发表蕴含的两端');

    const coverPremises = last.premises.map(item => item.record);
    if (coverPremises.some(record => !record) || coverPremises.length !== 2 ||
        !coverPremises.includes(contact) || !coverPremises.includes(exclusion))
      fail('搭档覆盖必须同时使用已知雷接触与搭档排斥');
    const coverInfo = PartnerCoverView.inspect(proof, last.entry);
    if (!coverInfo || coverInfo.target !== target.cell)
      fail('搭档覆盖步骤未通过独立图卡检查');
    const coveredRefs = new Set((coverInfo.sources || []).map(source => refKey(source.ref)));
    if (!coveredRefs.has(refKey(contact.ref)) || !coveredRefs.has(refKey(exclusion.ref)))
      fail('搭档覆盖没有消费两条至多一雷关系');

    const owned = [
      [1, [plus.sources[0].record, plus.sources[1].record, plus.record]],
      [2, [minus.sources[0].record, minus.sources[1].record, minus.record]],
      [3, [zero.record]],
      [4, [implication, exclusion]],
      [5, [contact, last]],
    ];
    const recordCard = new Map();
    for (const [cardNumber, list] of owned) for (const record of list) {
      if (recordCard.has(record.index)) fail('同一步被两张图卡重复使用');
      recordCard.set(record.index, cardNumber);
    }
    if (recordCard.size !== records.length ||
        records.some(record => !recordCard.has(record.index)))
      fail('严格整链没有恰好覆盖全部重放步骤');
    const consumed = new Set();
    for (const record of records)
      for (const premise of record.premises)
        if (premise.record) consumed.add(premise.record.key);
    for (const record of records)
      if (record !== last && !consumed.has(record.key))
        fail('存在没有后续使用的已发表结论：' + record.key);

    return {
      kind: 'count-derived', N: ctx.N, n, target, initial, finalAfter: afterLast,
      contact: { record: contact, info: contactInfo, cardNumber: 5, owned: [contact] },
      plus: { ...plus, cardNumber: 1 },
      minus: { ...minus, cardNumber: 2 },
      common, onlyPlus, onlyMinus,
      zero: { record: zero.record, relation: zero.relation, cardNumber: 3, owned: [zero.record] },
      implication: {
        record: implication, body: structuredClone(implication.body),
        when, then, cardNumber: 4, owned: [implication],
      },
      exclusion: {
        record: exclusion, info: exclusionInfo, cardNumber: 4, owned: [exclusion],
      },
      cover: { record: last, info: coverInfo, cardNumber: 5, owned: [last] },
      owned: owned.map(item => ({ cardNumber: item[0], records: item[1] })),
      recordCard, records, entries, ctx,
    };
  }

  function analyzeStrict(proof, suppliedTrace) {
    const checked = verifiedTrace(proof, suppliedTrace);
    const loaded = readRecords(proof, checked);
    const last = loaded.records[loaded.records.length - 1];
    if (last?.step?.op === 'bool.cover')
      return analyzeRemainderStrict(proof, suppliedTrace);
    if (last?.step?.op === PartnerCoverView.OP)
      return analyzeCountDerivedStrict(proof, suppliedTrace);
    fail('末步不是受支持的 [D] 搭档排斥整链结论');
  }

  function analyze(proof, trace) {
    try {
      return analyzeStrict(proof, trace);
    } catch (_) {
      return null;
    }
  }

  function inspect(proof, trace) {
    try {
      const info = analyzeStrict(proof, trace);
      return { ok: true, info };
    } catch (error) {
      return { ok: false, error: error?.message || String(error) };
    }
  }

  function dominoPartnerReason(api, info) {
    const X = api.letter(info.when.cell), Y = api.letter(info.then.cell);
    if (info.raw.length === 1) {
      return `在 [D] 多米诺规则下，${X}的正交邻格里只有${Y}还未定，其余都已知安全，` +
        `所以${X}若是雷，就只能与${Y}做雷搭档。`;
    }
    const raw = info.raw.map(cell => api.letter(cell));
    const groups = new Map();
    for (const item of info.blocked) {
      const key = sorted([...new Set(item.blockers)]).join(',');
      if (!groups.has(key)) groups.set(key, { blockers: item.blockers, cells: [] });
      groups.get(key).cells.push(item.cell);
    }
    const blocked = [...groups.values()].map(group => {
      const cells = group.cells.map(cell => api.letter(cell));
      const mines = [...new Set(group.blockers)].map(cell => api.letter(cell));
      return `${cells.join('、')}贴着已知雷${mines.join('、')}`;
    });
    return `在 [D] 多米诺规则下，${X}的正交未知邻格有${raw.join('、')}，` +
      `其中${blocked.join('；')}；若与${X}同时为雷就会有两个雷搭档，` +
      `只剩${Y}还能做${X}的搭档，所以${X}若是雷，只能与${Y}做雷搭档。`;
  }

  function makeRemainderCards(proof, info, writer, start) {
    const cards = [];
    const before = info.initial.slice();
    const N = proof.N;
    const targetCell = info.target.cell;

    // Card 1: clue source + contact cap + remainder floor.
    const floor = info.floor;
    const card1 = writer.card({
      number: start,
      before: before.slice(),
      conclusions: [],
      reserved: [
        { cells: floor.R, color: 'violet' },
        { cells: floor.C, color: 'orange' },
      ],
      css: 'punified-card pd-partner-exclusion-chain pd-chain-floor',
      describe(api) {
        const A = api.letter(floor.capInfo.endpoint);
        const B = api.letter(floor.capInfo.other);
        const M = api.letter(floor.capInfo.mine);
        const C = api.group(floor.C), R = api.group(floor.R);
        return {
          title: `${R}中至少有${cnNumber(floor.value)}颗雷`,
          text: [
            `${api.clue(info.clue.cell)}看到的未知格里共有 ${floor.wholeValue} 颗雷。`,
            `已知${M}是雷，而且${A}与${M}上下左右相邻，所以${A}若是雷，就只能与${M}做雷搭档。`,
            `${B}与${A}上下左右相邻；若${A}是雷，${B}便不能再同时成为雷。` +
              `所以${C}中至多有一颗雷。通用关系见` +
              `${api.wiki('domino-known-mine-contact', '贴着已知雷的两格不能同为雷')}。`,
            `这些雷不会全落在${C}里，` +
              `所以剩下的${R}中至少有${cnNumber(floor.value)}颗雷。`,
          ],
        };
      },
    });
    card1.before = before.slice();
    card1.scope = 'root';
    card1.role = 'derive';
    card1.recordIndices = floor.owned.map(record => record.index).sort((a, b) => a - b);
    cards.push(card1);

    // Route cards: partner exclusion, known-mine contact, transitive partner.
    for (const route of info.routes) {
      const number = start + route.cardNumber - 1;
      const cellName = route.cell;
      let reserved = [], describe;
      if (route.kind === 'exclusion') {
        const ex = route.exclusion;
        const pair = sorted(ex.cells);
        reserved = [{ cells: pair, color: 'blue' }];
        describe = api => {
          const X = api.letter(ex.x), Y = api.letter(ex.y), Z = api.letter(ex.z);
          const T = api.letter(targetCell), C = api.letter(cellName);
          const zNearX = isOrthogonal(N, ex.x, ex.z);
          const zNearY = isOrthogonal(N, ex.y, ex.z);
          let whyZ;
          if (zNearX && zNearY) {
            whyZ = `${Z}与${X}、${Y}都上下左右相邻；${X}若是雷时，${X}与${Y}互为唯一搭档，${Z}不能再同时是雷。`;
          } else if (zNearX) {
            whyZ = `${Z}与${X}上下左右相邻；${X}若是雷时，${X}的搭档已是${Y}，${Z}不能再同时是雷。`;
          } else if (zNearY) {
            whyZ = `${Z}与${Y}上下左右相邻；${X}若是雷时，${Y}的搭档已是${X}，${Z}不能再同时是雷。`;
          } else {
            fail('排斥旁格与两端都不相邻');
          }
          return {
            title: `${C}是雷时，${T}为空`,
            text: [
              dominoPartnerReason(api, route.partnerInfo),
              `于是${X}若是雷时，${X}与${Y}上下左右相邻且互为唯一搭档。${whyZ}` +
                `因此${X}与${Z}不能同时为雷，${api.group(pair)}中至多有一颗雷。通用关系见` +
                `${api.wiki('domino-partner-exclusion', 'A 的搭档只能是 B，旁格不能与 A 同为雷')}。`,
              `所以${C}若是雷，${T}一定为空。`,
            ],
          };
        };
      } else if (route.kind === 'contact') {
        const contact = route.contact;
        const pair = sorted(contact.cells);
        reserved = [{ cells: pair, color: 'blue' }];
        describe = api => {
          const A = api.letter(contact.endpoint);
          const B = api.letter(contact.other);
          const M = api.letter(contact.mine);
          const T = api.letter(targetCell), C = api.letter(cellName);
          return {
            title: `${C}是雷时，${T}为空`,
            text: [
              `已知${M}是雷，而且${A}与${M}上下左右相邻，所以${A}若是雷，就只能与${M}做雷搭档。`,
              `${B}与${A}上下左右相邻；若${A}是雷，${B}便不能再同时成为雷。` +
                `所以${api.group(pair)}中至多有一颗雷。通用关系见` +
                `${api.wiki('domino-known-mine-contact', '贴着已知雷的两格不能同为雷')}。`,
              `所以${C}若是雷，${T}一定为空。`,
            ],
          };
        };
      } else {
        const depNumber = info.routeCard.get(route.dependency);
        const depCard = start + depNumber - 1;
        describe = api => {
          const C = api.letter(cellName), U = api.letter(route.dependency);
          const T = api.letter(targetCell);
          return {
            title: `${C}是雷时，${T}为空`,
            text: [
              dominoPartnerReason(api, route.partnerInfo),
              `由第 ${depCard} 张图卡，${U}若是雷，${T}一定为空。`,
              `所以${C}若是雷，${T}一定为空。`,
            ],
          };
        };
      }
      const card = writer.card({
        number,
        before: before.slice(),
        conclusions: [],
        reserved,
        css: `punified-card pd-partner-exclusion-chain pd-chain-route pd-chain-${route.kind}`,
        describe,
      });
      card.before = before.slice();
      card.scope = 'root';
      card.role = 'derive';
      card.recordIndices = route.owned.map(record => record.index).sort((a, b) => a - b);
      cards.push(card);
    }

    // Final card: bool.cover publishes the target empty.
    const coverNumber = start + info.cover.cardNumber - 1;
    const floorNumber = start;
    const routeOrder = info.routes.slice().sort((a, b) =>
      info.routeCard.get(a.cell) - info.routeCard.get(b.cell));
    const card5 = writer.card({
      number: coverNumber,
      before: before.slice(),
      conclusions: [{ cell: targetCell, val: SAFE }],
      reserved: [{ cells: floor.R, color: 'violet' }],
      css: 'punified-card pd-partner-exclusion-chain pd-chain-cover',
      describe(api) {
        const T = api.letter(targetCell);
        const clauses = routeOrder.map(route => {
          const number = start + info.routeCard.get(route.cell) - 1;
          return `由第 ${number} 张图卡，${api.letter(route.cell)}若是雷，${T}为空`;
        });
        return {
          title: `${T}为空`,
          text: [
            `由第 ${floorNumber} 张图卡，${api.group(floor.R)}中至少有${cnNumber(floor.value)}颗雷。`,
            `${clauses.join('；')}。`,
            `${api.group(floor.R)}中每一格若是雷，都会推出${T}为空；` +
              `而这些格中至少有一颗雷，所以${T}一定为空。`,
          ],
        };
      },
    });
    card5.before = before.slice();
    card5.scope = 'root';
    card5.role = 'derive';
    card5.recordIndices = [info.cover.record.index];
    cards.push(card5);

    // Attach compact provenance metadata for audit and dispatch.
    cards.forEach((card, index) => {
      const owned = (index === 0 ? floor.owned :
        index === cards.length - 1 ? info.cover.owned :
          info.routes[index - 1].owned).slice().sort((a, b) => a.index - b.index);
      const premises = [];
      const seen = new Set();
      for (const record of owned)
        for (const premise of record.premises) {
          if (!premise.record) continue;
          if (seen.has(premise.record.key)) continue;
          seen.add(premise.record.key);
          premises.push(structuredClone(premise.record.ref));
        }
      const cardReferences = index === 0 ? [] :
        index === cards.length - 1 ? [floorNumber, ...routeOrder.map(route =>
          start + info.routeCard.get(route.cell) - 1)].sort((a, b) => a - b) :
          info.routes[index - 1].kind === 'transitive'
            ? [start + info.routeCard.get(info.routes[index - 1].dependency) - 1]
            : [];
      let conclusions;
      if (index === 0) conclusions = [structuredClone(floor.record.ref)];
      else if (index === cards.length - 1) conclusions = [structuredClone(info.cover.record.ref)];
      else conclusions = [structuredClone(info.routes[index - 1].safeImp.ref)];
      card.proof = {
        number: card.number,
        scope: 'root',
        role: 'derive',
        atoms: owned.map(record => record.op),
        conclusions,
        premises,
        cardReferences,
        recordIndices: card.recordIndices.slice(),
      };
    });
    return cards;
  }

  function addCountCardMetadata(cards, info, start) {
    cards.forEach((card, index) => {
      const owned = info.owned[index].records.slice().sort((a, b) => a.index - b.index);
      const premises = [], seen = new Set();
      for (const record of owned)
        for (const premise of record.premises) {
          if (!premise.record || seen.has(premise.record.key)) continue;
          seen.add(premise.record.key);
          premises.push(structuredClone(premise.record.ref));
        }
      const references = new Set();
      for (const record of owned)
        for (const premise of record.premises) {
          if (!premise.record) continue;
          const number = start + info.recordCard.get(premise.record.index) - 1;
          if (number !== card.number) references.add(number);
        }
      card.proof = {
        number: card.number,
        scope: 'root',
        role: 'derive',
        atoms: owned.map(record => record.op),
        conclusions: owned.map(record => structuredClone(record.ref)),
        premises,
        cardReferences: [...references].sort((a, b) => a - b),
        recordIndices: owned.map(record => record.index),
      };
    });
    return cards;
  }

  function makeCountDerivedCards(proof, info, writer, start) {
    const cards = [];
    const before = info.initial.slice();
    const targetCell = info.target.cell;
    const contact = info.contact.info;
    const plus = info.plus, minus = info.minus;
    const exclusion = info.exclusion.info;
    const cover = info.cover.info;

    const card = (offset, spec) => {
      const number = start + offset;
      const rendered = writer.card({ number, before: before.slice(), ...spec });
      rendered.before = before.slice();
      rendered.scope = 'root';
      rendered.role = 'derive';
      rendered.recordIndices = info.owned[offset].records
        .map(record => record.index).sort((a, b) => a - b);
      cards.push(rendered);
    };

    const combinedCard = (offset, block) => card(offset, {
      conclusions: [],
      css: 'punified-card pd-partner-exclusion-chain pd-chain-count-combine',
      describe(api) {
        const first = block.sources[0], second = block.sources[1];
        const firstGroup = api.group(first.cells);
        const secondGroup = api.group(second.cells);
        const combined = api.group(block.cells);
        return {
          title: `${combined}中恰有${cnNumber(block.value)}颗雷`,
          text: [
            `${api.clue(first.clue.cell)}看到${firstGroup}，其中有${cnNumber(first.value)}颗雷；` +
              `${api.clue(second.clue.cell)}看到${secondGroup}，其中有${cnNumber(second.value)}颗雷。`,
            `这两组没有重合；合在一起后，${combined}中恰有${cnNumber(block.value)}颗雷。`,
          ],
        };
      },
    });

    // Cards 1-2: each pairs two clue counts with their exact-sum comparison.
    combinedCard(0, plus);
    combinedCard(1, minus);

    // Card 3: compare the two four-mine groups through their common region.
    card(2, {
      conclusions: [],
      css: 'punified-card pd-partner-exclusion-chain pd-chain-count-difference',
      describe(api) {
        const P = api.letter(info.onlyPlus[0]), Q = api.letter(info.onlyMinus[0]);
        const left = api.group(plus.cells), right = api.group(minus.cells);
        const common = api.group(info.common);
        return {
          title: `${P}和${Q}同为雷或同为空`,
          text: [
            `由第 ${start} 张图卡，${left}中恰有${cnNumber(plus.value)}颗雷；` +
              `由第 ${start + 1} 张图卡，${right}中也恰有${cnNumber(minus.value)}颗雷。`,
            `两组都包含${common}；共同区以外，一组只多出${P}，另一组只多出${Q}。` +
              `两边总数相同，所以${P}和${Q}同为雷或同为空。`,
          ],
        };
      },
    });

    // Card 4: turn equal cells into a conditional partner and reject the side cell.
    card(3, {
      conclusions: [],
      reserved: [{ cells: exclusion.cells.slice(), color: 'blue' }],
      css: 'punified-card pd-partner-exclusion-chain pd-chain-count-conditional',
      describe(api) {
        const X = api.letter(exclusion.x), Y = api.letter(exclusion.y);
        const Z = api.letter(exclusion.z);
        const pair = exclusion.cells.map(cell => api.letter(cell)).join('、');
        const nearX = isOrthogonal(info.N, exclusion.x, exclusion.z);
        const nearY = isOrthogonal(info.N, exclusion.y, exclusion.z);
        let whyZ;
        if (nearX && nearY) {
          whyZ = `${Z}与${X}、${Y}都上下左右相邻；${X}若是雷时，${X}与${Y}互为搭档，${Z}不能再同时是雷。`;
        } else if (nearX) {
          whyZ = `${Z}与${X}上下左右相邻；${X}若是雷时，${X}的搭档已是${Y}，${Z}不能再同时是雷。`;
        } else if (nearY) {
          whyZ = `${Z}与${Y}上下左右相邻；${X}若是雷时，${Y}的搭档已是${X}，${Z}不能再同时是雷。`;
        } else {
          fail('排斥旁格与两端都不相邻');
        }
        return {
          title: `${pair}中至多一颗雷`,
          text: [
            `由第 ${start + 2} 张图卡，${X}和${Y}同为雷或同为空，` +
              `所以${X}若是雷，${Y}一定也是雷。`,
            `${X}和${Y}上下左右相邻，所以${X}若是雷时，它们互为雷搭档。${whyZ}` +
              `因此${X}与${Z}不能同时为雷，${api.group(exclusion.cells)}中至多有一颗雷。通用关系见` +
              `${api.wiki('domino-partner-exclusion', 'A 的搭档只能是 B，旁格不能与 A 同为雷')}。`,
          ],
        };
      },
    });

    // Card 5: explain the known-mine contact inline and close the cover.
    card(4, {
      conclusions: [{ cell: targetCell, val: SAFE }],
      css: 'punified-card pd-partner-exclusion-chain pd-chain-count-cover',
      describe(api) {
        const T = api.letter(targetCell);
        const A = api.letter(contact.endpoint), B = api.letter(contact.other);
        const M = api.letter(contact.mine);
        const pairPhrase = cells => {
          const ordered = cells.includes(targetCell)
            ? [targetCell, ...cells.filter(cell => cell !== targetCell)]
            : cells.slice();
          return ordered.map(cell => api.letter(cell)).join('与');
        };
        const contactPair = pairPhrase(contact.cells);
        const exclusionPair = pairPhrase(exclusion.cells);
        const partners = cover.partners.map(cell => api.letter(cell)).join('、');
        return {
          title: `${T}为空`,
          text: [
            `已知${M}是雷，而且${A}与${M}上下左右相邻，所以${A}若是雷，就只能与${M}做雷搭档。` +
              `${B}与${A}上下左右相邻；若${A}是雷，${B}便不能再同时成为雷。` +
              `所以${contactPair}中至多有一颗雷。通用关系见` +
              `${api.wiki('domino-known-mine-contact', '贴着已知雷的两格不能同为雷')}。`,
            `由第 ${start + 3} 张图卡，${exclusionPair}中至多有一颗雷。`,
            `${T}上下左右仍未定的邻格只有${partners}。每一格都与${T}同处一个至多一颗雷的组，` +
              `所以它们不能和${T}同时有雷。`,
            `[D]中每颗雷必须有一个上下左右相邻的雷搭档，这些格都不能与${T}配成雷搭档，` +
              `所以${T}为空。`,
          ],
        };
      },
    });

    return addCountCardMetadata(cards, info, start);
  }

  function assertRemainderRendered(proof, info, cards) {
    const n = proof.N * proof.N;
    const expectedCount = info.floor.R.length + 2;
    if (cards.length !== expectedCount) fail('图卡数量与整链结构不符');
    if (cards.length > 10) fail('严格整链图卡超过十张');
    const covered = cards.flatMap(card => card.recordIndices || []).sort((a, b) => a - b);
    const expected = info.records.map(record => record.index);
    if (!sameCells(covered, expected)) fail('图卡没有恰好覆盖全部重放步骤');
    for (let i = 0; i < cards.length; i++) {
      const card = cards[i];
      if (!validState(card.after, n)) fail('图卡后的盘面无效');
      if (i < cards.length - 1) {
        if (!same(card.before, info.initial) || !same(card.after, info.initial))
          fail('末卡之前不得改变盘面：第 ' + card.number + ' 张');
      } else if (!same(card.after, info.finalAfter)) {
        fail('最后一张图卡与重放终点不一致');
      }
      const text = plainText(card.title + ' ' + card.text);
      if (/[?？]\s*$/.test(plainText(card.title))) fail('标题必须直接写结论');
      if (BANNED.test(text)) fail('图卡含有妨碍直接看盘的词句：' + text);
      if (/undefined|NaN|\u0001|\u0002/.test(text)) fail('图卡留有未替换标记');
      if (card.proof.number !== card.number ||
          card.proof.recordIndices.join(',') !== card.recordIndices.join(','))
        fail('图卡出处元数据与重放步骤不符');
      for (const ref of card.proof.cardReferences)
        if (!Number.isInteger(ref) || ref < 1 || ref >= card.number)
          fail('图卡引用了尚未出现的结论');
    }
    if (cards.at(-1).after[proof.target.cell] !== SAFE)
      fail('最后一张图卡没有把目标格确定为空');
    for (let i = 1; i < cards.length; i++)
      if (cards[i].opts.letters.get(proof.target.cell) !== 'A')
        fail('目标格在提出目标关系的图卡中必须显示为 A');
    if (!cards[0].opts.clueBadges.has(info.clue.cell) ||
        !cards[0].references.clues.includes(info.clue.cell))
      fail('第一张图卡没有标出线索序号');
    const html = cards.map(card => card.text || '').join('\n');
    void html;
  }

  function assertCountDerivedRendered(proof, info, cards) {
    const n = proof.N * proof.N;
    if (cards.length !== 5) fail('计数推导整链必须恰为五张图卡');
    if (cards.length > 10) fail('严格整链图卡超过十张');
    const covered = cards.flatMap(card => card.recordIndices || []).sort((a, b) => a - b);
    const expected = info.records.map(record => record.index).sort((a, b) => a - b);
    if (!sameCells(covered, expected)) fail('计数整链图卡没有恰好覆盖全部重放步骤');
    for (let index = 0; index < cards.length; index++) {
      const card = cards[index];
      if (!validState(card.after, n)) fail('图卡后的盘面无效');
      if (index < cards.length - 1) {
        if (!same(card.before, info.initial) || !same(card.after, info.initial))
          fail('末卡之前不得改变盘面：第 ' + card.number + ' 张');
      } else if (!same(card.after, info.finalAfter)) {
        fail('最后一张图卡与重放终点不一致');
      }
      const text = plainText(card.title + ' ' + card.text);
      if (/[?？]\s*$/.test(plainText(card.title))) fail('标题必须直接写结论');
      if (BANNED.test(text)) fail('图卡含有妨碍直接看盘的词句：' + text);
      if (/undefined|NaN|\u0001|\u0002/.test(text)) fail('图卡留有未替换标记');
      if (card.proof.number !== card.number ||
          card.proof.recordIndices.join(',') !== card.recordIndices.join(','))
        fail('图卡出处元数据与重放步骤不符');
      for (const ref of card.proof.cardReferences)
        if (!Number.isInteger(ref) || ref < 1 || ref >= card.number)
          fail('图卡引用了尚未出现的结论');
    }
    if (cards.at(-1).after[proof.target.cell] !== SAFE)
      fail('最后一张图卡没有把目标格确定为空');
    if (cards[3].opts.letters.get(proof.target.cell) !== 'A' ||
        cards[4].opts.letters.get(proof.target.cell) !== 'A')
      fail('目标格在排斥关系和最终收束图中必须标为 A');

    const titles = cards.map(card => plainText(card.title));
    for (const index of [0, 1])
      if (!titles[index].includes('中恰有')) fail('合成计数卡标题应直接写恰有雷数');
    if (!titles[2].includes('同为雷或同为空'))
      fail('零差卡标题应直接写出两格同雷同空');
    if (!titles[3].endsWith('中至多一颗雷')) fail('条件卡标题应直接写至多一雷结论');
    if (!titles[4].endsWith('为空')) fail('末卡标题应直接写目标为空');

    const conditional = plainText(cards[3].text);
    if (!conditional.includes('同为雷或同为空') ||
        !conditional.includes('若是雷') || !conditional.includes('搭档') ||
        !conditional.includes('不能再同时是雷') ||
        !conditional.includes('至多有一颗雷'))
      fail('条件卡应完整解释雷数相同、搭档与旁格排斥');
    if (conditional.includes('已知搭档') || conditional.includes('是已知雷'))
      fail('条件卡不得把未知格写成已知雷');

    const sourceCards = [cards[0], cards[1]];
    const sourceBlocks = [info.plus, info.minus];
    const hasGroup = (card, cells) => {
      const wanted = cells.slice().sort((a, b) => a - b);
      return card.references.groups.some(group =>
        group.length === wanted.length && group.every((cell, index) => cell === wanted[index]));
    };
    for (let index = 0; index < sourceCards.length; index++) {
      for (const source of sourceBlocks[index].sources)
        if (!sourceCards[index].opts.clueBadges.has(source.clue.cell) ||
            !sourceCards[index].references.clues.includes(source.clue.cell))
          fail('两组来源与比较的同卡没有标出授权线索');
      for (const source of sourceBlocks[index].sources)
        if (!hasGroup(sourceCards[index], source.cells))
          fail('来源与比较卡没有在同一张图上呈现来源格组');
      if (!hasGroup(sourceCards[index], sourceBlocks[index].cells))
        fail('来源与比较卡没有呈现合并后的格组');
    }
    if (!hasGroup(cards[2], info.plus.cells) ||
        !hasGroup(cards[2], info.minus.cells) ||
        !hasGroup(cards[2], info.common))
      fail('零差卡没有同时呈现两组计数与共同格组');
    for (const card of cards.slice(2))
      if (card.references.clues.length || card.opts.clueBadges.size)
        fail('比较后的条件与收束卡不得重新引用数字线索');

    const cover = plainText(cards[4].text);
    if (!cover.includes('已知') || !cover.includes('雷搭档') ||
        !cover.includes('至多有一颗雷') || !cover.includes('搭档') ||
        !cover.includes('为空'))
      fail('末卡应把已知雷接触与搭档覆盖写完整');
    if (cards[4].references.groups.length || cover.includes('绿框'))
      fail('末卡的两格上界应写成两个单格字母，不得使用绿框区域称呼');

    const html = cards.map(card => card.text || '').join('\n');
    if (!html.includes('proof-wiki.html#domino-known-mine-contact') ||
        !html.includes('proof-wiki.html#domino-partner-exclusion'))
      fail('整链图卡缺少两张通用关系 Wiki 链接');
  }

  function assertRendered(proof, info, cards) {
    if (info.kind === 'count-derived') return assertCountDerivedRendered(proof, info, cards);
    return assertRemainderRendered(proof, info, cards);
  }

  function render(proof, trace, options = {}) {
    const info = analyze(proof, trace);
    if (!info) return null;
    const writer = options.writer || View.createProofWriter(proof);
    const start = Number.isInteger(options.number) ? options.number : 1;
    const cards = info.kind === 'count-derived'
      ? makeCountDerivedCards(proof, info, writer, start)
      : makeRemainderCards(proof, info, writer, start);
    assertRendered(proof, info, cards);
    return {
      analysis: info,
      info,
      writer,
      cards,
      html: writer.html(proof, cards, options.assumedCells || []),
      text: writer.text(cards),
    };
  }

  return Object.freeze({ analyze, inspect, render });
});
