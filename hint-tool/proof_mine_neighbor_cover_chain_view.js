/*
 * Strict complete-chain reader for simple count-source steps followed by
 * bool.domino-partner-cover-safe.
 *
 * Supported v2 direct shapes:
 *   source* / count.source* -> bool.domino-partner-cover-safe
 *
 * The view independently replays the whole proof, verifies the supplied trace,
 * recomputes every simple source bound from the board, checks every source is
 * used by the final cover, and renders all replay records as one readable card.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(
      require('./proof_core.js'),
      require('./proof_view.js'),
      require('./proof_certificate.js'),
      require('./proof_domino_partner_cover.js'),
      require('./proof_domino_partner_cover_view.js')
    );
  else
    root.HintProofMineNeighborCoverChainView = factory(
      root.HintProofCore,
      root.HintProofView,
      root.HintProofCertificate,
      root.HintProofDominoPartnerCover,
      root.HintProofDominoPartnerCoverView
    );
})(typeof self !== 'undefined' ? self : this,
function (Core, View, Certificate, PartnerCover, PartnerCoverView) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const OP = PartnerCover.OPERATOR;
  const READING_RULES = [
    'multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e',
  ];
  const BANNED = /假设|反设|反证|分类|枚举|矛盾|如果|若|名额|容量|份雷|计数扣减|联立|总雷|坐标|undefined|NaN|\u0001|\u0002|[=≤≥+−]/;
  const fail = message => {
    throw new Error('[S]/[D] 邻雷覆盖整链图卡：' + message);
  };

  const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const empty = value => Array.isArray(value) && value.length === 0;
  const exactKeys = (value, keys) => plain(value) &&
    Object.keys(value).length === keys.length &&
    keys.every(key => Object.hasOwn(value, key));
  const sorted = cells => cells.slice().sort((a, b) => a - b);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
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
  const same = (a, b) => stable(a) === stable(b);

  function valuesOf(value) {
    return Array.isArray(value) || ArrayBuffer.isView(value) ? Array.from(value) : null;
  }

  function validState(value, n) {
    return Array.isArray(value) && value.length === n &&
      value.every(cell => cell === UNK || cell === SAFE || cell === MINE);
  }

  function normalizeBound(value, n) {
    if (!exactKeys(value, ['cells', 'side', 'value']) ||
        !Array.isArray(value.cells) || !value.cells.length ||
        value.cells.some(cell => !Number.isInteger(cell) || cell < 0 || cell >= n) ||
        value.side !== 'exact' ||
        !Number.isInteger(value.value) || value.value < 0 || value.value > value.cells.length)
      return null;
    const cells = sorted(value.cells);
    if (new Set(cells).size !== cells.length) return null;
    return { cells, side: value.side, value: value.value };
  }

  function orthCell(N, cell, dr, dc) {
    const r = Math.floor(cell / N) + dr;
    const c = cell % N + dc;
    return r >= 0 && r < N && c >= 0 && c < N ? r * N + c : null;
  }

  function orthNeighbors(N, cell) {
    return [
      orthCell(N, cell, -1, 0), orthCell(N, cell, 1, 0),
      orthCell(N, cell, 0, -1), orthCell(N, cell, 0, 1),
    ].filter(value => value !== null).sort((a, b) => a - b);
  }

  function refKey(ref) {
    return stable({
      kind: ref.kind, scope: ref.scope, id: ref.id,
    });
  }

  function canonicalPublishedRef(ref) {
    if (!exactKeys(ref, ['kind', 'scope', 'id']) ||
        (ref.kind !== 'bound' && ref.kind !== 'prop') ||
        ref.scope !== 'root' || !Number.isSafeInteger(ref.id) || ref.id < 1)
      return null;
    return { kind: ref.kind, scope: 'root', id: ref.id };
  }

  function proofShape(proof) {
    if (!plain(proof) || proof.version !== 2)
      fail('只支持通过整链独立重放的 v2 直接证明');
    if (proof.mode !== 'direct') fail('只支持根直接证明');
    if (proof.total != null) fail('当前窄 View 不读取总雷数');
    const domino = proof.domino === true;
    const snake = proof.snake === true;
    if (!domino && !snake)
      fail('至少需要启用 [S] 或 [D]，雷才有正交雷邻要求');
    for (const key of READING_RULES)
      if (proof[key] === true)
        fail('不接受改变数字读法的规则：' + key);

    const N = proof.N, n = N * N;
    if (!Number.isInteger(N) || N < 1 || !Core.validRows(N, proof.rows))
      fail('盘面行无效');
    if (proof.rows.some(row => /[^.?F0-8]/.test(row)))
      fail('只支持单数字线索盘面');
    if (!Core.validTarget(proof.target, n) || proof.target.value !== SAFE)
      fail('目标格无效，或目标结论不是为空');

    const initial = Array.from(Core.parseRows(N, proof.rows));
    const facts = valuesOf(proof.facts);
    if (!validState(facts, n) || !same(facts, initial))
      fail('证明初始事实与盘面不符');
    if (initial[proof.target.cell] !== UNK)
      fail('目标格在盘面中不是未知格');

    if (!Array.isArray(proof.clues) || !proof.clues.length)
      fail('证明没有授权线索');
    const cluesByCell = new Map();
    for (const clue of proof.clues) {
      if (!exactKeys(clue, ['cell', 'value']) ||
          !Number.isInteger(clue.cell) || clue.cell < 0 || clue.cell >= n ||
          !Number.isInteger(clue.value) || clue.value < 0 || clue.value > 8)
        fail('授权线索格式无效');
      if (cluesByCell.has(clue.cell))
        fail('授权线索重复');
      const ch = proof.rows[Math.floor(clue.cell / N)][clue.cell % N];
      if (!/^[0-8]$/.test(ch) || Number(ch) !== clue.value || initial[clue.cell] !== SAFE)
        fail('授权线索与盘面数字不符');
      cluesByCell.set(clue.cell, { cell: clue.cell, value: clue.value });
    }

    const root = proof.root;
    if (!plain(root) || root.scope !== 'root' || root.direct !== true)
      fail('需要根作用域的直接证明');
    if (!empty(root.imports) || !empty(root.assumptions))
      fail('严格整链不接受导入或假设');
    if (root.children !== undefined && !empty(root.children))
      fail('严格整链不接受根节点分支');
    if (!exactKeys(root.finish, ['type']) || root.finish.type !== 'goal')
      fail('证明终点不是目标结论');
    if (!Array.isArray(root.steps) || root.steps.length < 2)
      fail('证明缺少简单来源步骤或末步覆盖');

    return {
      N, n, initial, cluesByCell, root,
      domino, snake,
      rule: domino && snake ? 'domino+snake' : domino ? 'domino' : 'snake',
      coverRule: domino ? 'domino' : 'snake',
    };
  }

  function verifyWholeTrace(proof, suppliedTrace, shape) {
    const checked = Certificate.verifyProof(structuredClone(proof));
    if (!checked.ok)
      fail('公共完整重放失败：' + (checked.errors || []).join('；'));
    const trace = checked.trace;
    if (!plain(trace) || trace.scope !== 'root' || trace.version !== 2 ||
        trace.status !== 'proved')
      fail('公共重放不是完成的 v2 根直接证明');
    if (!empty(trace.imports) || !empty(trace.assumptions) ||
        (trace.children !== undefined && !empty(trace.children)))
      fail('公共重放带有导入、假设或子分支');
    if (!exactKeys(trace.finish, ['type']) || trace.finish.type !== 'goal' ||
        !same(trace.target, proof.target))
      fail('公共重放终点或目标不符');
    if (!validState(trace.before, shape.n) ||
        !validState(trace.assumed, shape.n) ||
        !validState(trace.after, shape.n) ||
        !same(trace.before, shape.initial) ||
        !same(trace.assumed, shape.initial))
      fail('公共重放初始状态不符');
    if (!Array.isArray(trace.steps) ||
        trace.steps.length !== shape.root.steps.length)
      fail('公共重放步骤数与证明不符');
    if (!same(trace, suppliedTrace))
      fail('传入轨迹与公共完整重放不一致');
    return trace;
  }

  function expectedSourceReads(bound, all, initial) {
    const reads = [], seen = new Set();
    for (const cell of bound.cells) {
      reads.push({ cell, val: initial[cell] });
      seen.add(cell);
    }
    for (const cell of all) {
      if (seen.has(cell)) continue;
      reads.push({ cell, val: initial[cell] });
      seen.add(cell);
    }
    return reads;
  }

  function inspectSource(proofShapeInfo, step, entry, index, counters, adj) {
    const { N, n, initial, cluesByCell } = proofShapeInfo;
    if (!plain(entry) || entry.index !== index || entry.scope !== 'root' ||
        entry.version !== 2 || !empty(entry.children) ||
        !same(entry.step, step))
      fail('来源重放记录的作用域、序号、步骤或分支不一致');
    if (!validState(entry.before, n) || !validState(entry.after, n) ||
        !same(entry.before, initial) || !same(entry.after, initial))
      fail('简单来源步骤不应改变盘面格值');

    let style, id, ref, bound, clue;
    if (plain(step) && step.kind === 'bound') {
      style = 'bound';
      if (!exactKeys(step, ['kind', 'id', 'bound', 'rule']) ||
          !Number.isSafeInteger(step.id) || step.id !== counters.bound + 1 ||
          !plain(step.rule) || !exactKeys(step.rule, ['type', 'from']) ||
          step.rule.type !== 'source' ||
          !Array.isArray(step.rule.from) || step.rule.from.length !== 1)
        fail('来源步骤不是标准的 v2 source bound');
      const raw = step.rule.from[0];
      if (!exactKeys(raw, ['kind', 'cell', 'value']) ||
          raw.kind !== 'clue' || !Number.isInteger(raw.cell) || !Number.isInteger(raw.value))
        fail('source bound 的来源引用无效');
      clue = cluesByCell.get(raw.cell);
      if (!clue || clue.value !== raw.value)
        fail('source bound 引用了证据之外的线索');
      id = step.id;
      ref = { kind: 'bound', scope: 'root', id };
      bound = normalizeBound(step.bound, n);
      if (!bound) fail('source bound 的计数内容无效');
      counters.bound++;
    } else if (plain(step) && step.kind === 'operator' && step.op === 'count.source') {
      style = 'prop';
      if (!exactKeys(step, ['op', 'premises', 'args', 'kind', 'children', 'claims']) ||
          !exactKeys(step.args, []) || !empty(step.children) ||
          !Array.isArray(step.premises) || step.premises.length !== 1 ||
          !Array.isArray(step.claims) || step.claims.length !== 1)
        fail('count.source 步骤格式无效');
      const raw = step.premises[0];
      if (!exactKeys(raw, ['kind', 'cell']) ||
          raw.kind !== 'clue' || !Number.isInteger(raw.cell))
        fail('count.source 的来源引用无效');
      clue = cluesByCell.get(raw.cell);
      if (!clue) fail('count.source 引用了证据之外的线索');
      const claim = step.claims[0];
      if (!exactKeys(claim, ['id', 'prop']) ||
          !Number.isSafeInteger(claim.id) || claim.id !== counters.prop + 1 ||
          !exactKeys(claim.prop, ['theory', 'body']) ||
          claim.prop.theory !== 'count')
        fail('count.source 的结论格式无效');
      id = claim.id;
      ref = { kind: 'prop', scope: 'root', id };
      bound = normalizeBound(claim.prop.body, n);
      if (!bound) fail('count.source 的计数结论无效');
      counters.prop++;
    } else {
      fail('简单来源前链只接受 source bound 或 count.source');
    }

    const all = adj[clue.cell].slice().sort((a, b) => a - b);
    const unknown = all.filter(cell => initial[cell] === UNK);
    const known = all.filter(cell => initial[cell] === MINE).length;
    const remaining = clue.value - known;
    const expected = { cells: sorted(unknown), side: 'exact', value: remaining };
    if (remaining < 0 || remaining > 1 || !expected.cells.length ||
        !same(bound, expected))
      fail('来源计数与线索邻格或盘面旗数不一致，或剩余雷数超过一颗');

    const clueRef = style === 'bound'
      ? { kind: 'clue', cell: clue.cell, value: clue.value }
      : { kind: 'clue', cell: clue.cell };
    const expectedRefs = [clueRef];
    const expectedFacts = style === 'bound'
      ? [{ kind: 'bound', id, scope: 'root', content: structuredClone(bound) }]
      : [{ kind: 'prop', id, scope: 'root',
          content: { theory: 'count', body: structuredClone(bound) } }];
    const expectedPremises = style === 'bound'
      ? [{
          ref: clueRef,
          fact: structuredClone(bound),
          source: {
            cells: bound.cells.slice(), side: 'exact', value: bound.value,
            known, clue: { cell: clue.cell, value: clue.value },
            all: all.slice(),
          },
        }]
      : [{
          ref: clueRef, prop: null, fact: structuredClone(bound),
        }];
    const expectedReads = expectedSourceReads(bound, all, initial);

    if (!same(entry.refs, expectedRefs) ||
        !same(entry.facts, expectedFacts) ||
        !same(entry.premises, expectedPremises) ||
        !same(entry.reads, expectedReads))
      fail('来源的 refs、facts、premises 或 reads 与独立重算不一致');

    return {
      style, id, ref, clue: { cell: clue.cell, value: clue.value },
      bound, cells: bound.cells.slice(), known, all: all.slice(),
      covers: [], stepIndex: index, recordIndex: index,
    };
  }

  function analyzeStrict(proof, suppliedTrace) {
    const shape = proofShape(proof);
    const { N, n, initial, root, rule, coverRule, domino, snake } = shape;
    const trace = verifyWholeTrace(proof, suppliedTrace, shape);
    const adj = Core.buildAdj(N);
    const finalIndex = root.steps.length - 1;
    const counters = { bound: 0, prop: 0 };
    const sources = [];

    let previousAfter = initial.slice();
    for (let index = 0; index < finalIndex; index++) {
      const step = root.steps[index], entry = trace.steps[index];
      if (!plain(entry) || entry.index !== index || entry.scope !== 'root' ||
          entry.version !== 2 || !empty(entry.children))
        fail('来源重放记录不在根作用域，或带有子分支');
      if (!validState(entry.before, n) || !same(entry.before, previousAfter))
        fail('来源步骤前后的盘面状态不连续');
      const source = inspectSource(shape, step, entry, index, counters, adj);
      previousAfter = entry.after.slice();
      sources.push(source);
    }

    const lastStep = root.steps[finalIndex];
    const lastEntry = trace.steps[finalIndex];
    if (!plain(lastStep) || lastStep.kind !== 'operator' || lastStep.op !== OP ||
        !exactKeys(lastStep, ['op', 'premises', 'args', 'kind', 'children', 'claims']))
      fail('末步不是唯一的标准搭档覆盖算子');
    if (!plain(lastEntry) || lastEntry.index !== finalIndex ||
        lastEntry.scope !== 'root' || lastEntry.version !== 2 ||
        !empty(lastEntry.children) || !same(lastEntry.step, lastStep))
      fail('末步重放记录的作用域、序号、步骤或分支不一致');
    if (!validState(lastEntry.before, n) || !validState(lastEntry.after, n) ||
        !same(lastEntry.before, initial))
      fail('末步重放前状态与盘面不符');

    const expectedAfter = initial.slice();
    expectedAfter[proof.target.cell] = SAFE;
    if (!same(lastEntry.after, expectedAfter) ||
        !same(trace.after, expectedAfter) ||
        !same(previousAfter, initial))
      fail('整链末状态必须只把目标格推出为空');

    if (!Array.isArray(lastStep.premises) ||
        lastStep.premises.length !== sources.length)
      fail('末步必须逐条使用全部来源，不能遗漏或重复引用');
    const byRef = new Map(sources.map(source => [refKey(source.ref), source]));
    const seenPremises = new Set();
    for (const raw of lastStep.premises) {
      const ref = canonicalPublishedRef(raw);
      if (!ref) fail('末步前提引用无效');
      const key = refKey(ref), source = byRef.get(key);
      if (!source || seenPremises.has(key))
        fail('末步前提遗漏、重复或引用了非前链来源');
      seenPremises.add(key);
    }
    if (seenPremises.size !== sources.length)
      fail('末步没有逐条使用全部来源');

    const cover = PartnerCoverView.inspect(proof, lastEntry);
    if (!cover || cover.op !== OP || cover.scope !== 'root' ||
        cover.target !== proof.target.cell || cover.rule !== coverRule)
      fail('末步未通过搭档覆盖算子的独立检查');
    if (cover.sources.length !== sources.length ||
        cover.allSources.length !== sources.length)
      fail('覆盖算子没有实际使用每一条来源');

    const orth = orthNeighbors(N, proof.target.cell);
    if (!same(sorted(cover.orth), orth) ||
        orth.some(cell => initial[cell] === MINE))
      fail('目标正交邻格或已知雷检查与独立重算不符');
    const partners = orth.filter(cell => initial[cell] === UNK);
    if (!partners.length || !same(sorted(cover.partners), partners))
      fail('目标的正交未知候选与独立重算不符');

    const coveredPartners = new Set();
    for (const source of sources) {
      if (!source.cells.includes(proof.target.cell))
        fail('已用来源没有包含目标格');
      const resolved = cover.sources.find(item => same(item.ref, source.ref));
      if (!resolved || !resolved.covers.length)
        fail('已用来源没有覆盖任何正交候选');
      const covers = resolved.covers.slice().sort((a, b) => a - b);
      if (covers.some(cell => !partners.includes(cell)))
        fail('来源覆盖了目标正交邻格之外的格');
      source.covers = covers;
      for (const cell of covers) coveredPartners.add(cell);
    }
    if (!same(sorted([...coveredPartners]), partners))
      fail('全部正交候选没有被来源完整覆盖');

    const recordIndices = trace.steps.map(entry => entry.index);
    if (!same(recordIndices, [...Array(trace.steps.length).keys()]))
      fail('轨迹记录没有完整覆盖整条证明');

    return {
      rule, domino, snake, N, n, target: proof.target.cell, targetValue: SAFE,
      initial: initial.slice(), after: expectedAfter,
      orth, partners, sources,
      conclusions: [{ cell: proof.target.cell, val: SAFE }],
      recordIndices, finalStepIndex: finalIndex, sourceCount: sources.length,
      trace, cover,
    };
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
      return { ok: true, info: analyzeStrict(proof, trace) };
    } catch (error) {
      return { ok: false, error: error?.message || String(error) };
    }
  }

  function cardContent(api, info) {
    const A = api.letter(info.target);
    const candidates = info.partners.map(cell => api.letter(cell));
    const candidateList = candidates.join('、');
    const lines = info.sources.map(source => {
      const groupCells = source.cells.filter(cell => cell !== info.target);
      const group = api.group(groupCells);
      return `由${api.clue(source.clue.cell)}，` +
        `${source.known ? '扣除盘面已知雷后，' : ''}` +
        `${A}与${group}合起来至多有一颗雷。`;
    });
    const knownOther = info.orth.some(cell => info.initial[cell] !== UNK);
    lines.push(
      `${A}上下左右仍未定的邻格只有${candidateList}` +
        `${knownOther ? '，其余相邻格已知不是雷。' : '。'}`
    );
    lines.push(candidates.length === 1
      ? `${candidateList}与${A}同处至少一个至多有一颗雷的组，` +
        `所以${candidateList}不能与${A}同时是雷。`
      : `${candidateList}都与${A}同处至少一个至多有一颗雷的组，` +
        `所以其中任何一格都不能与${A}同时是雷。`);
    if (info.rule === 'snake') {
      lines.push(
        '按 [S]，每颗雷的上下左右至少有一格也是雷。',
        `${A}的相邻候选都不能与${A}同时是雷，` +
          `因此${A}无法满足每颗雷至少有一个相邻雷邻的要求，所以${A}不可能是雷，${A}为空。` +
          `通用关系见${api.wiki('mine-neighbor-cover', '相邻雷覆盖')}。`
      );
    } else if (info.rule === 'domino') {
      lines.push(
        '按 [D]，每颗雷恰好有一个上下左右相邻的雷搭档。',
        `${A}的相邻候选都不能与${A}同时是雷，` +
          `因此${A}无法满足每颗雷恰好有一个雷搭档的要求，所以${A}不可能是雷，${A}为空。` +
          `通用关系见${api.wiki('mine-neighbor-cover', '相邻雷覆盖')}。`
      );
    } else {
      lines.push(
        '按 [D] 与 [S] 的共同要求，每颗雷的上下左右至少有一格也是雷；' +
          '[D] 另外要求每颗雷恰好只有一个雷搭档。',
        `${A}的相邻候选都不能与${A}同时是雷，` +
          `因此${A}无法满足每颗雷至少有一个相邻雷邻的要求，所以${A}不可能是雷，${A}为空。` +
          `通用关系见${api.wiki('mine-neighbor-cover', '相邻雷覆盖')}。`
      );
    }
    return { title: `${A}为空`, text: lines };
  }

  function hasGroup(card, wanted) {
    const cells = sorted(wanted);
    return card.references.groups.some(group =>
      group.length === cells.length && group.every((cell, index) => cell === cells[index]));
  }

  function assertCard(card, info) {
    const shown = plainText(card.title + '\n' + card.text);
    const A = card.opts.letters.get(info.target);
    if (plainText(card.title) !== 'A为空' || A !== 'A')
      fail('图卡标题或目标字母不是 A 为空');
    if (!same(Array.from(card.after), info.after))
      fail('图卡后的状态与整链重放末状态不符');
    if (card.opts.regionColors.has(info.target))
      fail('目标 A 不能与相邻候选染成同一组颜色');
    if (!same(sorted([...card.opts.newCells]), [info.target]))
      fail('合并图卡只能推出目标格为空');

    const labels = new Set([A]);
    for (const cell of info.partners) {
      const label = card.opts.letters.get(cell);
      if (!label || labels.has(label))
        fail('正交候选缺少彼此不同的单格字母，或与 A 重名');
      labels.add(label);
    }

    const clues = sorted([...new Set(info.sources.map(source => source.clue.cell))]);
    if (!same(sorted(card.references.clues), clues) ||
        clues.some(cell => !card.opts.clueBadges.has(cell)))
      fail('图卡没有准确标出全部来源线索序号');

    for (const source of info.sources) {
      const groupCells = source.cells.filter(cell => cell !== info.target);
      if (!hasGroup(card, groupCells))
        fail('图卡缺少来源中除目标外的染色格组');
      if (groupCells.length > 1 &&
          !groupCells.some(cell => card.opts.regionColors.has(cell)))
        fail('多格来源组没有染色');
      if (groupCells.some(cell => cell === info.target))
        fail('目标错误地进入了来源染色组');
    }

    if (BANNED.test(shown) || /[0-9]/.test(shown))
      fail('图卡出现禁用推理词、公式或线索序号之外的阿拉伯数字');
    if (!shown.includes('至多有一颗雷') || !shown.includes('A为空'))
      fail('图卡正文没有直接写出至多一雷与目标为空');
    if (info.rule === 'snake') {
      if (!shown.includes('按 [S]，每颗雷的上下左右至少有一格也是雷'))
        fail('S 图卡必须写明“至少”一个正交雷邻');
      if (/恰有|恰好有一个|唯一搭档/.test(shown))
        fail('S 图卡不能误写成恰好一个正交雷邻');
    } else if (info.rule === 'domino') {
      if (!shown.includes('按 [D]，每颗雷恰好有一个上下左右相邻的雷搭档'))
        fail('D 图卡必须写明恰好一个雷搭档');
      if (shown.includes('[S]')) fail('纯 D 图卡不应声称启用了 S');
    } else {
      if (!shown.includes(
        '按 [D] 与 [S] 的共同要求，每颗雷的上下左右至少有一格也是雷；' +
        '[D] 另外要求每颗雷恰好只有一个雷搭档。'
      ))
        fail('D+S 图卡必须把 D 的恰好一个搭档与 S 的至少一个雷邻分开说明');
      if (/\[S\][^。；]*恰好/.test(shown))
        fail('D+S 图卡不能把 S 误写成恰好一个');
    }
  }

  function render(proof, trace) {
    const info = analyze(proof, trace);
    if (!info) return null;
    const writer = View.createProofWriter(proof);
    const card = writer.card({
      number: 1,
      before: info.initial.slice(),
      conclusions: info.conclusions,
      css: 'punified-card pd-mine-neighbor-cover-chain',
      describe: api => cardContent(api, info),
    });
    card.scope = 'root';
    card.role = 'derive';
    assertCard(card, info);
    const html = writer.html(proof, [card], []);
    const text = writer.text([card]);
    if (/undefined|NaN|\u0001|\u0002/.test(html + text))
      fail('HTML 或文本残留占位符');
    if (!html.includes('proof-wiki.html#mine-neighbor-cover'))
      fail('图卡缺少相邻雷覆盖 Wiki 链接');
    return {
      writer,
      cards: [card],
      html,
      text,
    };
  }

  return Object.freeze({
    OP, analyze, inspect, render,
  });
});
