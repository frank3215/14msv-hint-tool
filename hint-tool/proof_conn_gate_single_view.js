/*
 * Reader-facing cards for one single-clue [C] conn-gate-quota step.
 *
 * The accepted shape is intentionally narrow:
 *   - one authorized quota clue and one single-cell common core;
 *   - at least two gates whose residuals are disjoint subsets of that clue's
 *     unknown neighbours;
 *   - the number of gates exceeds the clue's remaining mines;
 *   - every gate has an independently checked known/clue/clue-clue witness.
 *
 * The view reads only the checked replay entry and renders through the common
 * proof writer.  It never accepts the multi-quota / jointQuotaCapacity form.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./proof_core.js'), require('./proof_view.js'));
  } else {
    root.HintConnGateSingleView = factory(root.HintProofCore, root.HintProofView);
  }
})(typeof self !== 'undefined' ? self : this, function (Core, View) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const OP = 'conn-gate-quota';
  const UNSUPPORTED_RULES = [
    'multi', 'liar', 'wall', 'cancellation', 'cross', 'domino',
    'outside', 'quad', 'triple', 'p', 'e', 'snake', 'balance',
  ];
  const BANNED = /假设|反证|分类|矛盾|名额|容量|份雷|计数扣减|联立|枚举|坐标|切口|若|undefined|NaN|\u0001|\u0002/;
  const fail = message => { throw new Error('单线索窄口图卡：' + message); };

  const sorted = cells => Array.from(cells).sort((a, b) => a - b);
  const unique = cells => [...new Set(cells)];
  const stable = value => {
    if (value === null || typeof value !== 'object')
      return JSON.stringify(value) ?? String(value);
    if (ArrayBuffer.isView(value)) return stable(Array.from(value));
    if (Array.isArray(value)) return '[' + value.map(stable).join(',') + ']';
    return '{' + Object.keys(value).sort().map(key =>
      JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  };
  const same = (a, b) => stable(a) === stable(b);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, i) => cell === b[i]);
  const own = (value, key) => Object.prototype.hasOwnProperty.call(value, key);
  const exactKeys = (value, keys, label) => {
    if (!value || typeof value !== 'object' || Array.isArray(value) ||
        !same(Object.keys(value).sort(), keys.slice().sort()))
      fail(label + '含缺失或未解释字段');
  };
  const stripHtml = value => String(value).replace(/<[^>]*>/g, '');
  const validCell = (cell, n) => Number.isInteger(cell) && cell >= 0 && cell < n;

  function stateOf(value, n, label) {
    if (!Array.isArray(value) && !ArrayBuffer.isView(value)) fail(label + '缺失');
    const state = Array.from(value);
    if (state.length !== n || state.some(x => x !== UNK && x !== SAFE && x !== MINE))
      fail(label + '含非法格值');
    return state;
  }

  function clueAt(clues, ref, label) {
    exactKeys(ref, ['cell', 'value'], label + '引用');
    if (!Number.isInteger(ref.cell) || !Number.isInteger(ref.value))
      fail(label + '线索引用无效');
    const hits = clues.filter(clue => clue.cell === ref.cell && clue.value === ref.value);
    if (hits.length !== 1) fail(label + '线索不在授权证据中');
    return hits[0];
  }

  function verifyWitness(proof, before, adj, gap, gate, witness) {
    const N = proof.N, n = proof.N * proof.N;
    if (!witness || typeof witness !== 'object') fail('窄口缺少必有雷见证');
    const gateSet = new Set(gate.cells);
    const gateComps = Core.connComps(before, gateSet, adj, n);
    const fullComps = Core.connComps(before, -1, adj, n);
    const gateText = gate.cells.join(',');

    if (witness.kind === 'known') {
      exactKeys(witness, ['kind', 'a', 'b'], '已知雷见证');
      const a = witness.a, b = witness.b;
      if (!validCell(a, n) || !validCell(b, n) || a === b ||
          before[a] !== MINE || before[b] !== MINE ||
          gateSet.has(a) || gateSet.has(b))
        fail('已知雷两侧见证无效：' + gateText);
      if (fullComps[a] < 0 || fullComps[a] !== fullComps[b])
        fail('两颗已知雷在完整雷路图中不相通：' + gateText);
      if (gateComps[a] < 0 || gateComps[b] < 0 || gateComps[a] === gateComps[b])
        fail('已知雷两侧没有被该窄口分开：' + gateText);
      return { kind: 'known', a, b };
    }

    if (witness.kind === 'clue') {
      exactKeys(witness, ['kind', 'clue', 'cells', 'b', 'need', 'outside'], '线索见证');
      const clue = clueAt(proof.clues, witness.clue, '窄口');
      const anchor = witness.b;
      if (!validCell(anchor, n) || before[anchor] !== MINE || gateSet.has(anchor))
        fail('线索见证缺少窄口外的已知雷：' + gateText);
      const info = Core.clueInfo(before, clue, adj);
      const S = Array.isArray(witness.cells) ? witness.cells.slice() : [];
      if (!S.length || new Set(S).size !== S.length ||
          S.some(cell => !validCell(cell, n) || before[cell] !== UNK || !info.U.includes(cell)))
        fail('线索见证的候选格组无效：' + gateText);
      const inS = S.filter(cell => !gateSet.has(cell));
      if (!inS.length) fail('线索见证在窄口外没有候选格：' + gateText);
      const need = clue.value - info.m;
      const Sset = new Set(S);
      const outside = info.U.filter(cell => !Sset.has(cell) && !gateSet.has(cell)).length;
      if (!Number.isInteger(need) || need < 1 || need <= outside)
        fail('线索计数不能迫使候选格组出现雷：' + gateText);
      if (witness.need !== need)
        fail('线索见证自报雷数与盘面不符：' + gateText);
      if (witness.outside !== outside)
        fail('线索见证自报格外格数与盘面不符：' + gateText);
      const ids = new Set(inS.map(cell => gateComps[cell]));
      if (ids.size !== 1 || ids.has(-1) ||
          gateComps[anchor] < 0 || ids.has(gateComps[anchor]))
        fail('线索候选格组在窄口两侧未分开：' + gateText);
      if (fullComps[anchor] < 0 || fullComps[anchor] !== fullComps[inS[0]])
        fail('线索候选格与已知雷在完整雷路图中不相通：' + gateText);
      return {
        kind: 'clue', clue, cells: sorted(S), inS: sorted(inS),
        anchor, need, outside, knownFlags: info.m,
      };
    }

    if (witness.kind === 'clue-clue') {
      exactKeys(witness, [
        'kind', 'clue1', 'cells1', 'need1', 'outside1',
        'clue2', 'cells2', 'need2', 'outside2',
      ], '双线索见证');
      const sideFields = [
        { ref: witness.clue1, cells: witness.cells1, need: witness.need1, outside: witness.outside1 },
        { ref: witness.clue2, cells: witness.cells2, need: witness.need2, outside: witness.outside2 },
      ];
      const sides = [];
      for (const side of sideFields) {
        const clue = clueAt(proof.clues, side.ref, '窄口双侧');
        const info = Core.clueInfo(before, clue, adj);
        const S = Array.isArray(side.cells) ? side.cells.slice() : [];
        if (!S.length || new Set(S).size !== S.length ||
            S.some(cell => !validCell(cell, n) || before[cell] !== UNK || !info.U.includes(cell)))
          fail('双线索见证的候选格组无效：' + gateText);
        const inS = S.filter(cell => !gateSet.has(cell));
        if (!inS.length) fail('双线索见证有一侧落在窄口内：' + gateText);
        const need = clue.value - info.m;
        const Sset = new Set(S);
        const outside = info.U.filter(cell => !Sset.has(cell) && !gateSet.has(cell)).length;
        if (!Number.isInteger(need) || need < 1 || need <= outside)
          fail('双线索计数不能迫使该侧出现雷：' + gateText);
        if (side.need !== need)
          fail('双线索自报雷数与盘面不符：' + gateText);
        if (side.outside !== outside)
          fail('双线索自报格外格数与盘面不符：' + gateText);
        const ids = new Set(inS.map(cell => gateComps[cell]));
        if (ids.size !== 1 || ids.has(-1))
          fail('双线索见证的候选格不在同一侧：' + gateText);
        sides.push({
          clue, cells: sorted(S), inS: sorted(inS), need, outside,
          knownFlags: info.m, component: gateComps[inS[0]],
        });
      }
      if (sides[0].clue.cell === sides[1].clue.cell)
        fail('双线索见证的两侧引用了同一条线索：' + gateText);
      if (sides[0].component === sides[1].component)
        fail('双线索见证的两侧在窄口外仍相通：' + gateText);
      if (fullComps[sides[0].inS[0]] < 0 ||
          fullComps[sides[0].inS[0]] !== fullComps[sides[1].inS[0]])
        fail('双线索两侧在完整雷路图中不相通：' + gateText);
      return { kind: 'clue-clue', sides };
    }

    fail('不支持的窄口见证类型：' + String(witness.kind));
  }

  function paginateGates(gates) {
    const pages = [], known = [];
    for (let index = 0; index < gates.length; index++) {
      const gate = gates[index];
      if (gate.witness.kind === 'known') {
        known.push({ gate, index });
      } else {
        pages.push({ order: index, gates: [gate] });
      }
    }
    for (let index = 0; index < known.length; index += 3)
      pages.push({
        order: known[index].index,
        gates: known.slice(index, index + 3).map(item => item.gate),
      });
    pages.sort((a, b) => a.order - b.order);
    return pages.map(page => page.gates);
  }

  function analyze(proof, traceOrEntries) {
    try {
      if (!proof || proof.version !== 1 || proof.mode !== 'direct' ||
          proof.root?.direct !== true || proof.conn !== true)
        fail('只接受启用 [C] 的 v1 直接证明');
      if (UNSUPPORTED_RULES.some(rule => proof[rule] === true))
        fail('证明带有本视图不解释的其他规则');
      if (proof.total != null) fail('本视图不读取总雷数');
      if (own(proof.root || {}, 'assumptions') || own(proof.root || {}, 'imports'))
        fail('根节点不能携带 assumptions 或 imports');
      exactKeys(proof.root, ['assume', 'direct', 'steps'], '证明根');
      if (proof.root.assume !== null) fail('根节点不能携带反设');
      const N = proof.N, n = N * N;
      if (!Number.isInteger(N) || N < 1 || !Core.validRows(N, proof.rows, false) ||
          !Core.validTarget(proof.target, n) || proof.target.value !== MINE)
        fail('盘面或目标无效');
      exactKeys(proof.target, ['cell', 'value'], '证明目标');
      if (!Array.isArray(proof.clues) || !proof.clues.length)
        fail('缺少授权线索');
      const clueKeys = new Set();
      for (const clue of proof.clues) {
        exactKeys(clue, ['cell', 'value'], '授权线索');
        if (!clue || !validCell(clue.cell, n) || !Number.isInteger(clue.value) ||
            clueKeys.has(clue.cell))
          fail('授权线索无效');
        clueKeys.add(clue.cell);
      }
      const initial = Array.from(Core.parseRows(N, proof.rows, false));
      if (Core.clueEvidenceError(N, proof.rows, initial, proof.clues,
        false, false, false, false, false))
        fail('授权线索与盘面不符');
      if (!Array.isArray(proof.facts) || !same(Array.from(proof.facts), initial))
        fail('证明盘面事实与原盘不一致');
      if (!Array.isArray(proof.root?.steps) || proof.root.steps.length !== 1)
        fail('证明必须恰含一步直接规则');

      const trace = traceOrEntries;
      if (!trace || Array.isArray(trace) || !Array.isArray(trace.steps))
        fail('必须提供完整真实重放 trace');
      exactKeys(trace, [
        'scope', 'version', 'before', 'imports', 'assumptions', 'assumed',
        'steps', 'finish', 'status', 'target', 'after',
      ], '完整重放 trace');
      if (trace.scope !== 'root' || trace.version !== 1 ||
          trace.status !== 'proved' || !same(trace.finish, { type: 'goal' }))
        fail('重放 trace 必须是已完成的根级直接证明');
      if (!Array.isArray(trace.imports) || trace.imports.length ||
          !Array.isArray(trace.assumptions) || trace.assumptions.length)
        fail('重放 trace 不能带假设或外部步骤');
      if (!same(trace.target, proof.target))
        fail('重放 trace 的目标与证明不一致');
      const traceBefore = stateOf(trace.before, n, 'trace 重放前状态');
      const traceAssumed = stateOf(trace.assumed, n, 'trace 假设后状态');
      const traceAfter = stateOf(trace.after, n, 'trace 重放后状态');
      if (!same(traceBefore, initial) || !same(traceAssumed, initial))
        fail('重放 trace 起始状态与证明盘面不一致');
      if (trace.steps.length !== 1)
        fail('必须提供且只提供一条真实重放步骤');

      const entry = trace.steps[0];
      exactKeys(entry, [
        'index', 'step', 'scope', 'version', 'before', 'after', 'premises',
        'reads', 'refs', 'facts', 'provider', 'variant', 'trust', 'children',
      ], '重放步骤');
      if (entry.index !== 0 || entry.version !== 1 ||
          entry.scope !== 'root' ||
          entry.step?.kind !== 'derive' || entry.step?.rule?.type !== OP)
        fail('重放步骤不是无分支的单条 conn-gate-quota 规则');
      exactKeys(proof.root.steps[0], ['kind', 'rule', 'conclusions'], '证明根步骤');
      if (!same(entry.step, proof.root.steps[0]))
        fail('证明根步骤与重放步骤不一致');
      exactKeys(entry.step.rule, [
        'type', 'quota', 'core', 'cap', 'quotaM', 'quotaU', 'gates',
      ], 'conn-gate-quota 规则');
      if (!Array.isArray(entry.children) || entry.children.length)
        fail('不接受分支步骤');
      if (!Array.isArray(entry.premises) || entry.premises.length)
        fail('本视图不解释步骤外的前提');
      if (!Array.isArray(entry.refs) || entry.refs.length ||
          !Array.isArray(entry.facts) || entry.facts.length)
        fail('本视图不解释步骤携带的额外引用或事实');
      if (entry.provider !== 'legacy-rules' || entry.variant !== OP ||
          entry.trust !== 'legacy')
        fail('重放步骤不是单条 legacy conn-gate-quota 直接规则');
      const before = stateOf(entry.before, n, '重放前状态');
      const after = stateOf(entry.after, n, '重放后状态');
      if (!same(before, initial)) fail('重放前状态改变了原盘');
      const target = proof.target.cell;
      const expectedAfter = before.slice();
      expectedAfter[target] = MINE;
      if (!same(after, expectedAfter)) fail('重放后状态应只把目标格改为雷');
      if (!same(traceAfter, expectedAfter))
        fail('重放 trace 最终状态与步骤结果不一致');
      const expectedReads = before.map((val, cell) => ({ cell, val }));
      if (!Array.isArray(entry.reads) || !same(entry.reads, expectedReads))
        fail('重放读取记录必须完整匹配重放前盘面');
      const conclusions = entry.step.conclusions;
      if (!Array.isArray(conclusions) || conclusions.length !== 1 ||
          conclusions[0]?.cell !== target || conclusions[0]?.val !== MINE)
        fail('结论必须恰为目标格是雷');
      exactKeys(conclusions[0], ['cell', 'val'], '步骤结论');

      const rule = entry.step.rule;
      if (rule.quotas !== undefined)
        fail('不支持多配额联合计数');
      if (rule.pins !== undefined &&
          (!Array.isArray(rule.pins) || rule.pins.length))
        fail('不支持多格核钉空');
      const quotaClue = clueAt(proof.clues, rule.quota, '配额');
      const adj = Core.buildAdj(N);
      const quotaInfo = Core.clueInfo(before, quotaClue, adj);
      const quotaU = sorted(quotaInfo.U);
      const cap = quotaClue.value - quotaInfo.m;
      if (!Number.isInteger(cap) || cap < 0 || rule.cap !== cap ||
          !Array.isArray(rule.quotaU) || !sameCells(sorted(rule.quotaU), quotaU))
        fail('配额线索、未知邻格或剩余雷数不一致');
      if (rule.quotaM !== quotaInfo.m)
        fail('配额线索的已有旗数与盘面不符');
      if (quotaU.includes(target)) fail('目标格不能落在配额线索的未知邻格里');

      const core = Array.isArray(rule.core) ? rule.core.slice() : [];
      if (core.length !== 1 || core[0] !== target ||
          rule.target !== undefined && rule.target !== target)
        fail('只接受单格公共核且核为目标格');

      const gates = Array.isArray(rule.gates) ? rule.gates : [];
      if (gates.length < 2 || gates.length > quotaU.length ||
          !(gates.length > cap))
        fail('窄口数必须超过线索剩余雷数且至少为二');
      const seenResidual = new Set(), seenGate = new Set(), checkedGates = [];
      for (const gate of gates) {
        if (!gate || typeof gate !== 'object') fail('窄口格式无效');
        exactKeys(gate, ['cells', 'residual', 'witness'], '窄口');
        const cells = Array.isArray(gate.cells) ? gate.cells.slice() : [];
        const residual = Array.isArray(gate.residual) ? gate.residual.slice() : [];
        if (!cells.length || !residual.length || new Set(cells).size !== cells.length ||
            new Set(residual).size !== residual.length ||
            cells.some(cell => !validCell(cell, n) || before[cell] !== UNK))
          fail('窄口或独有格组无效');
        if (!cells.includes(target))
          fail('每个窄口都必须包含公共核');
        const expectedCells = sorted([target, ...residual]);
        if (!sameCells(sorted(cells), expectedCells))
          fail('窄口必须恰由公共核和独有格组组成');
        if (residual.includes(target) || residual.some(cell => !quotaU.includes(cell)))
          fail('独有格组不是配额线索的未知邻格');
        for (const cell of residual) {
          if (seenResidual.has(cell)) fail('不同窄口的独有格组不能重叠');
          seenResidual.add(cell);
        }
        const gateKey = sorted(cells).join(',');
        if (seenGate.has(gateKey)) fail('不能重复同一个窄口');
        seenGate.add(gateKey);
        const checkedGate = {
          cells: sorted(cells),
          residual: sorted(residual),
        };
        checkedGate.witness = verifyWitness(proof, before, adj, null, checkedGate, gate.witness);
        checkedGates.push(checkedGate);
      }
      const pages = paginateGates(checkedGates);

      return {
        N, n, target, initial, before, after,
        entry, proof, rule,
        quota: quotaClue,
        quotaM: quotaInfo.m,
        quotaCap: cap,
        quotaU,
        gates: checkedGates,
        pages,
        residualUnion: sorted(seenResidual),
        cardCount: pages.length + 1,
      };
    } catch (error) {
      if (typeof process !== 'undefined' && process.env?.HINT_CONN_GATE_SINGLE_DEBUG)
        console.error('conn-gate single view:', error.message);
      return null;
    }
  }

  function cellName(api, cells) {
    return cells.length === 1 ? api.letter(cells[0]) : api.group(cells);
  }

  function gateName(api, info, gate) {
    return `${api.letter(info.target)}与${cellName(api, gate.residual)}`;
  }

  function flagSentence(clue, knownFlags) {
    return knownFlags === 0
      ? `${clue}周围没有已知雷`
      : `${clue}周围已有${knownFlags}面旗`;
  }

  function witnessSentence(api, info, gate, name = gateName(api, info, gate)) {
    const witness = gate.witness;
    if (witness.kind === 'known') {
      const a = api.letter(witness.a), b = api.letter(witness.b);
      return `遮住${name}后，两面旗${a}与${b}被已知空格隔开，没有绕路；` +
        `按 [C]，雷路必经这组格，所以${name}中至少有一颗雷。`;
    }
    if (witness.kind === 'clue') {
      const clue = api.clue(witness.clue.cell);
      const cells = cellName(api, witness.cells);
      const anchor = api.letter(witness.anchor);
      const countText = `${flagSentence(clue, witness.knownFlags)}，` +
        `读数是${witness.clue.value}，未知邻格还要放${witness.need}颗雷。`;
      const forced = `这条线索的未知邻格里，除${cells}与${name}这两组格以外只有` +
        `${witness.outside}格，最多放${witness.outside}颗雷，所以这两组格中至少有一颗雷。`;
      const connect = `${cells}里不在${name}中的格都在同一侧；按 [C]，` +
        `它们到已知雷${anchor}的雷路只能经过${name}，因此${name}中至少有一颗雷。`;
      return countText + forced + connect;
    }
    const [first, second] = witness.sides;
    const firstCells = cellName(api, first.cells);
    const secondCells = cellName(api, second.cells);
    const side = (item, clue, cells) => {
      return `${flagSentence(clue, item.knownFlags)}，读数是${item.clue.value}，` +
        `未知邻格还要放${item.need}颗雷；这条线索的未知邻格里，除${cells}与${name}这两组格以外` +
        `只有${item.outside}格，最多放${item.outside}颗雷，所以这两组格中至少有一颗雷。`;
    };
    return side(first, api.clue(first.clue.cell), firstCells) +
      side(second, api.clue(second.clue.cell), secondCells) +
      `${firstCells}和${secondCells}在${name}外的部分分处两侧；` +
      `按 [C]，连接两侧的雷路只能经过${name}，因此${name}中至少有一颗雷。`;
  }

  function cardList(proof, traceOrEntries, info, writer) {
    const targetName = apiTarget => apiTarget.letter(info.target);
    const witnessCards = info.pages.map((page, index) => {
      const card = writer.card({
        number: index + 1,
        before: info.before,
        conclusions: [],
        css: 'punified-card pconn-gate-single-witness',
        describe: api => {
          const target = targetName(api);
          const names = page.map(gate => gateName(api, info, gate));
          const intro = index === 0
            ? [`按 [C]，所有雷必须连成一片；只保留未定格和已知雷时，安全格会挡住绕路。` +
                `把相关雷路必经的格组叫作${api.wiki('conn-gate-quota', '窄口')}；` +
                `每个窄口都含有共同格${target}。`]
            : [];
          return {
            title: page.length === 1
              ? `${names[0]}中至少有一颗雷`
              : '每个窄口都至少有一颗雷',
            text: [
              ...intro,
              ...page.map((gate, gateIndex) =>
                witnessSentence(api, info, gate, names[gateIndex])),
            ],
          };
        },
      });
      card.before = info.before.slice();
      card.scope = info.entry.scope || 'root';
      card.role = 'derive';
      return card;
    });

    const finalCard = writer.card({
      number: witnessCards.length + 1,
      before: info.before,
      conclusions: [{ cell: info.target, val: MINE }],
      css: 'punified-card pconn-gate-single-mine',
      describe: api => {
        const target = targetName(api);
        const clue = api.clue(info.quota.cell);
        const residualUnion = api.group(info.residualUnion);
        const prior = witnessCards.length === 1
          ? '前一张卡'
          : `前${witnessCards.length}张卡`;
        const k = info.gates.length;
        return {
          title: `${target}是雷`,
          text: [
            `${prior}已经说明，这${k}个窄口都至少有一颗雷。`,
            `${flagSentence(clue, info.quotaM)}，读数是${info.quota.value}，` +
              `所以未知邻格中一共有${info.quotaCap}颗雷。各窄口除${target}外的独有格` +
              `互不重叠，合起来是${residualUnion}，它们都在${clue}的未知邻格里，` +
              `所以${residualUnion}最多有${info.quotaCap}颗雷。`,
            `从每个窄口各取一颗雷。独有格互不重叠，同一颗独有雷只能属于一个窄口；` +
              `只有共同格${target}中的雷能同时属于两个或更多窄口。${residualUnion}` +
              `最多有${info.quotaCap}颗雷，少于窄口数${k}，不能让每个窄口都分到一颗独有雷，` +
              `所以至少有一颗取到的雷落在共同格${target}。因此${target}是雷。`,
          ],
        };
      },
    });
    finalCard.before = info.before.slice();
    finalCard.scope = info.entry.scope || 'root';
    finalCard.role = 'derive';
    return [...witnessCards, finalCard];
  }

  function render(proof, traceOrEntries, options = {}) {
    const info = analyze(proof, traceOrEntries);
    if (!info) return null;
    const writer = options.writer || View.createProofWriter(proof);
    const cards = cardList(proof, traceOrEntries, info, writer);
    const witnessCards = cards.slice(0, -1);
    const finalCard = cards[cards.length - 1];
    if (witnessCards.length !== info.pages.length ||
        cards.length !== info.cardCount)
      fail('见证卡分页数量与窄口见证不一致');
    for (const card of witnessCards)
      if (!same(card.after, info.before))
        fail('见证卡提前改变了盘面');
    if (!same(finalCard.after, info.after))
      fail('最后一张卡状态与重放结果不一致');
    if (witnessCards.some(card =>
      card.before[info.target] !== UNK || card.after[info.target] !== UNK) ||
        finalCard.before[info.target] !== UNK || finalCard.after[info.target] !== MINE)
      fail('图卡状态与目标结论不一致');

    const shown = (card, cell) => card.references.singles.includes(cell) ||
      card.opts.regionColors.has(cell);
    for (let index = 0; index < info.pages.length; index++) {
      const card = witnessCards[index];
      for (const gate of info.pages[index]) {
        for (const cell of gate.residual)
          if (!shown(card, cell))
            fail('见证卡没有标出本页窄口的全部独有格');
        const witness = gate.witness;
        if (witness.kind === 'known') {
          if (!shown(card, witness.a) || !shown(card, witness.b))
            fail('见证卡没有标出已知雷两侧');
        } else if (witness.kind === 'clue') {
          if (!card.references.clues.includes(witness.clue.cell) ||
              !card.opts.clueBadges.has(witness.clue.cell) ||
              !shown(card, witness.anchor) ||
              witness.cells.some(cell => !shown(card, cell)))
            fail('见证卡没有显示实际使用的线索计数见证');
        } else {
          for (const side of witness.sides)
            if (!card.references.clues.includes(side.clue.cell) ||
                !card.opts.clueBadges.has(side.clue.cell) ||
                side.cells.some(cell => !shown(card, cell)))
              fail('见证卡没有显示实际使用的双线索见证');
        }
      }
    }

    const finalGroups = finalCard.references.groups;
    if (finalGroups.length !== 1 ||
        !sameCells(finalGroups[0], info.residualUnion))
      fail('最后一张卡必须只引用残组并集');
    if (!sameCells(sorted(finalCard.opts.regionColors.keys()), info.residualUnion) ||
        !sameCells(sorted(finalCard.references.singles), [info.target]))
      fail('最后一张卡不能逐格或逐个残组另作标记');

    for (const card of cards) {
      const text = stripHtml(card.title) + stripHtml(card.text);
      if (BANNED.test(text)) fail('图卡含有禁用措辞或坐标');
      if (/[?？]\s*$/.test(stripHtml(card.title))) fail('标题必须直接写结论');
      for (const group of card.references.groups) {
        if (group.length < 2) continue;
        if (!group.every(cell => card.opts.regionColors.has(cell) ||
            card.references.singles.includes(cell)))
          fail('多格组中有格既无染色也无单格字母');
      }
      for (const cell of card.opts.regionColors.keys()) {
        if (!card.references.groups.some(group => group.includes(cell)))
          fail('染色格不属于任何正文格组');
      }
    }
    if (!finalCard.opts.letters.has(info.target) &&
        !finalCard.references.singles.includes(info.target))
      fail('目标没有单格字母');
    for (const card of cards)
      for (const clue of card.references.clues)
        if (!card.opts.clueBadges.has(clue))
          fail('被引用的线索缺少编号');

    const html = writer.html(proof, cards, options.assumedCells || []);
    const text = writer.text(cards);
    if (BANNED.test(stripHtml(text))) fail('正文含有禁用措辞或坐标');
    return { analysis: info, writer, cards, html, text };
  }

  function handlesOp(op) {
    return op === OP;
  }

  return Object.freeze({
    OP,
    handlesOp,
    analyze,
    render,
    html: (proof, trace, options) => render(proof, trace, options)?.html || null,
    text: (proof, trace, options) => render(proof, trace, options)?.text || null,
  });
});
