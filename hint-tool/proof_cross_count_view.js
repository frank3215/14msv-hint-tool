/* Human-readable cards for one replayed [X] count-source step and for the
 * complete x.count-source -> count-fill direct chain. The complete-chain
 * entry independently verifies the whole certificate before rendering.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_core.js'), require('./proof_view.js'),
      require('./proof_cross_count_source.js'), require('./proof_certificate.js'));
  else root.HintProofCrossCountView = factory(root.HintProofCore, root.HintProofView,
    root.HintProofCrossCountSource, null, () => root.HintProofCertificate);
})(typeof self !== 'undefined' ? self : this, function (Core, View, Source, Certificate, getCertificate) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const OP = 'x.count-source';
  const FILL = 'count-fill';
  const fail = message => { throw new Error('X 来源图卡：' + message); };
  const handles = op => op === OP;
  const certificateAPI = () => Certificate ||
    (typeof getCertificate === 'function' ? getCertificate() : null);

  const stable = value => value === null || typeof value !== 'object' ? JSON.stringify(value)
    : Array.isArray(value) ? '[' + value.map(stable).join(',') + ']'
      : '{' + Object.keys(value).sort().map(key =>
        JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const valuesOf = value =>
    Array.isArray(value) || ArrayBuffer.isView(value) ? Array.from(value) : null;
  const fields = (value, keys) => value && typeof value === 'object' && !Array.isArray(value) &&
    Object.keys(value).every(key => keys.includes(key));
  function sameValue(a, b) {
    if (a === b) return true;
    if (a === null || b === null || typeof a !== 'object' || typeof b !== 'object')
      return false;
    if (Array.isArray(a) !== Array.isArray(b) ||
        Array.isArray(a) && a.length !== b.length) return false;
    const left = Reflect.ownKeys(a), right = Reflect.ownKeys(b);
    return left.length === right.length && left.every(key =>
      Object.prototype.hasOwnProperty.call(b, key) && sameValue(a[key], b[key]));
  }
  const plainText = value => String(value)
    .replace(/<br\s*\/?>/gi, ' ')
    .replace(/<[^>]*>/g, '')
    .replace(/&lt;/g, '<')
    .replace(/&gt;/g, '>')
    .replace(/&amp;/g, '&')
    .trim();

  function validState(st, n) {
    return Array.isArray(st) && st.length === n &&
      st.every(value => value === UNK || value === SAFE || value === MINE);
  }

  function proofContext(proof, entry) {
    if (!proof || proof.version !== 2 || proof.cross !== true ||
        proof.multi || proof.liar || proof.wall || proof.cancellation || proof.domino)
      fail('只支持纯 [X] 十字线证明');
    const N = proof.N, n = N * N;
    if (!Number.isInteger(N) || N < 1 || !Core.validRows(N, proof.rows, false))
      fail('盘面行无效');
    const initial = Array.from(Core.parseRows(N, proof.rows, false));
    if (proof.facts !== undefined) {
      const declared = valuesOf(proof.facts);
      if (!validState(declared, n) || declared.some((value, cell) => value !== initial[cell]))
        fail('证书记载的盘面事实与 rows 不符');
    }
    if (!Core.validTarget(proof.target, n)) fail('目标格无效');
    if (!Array.isArray(proof.clues)) fail('缺少授权线索表');
    const baseReach = proof.reach ?? 2;
    if (!Number.isInteger(baseReach)) fail('proof reach 无效');
    const clues = proof.clues.map(clue => {
      if (!clue || !Number.isInteger(clue.cell) || !Number.isInteger(clue.value))
        fail('授权线索格式无效');
      const reach = clue.reach ?? baseReach;
      if (!Number.isInteger(reach)) fail('授权线索 reach 无效');
      return { cell: clue.cell, value: clue.value, cross: true, reach };
    });
    if (Core.clueEvidenceError(N, proof.rows, initial, clues,
      false, false, false, false, true))
      fail('授权线索与盘面不符');

    const before = valuesOf(entry?.before);
    if (!validState(before, n)) fail('缺少有效的重放前状态');
    if (initial.some((value, cell) => value !== UNK && before[cell] !== value))
      fail('重放前状态与盘面已知事实冲突');

    const ctx = {
      ...proof, N, n, rows: proof.rows.slice(), facts: initial, clues,
      cross: true, reach: baseReach, version: 2,
      multi: false, liar: false, wall: false, cancellation: false,
    };
    return { ctx, before, after: valuesOf(entry?.after) };
  }

  function checkReplayShape(entry, proofInfo) {
    const step = entry.step;
    if (!step || step.kind !== 'operator' || !handles(step.op))
      fail('步骤不是 X 计数来源');
    if (!fields(step.args, ['clue']) ||
        !fields(step.args.clue, ['cell', 'value']) ||
        !Number.isInteger(step.args.clue.cell) ||
        !Number.isInteger(step.args.clue.value))
      fail('来源步骤必须只引用一条线索');
    if (!Array.isArray(step.premises) || step.premises.length !== 0 ||
        !Array.isArray(entry.premises) || entry.premises.length !== 0)
      fail('来源步骤不能带前提');
    if (!Array.isArray(step.children) || step.children.length !== 0 ||
        entry.children !== undefined &&
        (!Array.isArray(entry.children) || entry.children.length !== 0))
      fail('来源步骤不能含分支');
    if (!Array.isArray(entry.refs) && entry.refs !== undefined ||
        Array.isArray(entry.refs) && entry.refs.length !== 0)
      fail('来源步骤不能引用其他结论');

    if (!Array.isArray(step.claims) || step.claims.length !== 1)
      fail('来源步骤必须恰有一个结论');
    const claim = step.claims[0], prop = claim?.prop, body = prop?.body;
    if (!Number.isInteger(claim?.id) || claim.id < 1 ||
        !fields(prop, ['theory', 'body']) || prop.theory !== 'count' ||
        !fields(body, ['cells', 'side', 'value']) || body.side !== 'exact' ||
        !Number.isInteger(body.value) || !Array.isArray(body.cells) ||
        body.cells.some(cell => !Number.isInteger(cell)))
      fail('来源步骤只能声明一个普通精确计数');

    if (!Array.isArray(entry.facts) || entry.facts.length !== 1)
      fail('重放事实必须恰含当前计数结论');
    const fact = entry.facts[0];
    if (fact?.kind !== 'prop' || fact.id !== claim.id ||
        typeof entry.scope !== 'string' || fact.scope !== entry.scope ||
        stable(fact.content) !== stable(prop))
      fail('重放事实与当前 claim 不匹配');

    const after = proofInfo.after;
    if (!validState(after, proofInfo.before.length))
      fail('缺少有效的重放后状态');
    if (after.some((value, cell) => value !== proofInfo.before[cell]))
      fail('来源步骤前后不得改变任何格的雷空状态');
    return { claim, fact };
  }

  function inspect(proof, entry) {
    if (!entry?.step || !handles(entry.step.op)) return null;
    const info = proofContext(proof, entry);
    const { claim, fact } = checkReplayShape(entry, info);
    const snapshot = { st: info.before.slice(), version: 2 };
    const checked = Source.check(info.ctx, snapshot, {
      step: entry.step, claims: entry.step.claims, premises: [],
    });
    if (!checked) fail('当前 before 与关键前提未通过 X 来源独立重算');

    const analysis = Source.analyze(info.ctx, snapshot, entry.step.args.clue);
    if (!analysis) fail('无法从授权线索重算十字线');
    const body = claim.prop.body;
    if (!sameCells(body.cells, analysis.cells) || body.value !== analysis.need)
      fail('重算的十字线格组或雷数与声明不符');
    if (entry.reads !== undefined) {
      if (!Array.isArray(entry.reads) ||
          entry.reads.length !== checked.reads.length ||
          entry.reads.some((read, index) =>
            read?.cell !== checked.reads[index].cell ||
            read?.val !== checked.reads[index].val))
        fail('重放 reads 与十字线重算结果不符');
    }
    return {
      op: OP, before: info.before.slice(), after: info.after.slice(),
      clue: { ...analysis.clue }, reach: analysis.reach,
      all: analysis.all.slice(), cells: analysis.cells.slice(),
      flags: analysis.flags.slice(), known: analysis.known,
      count: analysis.count, need: analysis.need,
      reads: checked.reads.map(read => ({ ...read })),
      claim: { id: claim.id, prop: structuredClone(claim.prop) },
      fact: structuredClone(fact),
    };
  }

  function exactWords(count, length) {
    if (count === 0) return length === 1 ? '为空' : '全为空';
    if (count === length) return length === 1 ? '是雷' : '全为雷';
    return `恰有 ${count} 颗雷`;
  }

  function cardContent(api, proof, analysis) {
    const group = api.group(analysis.cells);
    const targetInGroup = analysis.cells.includes(proof.target.cell);
    const title = `${group}${exactWords(analysis.need, analysis.cells.length)}`;
    const clue = api.clue(analysis.clue.cell);
    const lines = [
      `按 [X] 规则，${clue}的数字只数自身横向左右、纵向上下各到第 ${analysis.reach} 格` +
        `的十字线；棋盘边界外的部分裁短。`,
      `除线索格和已知旗外，这条十字线的未定格组成${group}。`,
    ];
    if (targetInGroup) lines.push(`${api.cell(proof.target.cell)}也在这组里。`);
    if (analysis.flags.length) {
      const flags = analysis.flags.map(cell => api.cell(cell)).join('、');
      lines.push(`这条十字线上的已知旗是${flags}。这些旗都是已知雷。`);
    } else {
      lines.push('这条十字线上没有已知旗。');
    }
    if (analysis.flags.length) {
      lines.push(`线索读数是 ${analysis.count}。扣除已知旗，` +
        `${group}${exactWords(analysis.need, analysis.cells.length)}。`);
    } else {
      lines.push(`线索读数是 ${analysis.count}，所以${group}` +
        `${exactWords(analysis.need, analysis.cells.length)}。`);
    }
    return { title, text: lines };
  }

  function assertCardShape(rendered, proof, analysis) {
    const before = analysis.before, after = rendered.after;
    if (!validState(after, before.length) ||
        after.some((value, cell) => value !== before[cell]))
      fail('图卡不得改变来源步骤的盘面状态');
    if (!rendered.references.clues.includes(analysis.clue.cell) ||
        rendered.opts.clueBadges.get(analysis.clue.cell) === undefined)
      fail('图卡没有用线索序号标出 X 线索');
    if (analysis.cells.length > 1) {
      for (const cell of analysis.cells)
        if (!rendered.opts.regionColors.has(cell))
          fail('未知组没有着色');
    }
    for (const cell of analysis.flags)
      if (!rendered.opts.letters.has(cell))
        fail('已知旗没有使用字母标记');
    if (analysis.cells.includes(proof.target.cell) &&
        !rendered.opts.letters.has(proof.target.cell))
      fail('目标在未知组内时必须单列字母');
  }

  function card(proof, entry, options = {}) {
    const analysis = inspect(proof, entry);
    if (!analysis) return null;
    const number = Number.isInteger(options.number) ? options.number :
      Number.isInteger(entry.index) ? entry.index + 1 : 1;
    const writer = options.writer || View.createProofWriter(proof);
    const rendered = writer.card({
      number,
      before: analysis.before.slice(),
      conclusions: [],
      css: 'punified-card px-count-source',
      describe: api => cardContent(api, proof, analysis),
    });
    assertCardShape(rendered, proof, analysis);
    return { analysis, card: rendered, writer };
  }

  function renderStep(proof, entry, options = {}) {
    const built = card(proof, entry, options);
    if (!built) return null;
    return {
      ...built,
      html: built.writer.html(proof, [built.card], options.assumedCells || []),
      text: built.writer.text([built.card]),
    };
  }

  function renderTrace(proof, traceOrEntries, options = {}) {
    const entries = Array.isArray(traceOrEntries)
      ? traceOrEntries
      : Array.isArray(traceOrEntries?.steps) ? traceOrEntries.steps : [];
    const writer = options.writer || View.createProofWriter(proof);
    const items = [];
    let nextNumber = Number.isInteger(options.number) ? options.number : null;
    for (const entry of entries) {
      if (!entry?.step || !handles(entry.step.op)) continue;
      const number = nextNumber !== null ? nextNumber++ :
        Number.isInteger(entry.index) ? entry.index + 1 : items.length + 1;
      const built = card(proof, entry, { ...options, number, writer });
      items.push({
        number, op: built.analysis.op, analysis: built.analysis,
        card: built.card,
        html: writer.html(proof, [built.card], options.assumedCells || []),
        text: writer.text([built.card]),
      });
    }
    return {
      writer, items, cards: items.map(item => item.card),
      analyses: items.map(item => item.analysis),
      html: items.map(item => item.html).join(''),
      text: items.map(item => item.text).join('\n'),
    };
  }

  function render(proof, traceOrEntry, options = {}) {
    if (traceOrEntry && !Array.isArray(traceOrEntry) &&
        traceOrEntry.step && !traceOrEntry.steps)
      return renderStep(proof, traceOrEntry, options);
    return renderTrace(proof, traceOrEntry, options);
  }

  function html(proof, traceOrEntry, options = {}) {
    const rendered = render(proof, traceOrEntry, options);
    return rendered ? rendered.html : '';
  }

  function text(proof, traceOrEntry, options = {}) {
    const rendered = render(proof, traceOrEntry, options);
    return rendered ? rendered.text : '';
  }

  const CHAIN_START = proof => {
    const steps = proof?.root?.steps;
    return Array.isArray(steps) && steps.length >= 2 &&
      steps[0]?.kind === 'operator' && steps[0]?.op === OP &&
      steps[1]?.kind === 'derive' && steps[1]?.rule?.type === FILL;
  };

  function verifyCompleteProof(proof, suppliedTrace) {
    const Cert = certificateAPI();
    if (!Cert || typeof Cert.verifyProof !== 'function')
      fail('公共 Certificate.verifyProof 不可用');
    let candidate;
    try {
      candidate = structuredClone(proof);
    } catch (error) {
      fail('证明无法结构化复制');
    }
    if (!candidate || candidate.version !== 2 || candidate.mode !== 'direct' ||
        candidate.cross !== true || candidate.total != null)
      fail('完整链只接受不读取总雷数的 v2 [X] 直接证明');
    if (['multi', 'liar', 'wall', 'cancellation', 'domino', 'p', 'e',
      'snake', 'balance', 'conn', 'outside', 'quad', 'triple']
      .some(key => candidate[key] === true))
      fail('完整链不得混入其他规则');
    const root = candidate.root;
    if (!root || root.scope !== 'root' || root.direct !== true ||
        root.finish?.type !== 'goal' ||
        !Array.isArray(root.imports) || root.imports.length ||
        !Array.isArray(root.assumptions) || root.assumptions.length ||
        root.children !== undefined &&
          (!Array.isArray(root.children) || root.children.length) ||
        !Array.isArray(root.steps) || root.steps.length !== 2)
      fail('根证明必须是没有导入、假设、子节点或额外步骤的两步直证');
    if (!Array.isArray(candidate.clues) || candidate.clues.length !== 1)
      fail('两步完整链必须恰有一条授权 [X] 线索');

    const checked = Cert.verifyProof(structuredClone(candidate));
    if (!checked?.ok || !checked.trace)
      fail('公共 Certificate.verifyProof 失败：' +
        ((checked?.errors || ['未返回完整 trace']).join('；')));
    const trace = checked.trace;
    if (!suppliedTrace || Array.isArray(suppliedTrace) ||
        !Array.isArray(suppliedTrace.steps) ||
        !sameValue(suppliedTrace, trace))
      fail('传入的 trace 与公共重放的完整 trace 不一致');
    if (trace.version !== 2 || trace.status !== 'proved' ||
        trace.scope !== 'root' || trace.finish?.type !== 'goal' ||
        !sameValue(trace.target, candidate.target) ||
        !Array.isArray(trace.imports) || trace.imports.length ||
        !Array.isArray(trace.assumptions) || trace.assumptions.length ||
        trace.children !== undefined &&
          (!Array.isArray(trace.children) || trace.children.length) ||
        !Array.isArray(trace.steps) || trace.steps.length !== 2)
      fail('公共重放不是闭合的两步根直证');
    const initial = Array.from(Core.parseRows(candidate.N, candidate.rows, false));
    if (!sameValue(trace.before, initial) ||
        trace.assumed !== undefined && !sameValue(trace.assumed, initial) ||
        !validState(trace.after, initial.length))
      fail('公共重放的初始或最终盘面无效');
    for (let index = 0; index < trace.steps.length; index++) {
      const entry = trace.steps[index];
      const expectedBefore = index === 0 ? trace.before : trace.steps[index - 1].after;
      if (!entry || entry.index !== index || entry.scope !== 'root' ||
          entry.version !== 2 ||
          entry.children !== undefined &&
            (!Array.isArray(entry.children) || entry.children.length) ||
          !sameValue(entry.step, root.steps[index]) ||
          !validState(entry.before, initial.length) ||
          !validState(entry.after, initial.length) ||
          !sameValue(entry.before, expectedBefore))
        fail(`第 ${index + 1} 步与根步骤或完整重放不符`);
    }
    if (!sameValue(trace.steps.at(-1).after, trace.after))
      fail('最后一步之后的状态与完整 trace 最终盘面不符');
    const ancestors = Cert.directGoalSteps(trace, candidate.target);
    if (!Array.isArray(ancestors) || ancestors.length !== 2 ||
        ancestors[0]?.index !== 0 || ancestors[1]?.index !== 1)
      fail('完整 trace 含不属于目标祖先链的额外步骤');
    return { proof: candidate, trace, entries: trace.steps, checked };
  }

  function checkOneClueAndSource(candidate, sourceEntry) {
    if (!sourceEntry || sourceEntry.index !== 0 || sourceEntry.scope !== 'root')
      fail('第一步必须是根作用域的 x.count-source');
    const analysis = inspect(candidate, sourceEntry);
    if (!analysis) fail('第一步不是可重算的 x.count-source');
    if (candidate.clues.length !== 1 ||
        candidate.clues[0].cell !== analysis.clue.cell ||
        candidate.clues[0].value !== analysis.clue.value)
      fail('授权线索表与来源重算结果不一致');
    const body = analysis.claim.prop.body;
    if (body.side !== 'exact' ||
        (body.value !== 0 && body.value !== body.cells.length) ||
        !analysis.cells.length ||
        !analysis.cells.includes(candidate.target.cell))
      fail('完整链只接受覆盖目标的全空或全雷精确格组');
    const cells = new Set(analysis.cells);
    const flags = new Set(analysis.flags);
    const allowed = new Set(analysis.all);
    if (allowed.size !== analysis.all.length || !allowed.has(analysis.clue.cell) ||
        cells.size !== analysis.cells.length || flags.size !== analysis.flags.length)
      fail('十字线的格组、已知旗或线索存在重复或遗漏');
    const knownSafe = [];
    for (const cell of analysis.all) {
      if (cell === analysis.clue.cell) {
        if (analysis.before[cell] !== SAFE) fail('授权线索格不是已知安全格');
      } else if (analysis.before[cell] === MINE) {
        if (!flags.has(cell)) fail('十字线上的已知旗没有被完整重算');
      } else if (analysis.before[cell] === SAFE) {
        if (cells.has(cell)) fail('已知安全格被误算进未定格组');
        knownSafe.push(cell);
      } else if (analysis.before[cell] === UNK) {
        if (!cells.has(cell)) fail('十字线上的未定格没有被完整重算');
      } else {
        fail('十字线含有无效的已知状态');
      }
    }
    if (knownSafe.length + flags.size + cells.size + 1 !== analysis.all.length)
      fail('十字线的已知安全格、旗、未定格与线索没有恰好分完');
    return { ...analysis, knownSafe: knownSafe.sort((a, b) => a - b) };
  }

  function checkFill(candidate, sourceEntry, source, fillEntry) {
    if (!fillEntry || fillEntry.index !== 1 || fillEntry.scope !== 'root' ||
        fillEntry.version !== 2 ||
        fillEntry.children !== undefined &&
          (!Array.isArray(fillEntry.children) || fillEntry.children.length))
      fail('第二步必须是根作用域的平直 count-fill');
    const step = fillEntry.step;
    if (!step || step.kind !== 'derive' || step.rule?.type !== FILL ||
        !fields(step.rule, ['type', 'from']))
      fail('第二步不是可解释的 count-fill');
    const ref = { kind: 'prop', scope: sourceEntry.scope, id: source.claim.id };
    if (!sameValue(step.rule.from, ref) ||
        !Array.isArray(fillEntry.refs) || fillEntry.refs.length !== 1 ||
        !sameValue(fillEntry.refs[0], ref) ||
        !Array.isArray(fillEntry.premises) || fillEntry.premises.length !== 1 ||
        !fields(fillEntry.premises[0], ['ref', 'fact']) ||
        !sameValue(fillEntry.premises[0].ref, ref) ||
        !sameValue(fillEntry.premises[0].fact, source.claim.prop.body))
      fail('count-fill 没有只消费第一步刚发表的精确计数');
    if (Array.isArray(fillEntry.facts) && fillEntry.facts.length ||
        !Array.isArray(fillEntry.facts))
      fail('count-fill 不得另行发表计数事实');
    if (!Array.isArray(fillEntry.reads) ||
        !sameValue(fillEntry.reads,
          source.cells.map(cell => ({ cell, val: UNK }))))
      fail('count-fill 只应读取第一步精确格组中的未定格');
    if (!sameValue(fillEntry.before, sourceEntry.after) ||
        !sameValue(fillEntry.before, source.before))
      fail('第二步前的盘面与第一步重放结果不连续');

    const val = source.need === 0 ? SAFE : MINE;
    if (candidate.target.value !== val)
      fail('完整格组的雷空结论与目标值不符');
    const expectedConclusions = source.cells.map(cell => ({ cell, val }));
    if (!Array.isArray(step.conclusions) ||
        step.conclusions.length !== expectedConclusions.length ||
        step.conclusions.some((item, index) =>
          !fields(item, ['cell', 'val']) ||
          !sameValue(item, expectedConclusions[index])))
      fail('count-fill 的逐格结论与第一步发表的精确格组不符');
    const expectedAfter = fillEntry.before.slice();
    for (const cell of source.cells) {
      if (expectedAfter[cell] !== UNK)
        fail('count-fill 结论组包含已经确定的格');
      expectedAfter[cell] = val;
    }
    if (!sameValue(fillEntry.after, expectedAfter))
      fail('count-fill 重放后只应写定第一步发表的整个格组');
    return {
      ref, val, conclusions: expectedConclusions,
      before: source.before.slice(), after: expectedAfter,
    };
  }

  function chainCardContent(api, info) {
    const { source } = info;
    const multi = source.cells.length > 1;
    const group = multi ? api.group(source.cells) : api.letter(source.cells[0]);
    const flagGroup = source.flags.length > 1
      ? api.group(source.flags)
      : source.flags.length ? api.letter(source.flags[0]) : null;
    const safeGroup = source.knownSafe.length > 1
      ? api.group(source.knownSafe)
      : source.knownSafe.length ? api.letter(source.knownSafe[0]) : null;
    const safe = info.fill.val === SAFE;
    const title = multi
      ? `${group}${safe ? '全为空' : '全为雷'}`
      : `${group}${safe ? '为空' : '是雷'}`;
    const clue = api.clue(source.clue.cell);
    const lines = [
      `按 [X] 规则，${clue}的数字只数自身横向左右、纵向上下各到第 ${source.reach} 格的十字线；棋盘边界外的部分裁短。图上这些被标出的格就是这条十字线。`,
    ];
    if (source.knownSafe.length > 1)
      lines.push(`这条十字线上，除${clue}外，其余已翻开的格都在${safeGroup}；它们都安全，不能放雷。`);
    else if (source.knownSafe.length)
      lines.push(`这条十字线上，除${clue}外，其余已翻开的格只有${safeGroup}，安全，不能放雷。`);
    else
      lines.push(`这条十字线上，除${clue}外没有其他已翻开的格。`);
    if (source.flags.length)
      lines.push(`线上已插 ${source.flags.length} 面旗（${flagGroup}）。`);
    else
      lines.push('线上没有已知旗。');
    if (multi) {
      lines.push(`其余未翻开的格组成${group}。目标${api.letter(info.target)}也在${group}里。`);
    } else {
      lines.push(`除上述格和${clue}外，线上只剩${group}这一格未翻开。`);
    }
    if (safe) {
      if (source.flags.length) {
        lines.push(`这些旗已经是${clue}需要的 ${source.count} 颗雷；这条十字线上的其余未定格不能再放雷。`);
      } else {
        lines.push(`${clue}读数是 0，这条十字线上不能有雷。`);
      }
    } else {
      const need = source.need === 1 ? '一' : ` ${source.need} `;
      lines.push(
        `${clue}${source.flags.length ? '还需' : '需要'}${need}颗雷，` +
        (multi
          ? `正好填满${group}，所以${group}全为雷。`
          : `所以${group}是雷。`)
      );
    }
    return { title, text: lines };
  }

  function assertChainCard(card, info) {
    if (!card || !sameValue(card.recordIndices, [0, 1]) ||
        !sameValue(card.before, info.source.before) ||
        !sameValue(card.after, info.fill.after))
      fail('同一张 source→fill 卡没有完整覆盖两步重放状态');
    if (!sameValue(card.references.clues, [info.source.clue.cell]) ||
        card.opts.clueBadges.get(info.source.clue.cell) === undefined)
      fail('完整链图卡没有用序号标出唯一 [X] 线索');
    const sorted = cells => cells.slice().sort((a, b) => a - b);
    const expectedGroups = [];
    const expectedSingles = [];
    if (info.source.cells.length > 1) expectedGroups.push(sorted(info.source.cells));
    else expectedSingles.push(info.source.cells[0]);
    if (info.source.cells.length > 1) expectedSingles.push(info.target);
    if (info.source.flags.length > 1) expectedGroups.push(sorted(info.source.flags));
    else if (info.source.flags.length) expectedSingles.push(info.source.flags[0]);
    if (info.source.knownSafe.length > 1) expectedGroups.push(sorted(info.source.knownSafe));
    else if (info.source.knownSafe.length) expectedSingles.push(info.source.knownSafe[0]);
    expectedSingles.sort((a, b) => a - b);
    const actualGroups = card.references.groups.map(sorted);
    if (actualGroups.length !== expectedGroups.length ||
        expectedGroups.some(group => !actualGroups.some(cells => sameCells(cells, group))))
      fail('完整链图卡的多格区域没有逐一引用结论、旗或已翻开的安全格');
    const actualSingles = sorted(card.references.singles);
    if (!sameCells(actualSingles, expectedSingles) ||
        card.opts.letters.size !== expectedSingles.length ||
        expectedSingles.some(cell => card.opts.letters.get(cell) === undefined))
      fail('完整链图卡的单格引用与结论、单面旗或单格安全格不符');
    const labels = [...card.opts.letters.values()];
    if (new Set(labels).size !== labels.length)
      fail('完整链图卡出现重复字母');
    const sortedNew = Array.from(card.opts.newCells || []).sort((a, b) => a - b);
    if (!sameValue(sortedNew, info.source.cells))
      fail('完整链图卡写定的格与第一步精确格组不符');
    const expectedColors = new Map();
    if (info.source.cells.length > 1)
      for (const cell of info.source.cells) expectedColors.set(cell, 'blue');
    if (info.source.flags.length > 1)
      for (const cell of info.source.flags) expectedColors.set(cell, 'orange');
    if (info.source.knownSafe.length > 1)
      for (const cell of info.source.knownSafe) expectedColors.set(cell, 'violet');
    if (new Set(expectedColors.values()).size > 3 ||
        card.opts.regionColors.size !== expectedColors.size ||
        [...expectedColors].some(([cell, color]) =>
          card.opts.regionColors.get(cell) !== color))
      fail('完整链图卡的区域颜色必须严格区分结论、旗和安全格，且不超过三种');
    const marked = new Set([
      ...card.opts.clueBadges.keys(),
      ...card.opts.letters.keys(),
      ...card.opts.regionColors.keys(),
    ]);
    if (marked.size !== info.source.all.length ||
        info.source.all.some(cell => !marked.has(cell)))
      fail('完整链图卡没有用线索编号、字母或区域色完整标出整条十字线');
    const plainTitle = plainText(card.title);
    const plainBody = plainText(card.text);
    if (/名额|容量|扣除|扣去|扣减|联名|枚举|反证|分类讨论|占满|x\.count-source|count-fill|undefined|NaN/.test(plainTitle + plainBody))
      fail('完整链图卡含抽象术语、内部名或占位符');
    if (/\d\s*[+\-−=]\s*\d/.test(plainTitle + plainBody))
      fail('完整链图卡不应要求读者按算式做加减');
    const newFill = info.fill.val === MINE;
    if (newFill) {
      const ending = `所以${plainTitle}。`;
      if (!plainBody.endsWith(ending) ||
          plainBody.slice(0, -ending.length).includes(plainTitle))
        fail('完整链图卡应只在新正向填满句末出现一次标题结论');
    } else if (/所以[^。]*(?:为空|是雷|全为空|全为雷)/.test(plainBody)) {
      fail('完整链图卡不应在组句后重复标题结论');
    }
    if (info.source.cells.length > 1) {
      const expectedTitle = `蓝区${info.fill.val === SAFE ? '全为空' : '全为雷'}`;
      if (plainTitle !== expectedTitle)
        fail('多格完整链图卡标题必须直接写结论');
    } else {
      const cell = info.source.cells[0];
      if (card.opts.letters.get(cell) !== 'A' ||
          plainTitle !== `A${info.fill.val === SAFE ? '为空' : '是雷'}`)
        fail('单格完整链图卡必须使用唯一字母 A 并直接写结论');
    }
  }

  /*
   * Complete reader for a verified, flat direct proof:
   *   x.count-source -> count-fill
   * The entry verifies the entire proof and exact supplied trace itself.
   * It returns null only when the root does not begin with this family; once
   * that shape matches, extra steps or any mismatch are rejected.
   */
  function renderChain(proof, suppliedTrace, options = {}) {
    if (!CHAIN_START(proof)) return null;
    const replay = verifyCompleteProof(proof, suppliedTrace);
    const source = checkOneClueAndSource(replay.proof, replay.entries[0]);
    const fill = checkFill(replay.proof, replay.entries[0], source, replay.entries[1]);
    if (!sameValue(replay.entries[0].after, replay.entries[0].before))
      fail('x.count-source 步骤不得改变盘面');
    if (!sameValue(replay.entries[1].after, replay.trace.after))
      fail('完整链最终盘面与公共重放不符');

    const info = {
      chain: 'x.count-source-count-fill',
      proof: replay.proof, trace: replay.trace,
      source, fill, target: replay.proof.target.cell,
      recordIndices: [0, 1],
    };
    const writer = options.writer || View.createProofWriter(replay.proof);
    const number = Number.isInteger(options.number) ? options.number : 1;
    const card = writer.card({
      number,
      before: source.before.slice(),
      conclusions: fill.conclusions.map(item => ({ ...item })),
      reserved: [
        ...(source.cells.length > 1
          ? [{ cells: source.cells.slice(), color: 'blue' }] : []),
        ...(source.flags.length > 1
          ? [{ cells: source.flags.slice(), color: 'orange' }] : []),
        ...(source.knownSafe.length > 1
          ? [{ cells: source.knownSafe.slice(), color: 'violet' }] : []),
      ],
      css: 'punified-card px-count-source px-count-fill-chain',
      describe: api => chainCardContent(api, info),
    });
    card.before = source.before.slice();
    card.scope = 'root';
    card.role = 'derive';
    card.recordIndices = [0, 1];
    assertChainCard(card, info);
    return {
      writer, cards: [card], analysis: info,
      items: [{ entry: replay.entries[0], entries: replay.entries, analysis: info,
        card, writer }],
      recordIndices: [0, 1],
      html: writer.html(replay.proof, [card], options.assumedCells || []),
      text: writer.text([card]),
    };
  }

  return {
    handles, inspect, card, render, renderStep, renderTrace, renderChain,
    html, text,
  };
});
