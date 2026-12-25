/* Strict reader/writer for proofs whose atomic sources are per-clue V/X
 * local rules. It replays through the public certificate, binds the complete
 * trace/claims/target to the original input (when supplied), and renders every
 * step through the shared ProofWriter.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_core.js'), require('./proof_view.js'),
      require('./proof_certificate.js'), require('./proof_composition.js'), require('./local_clue_rules.js'),
      require('./proof_unique_intersection_chain_view.js'),
      require('./proof_domino_known_mine_contact_view.js'),
      require('./proof_domino_partner_cover_view.js'));
  else root.HintProofLocalClueView = factory(root.HintProofCore, root.HintProofView,
    root.HintProofCertificate, root.HintProofComposition, root.HintLocalClueRules,
    root.HintProofUniqueIntersectionChainView, root.HintProofDominoKnownMineContactView,
    root.HintProofDominoPartnerCoverView);
})(typeof self !== 'undefined' ? self : this, function (Core, View, Certificate, Composition, Local, ChainView,
  DominoContactView, DominoPartnerCoverView) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const LOCAL_OP = 'local.clue-source';
  const UNIQUE_OP = 'bool.unique-intersection';
  const CONTACT_OP = 'count.domino-known-mine-contact-cap';
  const COVER_OP = 'bool.domino-partner-cover-safe';
  const FILL_OP = 'count.fill';
  const PALETTE = ['blue', 'orange', 'violet', 'mint', 'rose', 'gold', 'indigo', 'lime'];

  function fail(message) {
    throw new Error('逐线索局部规则图卡：' + message);
  }

  const owns = (value, key) => Object.prototype.hasOwnProperty.call(value, key);
  const sorted = cells => Array.from(cells).sort((a, b) => a - b);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, i) => cell === b[i]);
  const plainText = value => String(value)
    .replace(/<br\s*\/?>/gi, ' ')
    .replace(/<[^>]*>/g, '')
    .replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&')
    .replace(/\s+/g, ' ').trim();
  const validState = (value, n) => Array.from(value || []).length === n &&
    Array.from(value || []).every(v => v === UNK || v === SAFE || v === MINE);

  function compileInputBinding(proof, input) {
    let compiled;
    try {
      compiled = Local.compileLocalEvidence(input);
    } catch (error) {
      fail('原始输入不能按同一逐线索 V/X 授权编译：' + (error.message || String(error)));
    }
    if (compiled.N !== proof.N || !Local.sameCanonical(compiled.rows, proof.rows) ||
        compiled.target.cell !== proof.target.cell || compiled.target.value !== proof.target.value ||
        !Local.sameCanonical(compiled.evidence, proof.evidence) ||
        !Local.sameCanonical(compiled.clues, proof.clues) ||
        !Local.sameCanonical(compiled.factsArray, proof.facts) ||
        (compiled.domino === true) !== (proof.domino === true)) {
      fail('原始输入的盘面、目标或最小 evidence/compiled clues 与证明不一致');
    }
    return compiled;
  }

  function validateSourceStep(entry, compiled, before, stateAfter) {
    const step = entry?.step;
    if (!step || step.kind !== 'operator' || step.op !== LOCAL_OP ||
        !step.args || Object.keys(step.args).length !== 1 || !owns(step.args, 'clue') ||
        !Array.isArray(step.premises) || step.premises.length ||
        !Array.isArray(step.children) || step.children.length ||
        !Array.isArray(step.claims) || step.claims.length !== 1 ||
        !Array.isArray(entry.children) || entry.children.length) {
      fail('源步骤不是单条授权的 local.clue-source');
    }
    const matches = compiled.clues.filter(clue =>
      Local.stableKey(clue) === Local.stableKey(step.args.clue));
    if (matches.length !== 1) fail('源步骤的 rule/source/evidence 身份不在授权线索中');
    const clue = matches[0];
    const clueIndex = compiled.clues.findIndex(item => Local.stableKey(item) === Local.stableKey(clue));
    const derived = Local.deriveSourceFact(compiled.N, before, clue);
    if (!derived) fail('源步骤在当前盘面下不能形成一条合法的未知格精确雷数');
    const claim = step.claims[0];
    const prop = claim?.prop;
    if (!prop || prop.theory !== 'count' || !prop.body ||
        prop.body.side !== 'exact' || prop.body.value !== derived.value ||
        !sameCells(prop.body.cells, derived.cells)) {
      fail('源步骤的结论不是当前未知格的一条 exact 普通雷数');
    }
    if (!sameCells(Array.from(entry.after), stateAfter)) fail('源步骤改动了盘面状态');
    return {
      kind: 'source', entry, clue, clueIndex, step,
      fact: { cells: derived.cells.slice(), side: 'exact', value: derived.value },
      derived,
      claimId: claim.id,
    };
  }

  function projectCount(fact, before) {
    if (!fact || !Array.isArray(fact.cells) ||
        !['exact', 'min', 'max'].includes(fact.side) ||
        !Number.isInteger(fact.value)) return null;
    const cells = fact.cells.filter(cell => before[cell] === UNK).sort((a, b) => a - b);
    const known = fact.cells.filter(cell => before[cell] === MINE).length;
    const value = fact.value - known;
    if (!cells.length || value < 0 || value > cells.length) return null;
    return { cells, side: fact.side, value };
  }

  function validateUniqueStep(entry, proof, compiled, before, sourceByClaim, stateAfter) {
    const step = entry?.step;
    if (!step || step.kind !== 'operator' || step.op !== UNIQUE_OP ||
        !step.args || Object.keys(step.args).length !== 1 || !owns(step.args, 'val') ||
        ![0, 1].includes(step.args.val) ||
        !Array.isArray(step.premises) || step.premises.length < 2 ||
        !Array.isArray(step.children) || step.children.length ||
        !Array.isArray(step.claims) || !step.claims.length ||
        !Array.isArray(entry.children) || entry.children.length ||
        !Array.isArray(entry.premises)) {
      fail('组合步骤不是单条完整的 bool.unique-intersection');
    }
    const premises = [];
    for (const premise of entry.premises) {
      const ref = premise?.ref;
      if (!ref || ref.kind !== 'prop' || ref.scope !== 'root' || !Number.isInteger(ref.id))
        fail('唯一交集前提不是本步之前的局部计数结论');
      const source = sourceByClaim.get(`root:${ref.id}`);
      if (!source) fail('唯一交集前提没有对应的完整局部线索来源');
      if (!premise.prop || premise.prop.theory !== 'count' ||
          !Local.sameCanonical(premise.prop.body, source.fact)) {
        fail('唯一交集前提的计数命题与来源步骤不一致');
      }
      const fact = projectCount(premise.fact || premise.prop.body, before);
      if (!fact) fail('唯一交集前提在当前盘面下不能投影为有效未知格计数');
      premises.push({ ...premise, source, fact });
    }
    const facts = premises.map(item => item.fact);
    const derived = Composition.uniqueIntersection(facts, step.args.val);
    if (!derived || !derived.common.length || !derived.items.length)
      fail('独立重算的唯一交集为空或不成立');
    const claims = step.claims.map(claim => {
      const prop = claim?.prop;
      if (!prop || prop.theory !== 'bool' || !prop.body ||
          !Number.isInteger(prop.body.cell) || ![0, 1].includes(prop.body.val))
        fail('唯一交集步骤缺少完整的格结论 claims');
      return { cell: prop.body.cell, val: prop.body.val };
    });
    if (claims.length !== derived.items.length ||
        claims.some((item, i) => item.cell !== derived.items[i].cell ||
          item.val !== derived.items[i].val)) {
      fail('唯一交集的全部结论与独立重算不逐格一致');
    }
    if (!claims.some(item => item.cell === proof.target.cell &&
        item.val === proof.target.value)) {
      fail('唯一交集没有推出证明目标');
    }
    const projectedAfter = before.slice();
    for (const item of claims) {
      if (before[item.cell] !== UNK && before[item.cell] !== item.val)
        fail('唯一交集结论改写了已确定的盘面格');
      projectedAfter[item.cell] = item.val;
    }
    if (!sameCells(Array.from(entry.after), stateAfter) ||
        !sameCells(projectedAfter, stateAfter)) fail('唯一交集步骤的盘面状态不符');
    return {
      kind: 'unique', entry, step, premises, val: step.args.val,
      whole: premises[0], parts: premises.slice(1),
      facts, common: derived.common.slice(),
      conclusions: derived.items.map(item => ({ ...item })),
      claims,
    };
  }

  function validateTrace(proof, trace, compiled) {
    if (!trace || trace.version !== 2 || trace.scope !== 'root' ||
        trace.status !== 'proved' || !trace.finish || trace.finish.type !== 'goal' ||
        (trace.imports || []).length || (trace.assumptions || []).length ||
        !trace.target || trace.target.cell !== proof.target.cell ||
        trace.target.value !== proof.target.value ||
        !Array.isArray(trace.steps) || !trace.steps.length) {
      fail('完整重放 trace 不是根作用域直接目标证明');
    }
    const n = proof.N * proof.N;
    if (!validState(trace.before, n) || !sameCells(Array.from(trace.before), Array.from(proof.facts)) ||
        !sameCells(Array.from(trace.after), Array.from(trace.steps.at(-1).after))) {
      fail('完整 trace 的初始或最终盘面与证明不符');
    }
    const chain = Certificate.directGoalSteps(trace, proof.target);
    if (chain.length !== trace.steps.length ||
        chain.some((entry, i) => entry.index !== trace.steps[i].index)) {
      fail('存在未进入目标依赖链的隐含步骤，不能只按算子名筛选审核');
    }
    let state = Array.from(trace.before);
    const sourceByClaim = new Map();
    const model = [];
    for (const entry of trace.steps) {
      if (!entry || entry.scope !== 'root' || entry.version !== 2 ||
          !sameCells(Array.from(entry.before), state) || entry.step?.scope !== undefined) {
        fail('步骤作用域或顺序盘面不符');
      }
      const before = state.slice();
      if (entry.step?.kind === 'operator' && entry.step.op === LOCAL_OP) {
        const expectedAfter = before.slice();
        const item = validateSourceStep(entry, compiled, before, expectedAfter);
        if (!sameCells(Array.from(entry.after), expectedAfter))
          fail('源步骤后盘面发生了未声明改动');
        sourceByClaim.set(`root:${item.claimId}`, item);
        model.push(item);
        state = expectedAfter;
      } else if (entry.step?.kind === 'operator' && entry.step.op === UNIQUE_OP) {
        const expectedAfter = before.slice();
        for (const claim of entry.step.claims || []) {
          const body = claim?.prop?.body;
          if (body && Number.isInteger(body.cell) && [0, 1].includes(body.val))
            expectedAfter[body.cell] = body.val;
        }
        const item = validateUniqueStep(entry, proof, compiled, before, sourceByClaim, expectedAfter);
        model.push(item);
        state = expectedAfter;
      } else {
        fail('图卡不支持未审核的步骤算子：' + String(entry.step?.op || entry.step?.kind));
      }
    }
    if (!sameCells(state, Array.from(trace.after)) ||
        state[proof.target.cell] !== proof.target.value) {
      fail('完整 trace 的最终盘面没有推出目标结论');
    }
    return { steps: model };
  }

  function sameValue(a, b) {
    return Local.stableKey(a) === Local.stableKey(b);
  }

  function buildAtoms(compiled) {
    const facts = compiled.facts;
    const N = compiled.N;
    const signatures = new Map();
    for (let cell = 0; cell < N * N; cell++) {
      if (facts[cell] !== UNK || cell === compiled.target.cell) continue;
      const signature = compiled.clues.map(clue =>
        clue.geometry.cells.includes(cell) ? '1' : '0').join('');
      if (!signature.includes('1')) continue;
      if (!signatures.has(signature)) signatures.set(signature, []);
      signatures.get(signature).push(cell);
    }
    const atoms = [...signatures.entries()]
      .filter(([, cells]) => cells.length > 1)
      .sort((a, b) => {
        const ones = key => key.split('').filter(c => c === '1').length;
        return ones(b[0]) - ones(a[0]) || (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0);
      });
    if (atoms.length > PALETTE.length) fail('共同部分色区超过现有配色上限');
    const colors = new Map();
    atoms.forEach(([signature, cells], index) => colors.set(signature, PALETTE[index]));
    const colorOf = new Map();
    for (const [signature, cells] of atoms) for (const cell of cells) colorOf.set(cell, colors.get(signature));
    return { colorOf };
  }

  function makeMetal(compiled, viewerTarget) {
    const { colorOf } = buildAtoms(compiled);
    function split(cells) {
      const list = sorted(new Set(cells));
      const groups = new Map();
      for (const cell of list) {
        const key = colorOf.has(cell) ? 'c:' + colorOf.get(cell) : 's:' + cell;
        if (!groups.has(key)) groups.set(key, []);
        groups.get(key).push(cell);
      }
      return [...groups.entries()].map(([key, subset]) => ({
        key,
        subset,
        color: key.startsWith('c:') ? key.slice(2) : null,
      }));
    }
    function mention(cells, api, bag) {
      return split(cells).map(({ key, subset, color }) => {
        if (key.startsWith('c:') && subset.length > 1) {
          const groupKey = subset.join(',');
          if (!bag || !bag.has(groupKey)) {
            if (bag) bag.set(groupKey, { cells: subset.slice(), color });
          }
          return api.group(subset);
        }
        return subset.map(cell => api.cell(cell)).join('、');
      }).join('、');
    }
    function reserve(cells, bag) {
      for (const { key, subset, color } of split(cells)) {
        if (key.startsWith('c:') && subset.length > 1) {
          const groupKey = subset.join(',');
          if (!bag.has(groupKey)) bag.set(groupKey, { cells: subset.slice(), color });
        }
      }
    }
    return { mention, reserve };
  }

  function sourceContent(api, model, mention, bag) {
    const clue = model.clue;
    const derived = model.derived;
    const fact = model.fact;
    const known = sorted(derived.knownMines);
    const title = api.count(fact);
    const lines = [];
    lines.push(`${api.clue(clue.cell)}按${Local.ruleLabel(clue.rule)}计数（${Local.ruleDescription(clue.rule)}），盘面显示读数为 ${clue.value}。`);
    lines.push(known.length
      ? `它的读取范围里已有 ${known.length} 颗盘面已知雷：${mention(known, api, bag)}。`
      : '它的读取范围里目前没有盘面已知雷。');
    lines.push(`扣去读取范围里的已知雷后，当前未知格是 ${mention(derived.cells, api, bag)}；所以${api.count(fact)}。`);
    return { title, text: lines.join('<br>') };
  }

  function uniqueContent(api, model, proof, compiled, mention, bag) {
    const target = proof.target;
    const conclusions = model.claims;
    const targetLabel = api.cell(target.cell);
    const title = `${targetLabel}必为${target.value === MINE ? '雷' : '空'}`;
    const lines = [];
    const whole = model.whole, parts = model.parts;
    const wholeFact = whole.fact;
    for (const premise of [whole, ...parts]) {
      const clue = premise.source.clue;
      const fact = premise.fact;
      lines.push(`由${api.clue(clue.cell)}（${Local.ruleLabel(clue.rule)}），${api.count(fact)}。`);
    }
    const common = sorted(model.common);
    lines.push(`这些线索共同看到的格子（共同格）是 ${mention(common, api, bag)}。`);
    const exclusiveLines = [];
    for (let i = 0; i < model.premises.length; i++) {
      const item = model.premises[i];
      const others = model.premises.filter((_, j) => j !== i).flatMap(p => p.fact.cells);
      const exclusive = item.fact.cells.filter(cell => !others.includes(cell));
      exclusiveLines.push(exclusive.length
        ? `${api.clue(item.source.clue.cell)}独有的格子（独有格）是 ${mention(exclusive, api, bag)}`
        : `${api.clue(item.source.clue.cell)}没有独有的格子（独有格为空）`);
    }
    lines.push(exclusiveLines.join('；') + '。');
    const wholeCells = whole.fact.cells;
    const outside = wholeCells.filter(cell => !common.includes(cell));
    const wholeCount = whole.fact.value;
    const val = model.val;
    // An exact subset and a single extra cell can be read directly as an
    // adjacent-clue comparison. The public checker has already verified all
    // claims; this changes only their explanation.
    if (parts.length === 1 && sameCells(parts[0].fact.cells, common) &&
        outside.length === 1 &&
        (wholeCount === parts[0].fact.value || wholeCount === parts[0].fact.value + 1)) {
      const part = parts[0];
      lines.push(`${api.clue(whole.source.clue.cell)}和${api.clue(part.source.clue.cell)}共同看到${mention(common, api, bag)}，数到的是同一批雷。`);
      lines.push(wholeCount === part.fact.value
        ? `${api.clue(whole.source.clue.cell)}还看到${api.cell(outside[0])}，但两条线索数到的雷一样多，因此${api.cell(outside[0])}为空。`
        : `${api.clue(whole.source.clue.cell)}比${api.clue(part.source.clue.cell)}多看到${api.cell(outside[0])}，也多看到一颗雷，因此${api.cell(outside[0])}是雷。`);
      lines.push(conclusions.map(item =>
        `${api.cell(item.cell)}必为${item.val === MINE ? '雷' : '空'}`).join('；') + '。');
      return { title, text: lines.join('<br>') };
    }
    if (val === 0) {
      lines.push(`${api.clue(whole.source.clue.cell)}看到的${mention(wholeCells, api, bag)}共 ${wholeCells.length} 格，恰有 ${wholeCount} 颗雷，也就是其中只有 1 个空格。`);
      for (const part of parts) {
        lines.push(`${api.clue(part.source.clue.cell)}看到的${mention(part.fact.cells, api, bag)}共 ${part.fact.cells.length} 格，只有 ${part.fact.value} 颗雷，所以其中至少有 1 个空格。`);
      }
      lines.push(`因为${parts.map(part => api.clue(part.source.clue.cell)).join('、')}看到的范围都在${api.clue(whole.source.clue.cell)}看到的范围内，${api.clue(whole.source.clue.cell)}唯一的空格必须落在每一条线索都看得到的共同部分${mention(common, api, bag)}里；所以共同部分以外的格子 ${mention(outside, api, bag)} 都必须是雷。`);
    } else {
      lines.push(`${api.clue(whole.source.clue.cell)}看到的${mention(wholeCells, api, bag)}共 ${wholeCells.length} 格，恰有 ${wholeCount} 颗雷，也就是其中只有 1 颗雷。`);
      for (const part of parts) {
        lines.push(`${api.clue(part.source.clue.cell)}看到的${mention(part.fact.cells, api, bag)}共 ${part.fact.cells.length} 格，恰有 ${part.fact.value} 颗雷，所以其中至少有 1 颗雷。`);
      }
      lines.push(`因为${parts.map(part => api.clue(part.source.clue.cell)).join('、')}看到的范围都在${api.clue(whole.source.clue.cell)}看到的范围内，${api.clue(whole.source.clue.cell)}唯一的那颗雷必须落在每一条线索都看得到的共同部分${mention(common, api, bag)}里；所以共同部分以外的格子 ${mention(outside, api, bag)} 都必须是空。`);
    }
    if (common.length === 1) {
      lines.push(`共同部分只有一格，因此${api.cell(common[0])}必为${val === MINE ? '雷' : '空'}。`);
    }
    lines.push(conclusions.map(item =>
      `${api.cell(item.cell)}必为${item.val === MINE ? '雷' : '空'}`).join('；') + '。');
    return { title, text: lines.join('<br>') };
  }

  function factKey(ref) {
    return `${ref?.kind || 'prop'}:${ref?.scope}:${ref?.id}`;
  }

  function validateMixedTrace(proof, trace, compiled) {
    if (!compiled.domino || !trace || trace.version !== 2 || trace.scope !== 'root' ||
        trace.status !== 'proved' || !trace.finish || trace.finish.type !== 'goal' ||
        (trace.imports || []).length || (trace.assumptions || []).length ||
        !trace.target || trace.target.cell !== proof.target.cell ||
        trace.target.value !== proof.target.value ||
        !Array.isArray(trace.steps) || !trace.steps.length) {
      fail('完整重放 trace 不是根作用域直接目标证明');
    }
    const n = proof.N * proof.N;
    if (!validState(trace.before, n) || !sameCells(Array.from(trace.before), Array.from(proof.facts)) ||
        !sameCells(Array.from(trace.after), Array.from(trace.steps.at(-1).after))) {
      fail('完整 trace 的初始或最终盘面与证明不符');
    }
    const chain = Certificate.directGoalSteps(trace, proof.target);
    if (chain.length !== trace.steps.length ||
        chain.some((entry, i) => entry.index !== trace.steps[i].index)) {
      fail('存在未进入目标依赖链的隐含步骤，不能只按算子名筛选审核');
    }
    let state = Array.from(trace.before);
    const steps = [];
    for (const entry of trace.steps) {
      if (!entry || entry.scope !== 'root' || entry.version !== 2 ||
          !sameCells(Array.from(entry.before), state) || entry.step?.scope !== undefined ||
          !Array.isArray(entry.children) || entry.children.length) {
        fail('步骤作用域、分支或顺序盘面不符');
      }
      const before = state.slice();
      const step = entry.step;
      if (step?.kind === 'operator' && step.op === LOCAL_OP) {
        const expectedAfter = before.slice();
        const item = validateSourceStep(entry, compiled, before, expectedAfter);
        if (!sameCells(Array.from(entry.after), expectedAfter))
          fail('源步骤后盘面发生了未声明改动');
        steps.push(item);
        state = expectedAfter;
        continue;
      }
      if (step?.kind === 'operator' && step.op === CONTACT_OP) {
        const prop = step.claims?.[0]?.prop;
        if (!Array.isArray(step.premises) || step.premises.length ||
            !Array.isArray(step.claims) || step.claims.length !== 1 ||
            !prop || prop.theory !== 'count' || !prop.body ||
            prop.body.side !== 'max' || prop.body.value !== 1 ||
            !Array.isArray(entry.facts) || entry.facts.length !== 1 ||
            !sameCells(Array.from(entry.after), before)) {
          fail('已知雷接触步骤结构或状态不符');
        }
        const item = {
          kind: 'contact', entry, step, claim: step.claims[0],
          claimId: step.claims[0].id,
          fact: { cells: prop.body.cells.slice(), side: prop.body.side, value: prop.body.value },
        };
        steps.push(item);
        state = before;
        continue;
      }
      if (step?.kind === 'operator' && step.op === COVER_OP) {
        const prop = step.claims?.[0]?.prop;
        if (!Array.isArray(step.premises) || !step.premises.length ||
            !Array.isArray(step.claims) || step.claims.length !== 1 ||
            !prop || prop.theory !== 'bool' || !prop.body ||
            !Number.isInteger(prop.body.cell) || prop.body.val !== SAFE ||
            before[prop.body.cell] !== UNK ||
            !Array.isArray(entry.facts) || entry.facts.length !== 1) {
          fail('搭档覆盖步骤结构或状态不符');
        }
        const expected = before.slice();
        expected[prop.body.cell] = SAFE;
        if (!sameCells(Array.from(entry.after), expected))
          fail('搭档覆盖步骤的盘面状态不符');
        steps.push({
          kind: 'cover', entry, step, claim: step.claims[0],
          conclusions: [{ cell: prop.body.cell, val: SAFE }],
        });
        state = expected;
        continue;
      }
      if ((step?.kind === 'operator' && step.op === FILL_OP) ||
          (step?.kind === 'derive' && step.rule?.type === 'count-fill')) {
        let assignments = [];
        if (step.kind === 'operator') {
          if (!Array.isArray(step.children) || step.children.length ||
              !step.args || typeof step.args !== 'object' || Object.keys(step.args).length ||
              !Array.isArray(step.premises) || !step.premises.length ||
              !Array.isArray(step.claims) || !step.claims.length ||
              !Array.isArray(entry.facts) || entry.facts.length !== step.claims.length) {
            fail('count.fill 步骤结构不符');
          }
          assignments = step.claims.map(claim => {
            const prop = claim?.prop;
            if (!prop || prop.theory !== 'bool' || !prop.body ||
                !Number.isInteger(prop.body.cell) || ![SAFE, MINE].includes(prop.body.val))
              fail('count.fill 步骤缺少有效格结论');
            return { cell: prop.body.cell, val: prop.body.val };
          });
        } else {
          if (!step.rule.from || !Array.isArray(step.conclusions) || !step.conclusions.length ||
              (Array.isArray(step.claims) && step.claims.length)) {
            fail('count-fill 步骤结构不符');
          }
          assignments = step.conclusions.map(item => {
            if (!item || !Number.isInteger(item.cell) || ![SAFE, MINE].includes(item.val))
              fail('count-fill 步骤缺少有效格结论');
            return { cell: item.cell, val: item.val };
          });
        }
        const seen = new Set();
        for (const item of assignments) {
          if (seen.has(item.cell) || before[item.cell] !== UNK)
            fail('count-fill 步骤改写了已有格或重复结论');
          seen.add(item.cell);
        }
        const expected = before.slice();
        for (const item of assignments) expected[item.cell] = item.val;
        if (!sameCells(Array.from(entry.after), expected))
          fail('count-fill 步骤的盘面状态不符');
        steps.push({ kind: 'fill', entry, step, assignments });
        state = expected;
        continue;
      }
      fail('图卡不支持未审核的步骤算子：' + String(step?.op || step?.rule?.type || step?.kind));
    }
    if (!sameCells(state, Array.from(trace.after)) ||
        state[proof.target.cell] !== proof.target.value) {
      fail('完整 trace 的最终盘面没有推出目标结论');
    }
    return { steps, mixedD: true };
  }

  // Partition the complete mixedD count/source/cover group geometry into
  // disjoint atoms. Only multi-cell atoms receive fixed colors; single cells
  // stay letters and three-cell cases naturally use A/B/C without hard fills.
  function buildMixedMetal(model, contactAnalyses, coverAnalyses, targetCell) {
    const groups = [];
    const add = cells => {
      if (!Array.isArray(cells)) return;
      const unique = sorted(new Set(cells));
      if (unique.length > 1) groups.push(unique);
    };
    for (const item of model.steps) {
      if (item.kind === 'source' || item.kind === 'contact') add(item.fact.cells);
      if (item.kind === 'fill') {
        for (const premise of Array.isArray(item.entry.premises) ? item.entry.premises : []) {
          const body = premise?.prop?.theory === 'count' ? premise.prop.body : premise?.fact;
          if (body && Array.isArray(body.cells)) add(body.cells);
        }
      }
      if (item.kind === 'cover') {
        const analysis = coverAnalyses.get(item);
        if (analysis) for (const source of analysis.sources || []) {
          add(source.cells);
          add(source.countCells);
        }
      }
    }
    const unique = new Map();
    for (const group of groups) unique.set(group.join(','), group);
    const groupList = [...unique.values()].sort((a, b) =>
      a.join(',') < b.join(',') ? -1 : a.join(',') > b.join(',') ? 1 : 0);
    const allCells = sorted(new Set(groupList.flat()));
    const signatures = new Map();
    for (const cell of allCells) {
      const signature = groupList.map(group => group.includes(cell) ? '1' : '0').join('');
      if (!signatures.has(signature)) signatures.set(signature, []);
      signatures.get(signature).push(cell);
    }
    const atoms = [...signatures.entries()].filter(([, cells]) => cells.length > 1)
      .sort((a, b) => {
        const ones = key => key.split('').filter(c => c === '1').length;
        return ones(b[0]) - ones(a[0]) || (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0);
      });
    if (atoms.length > PALETTE.length) fail('混合D图卡色区超过现有配色上限');
    const colorOf = new Map();
    atoms.forEach(([, cells], index) => {
      const color = PALETTE[index];
      for (const cell of cells) colorOf.set(cell, color);
    });
    function split(cells) {
      const list = sorted(new Set(cells));
      const parts = new Map();
      for (const cell of list) {
        const color = colorOf.get(cell);
        const key = color ? 'c:' + color : 's:' + cell;
        if (!parts.has(key)) parts.set(key, []);
        parts.get(key).push(cell);
      }
      return [...parts.entries()].map(([key, subset]) => ({
        key, subset, color: key.startsWith('c:') ? key.slice(2) : null,
      }));
    }
    function mention(cells, api, bag) {
      const parts = split(cells);
      if (Number.isInteger(targetCell)) {
        const index = parts.findIndex(part => part.subset.includes(targetCell));
        if (index > 0) parts.unshift(...parts.splice(index, 1));
      }
      return parts.map(({ key, subset, color }) => {
        if (key.startsWith('c:') && subset.length > 1) {
          const groupKey = subset.join(',');
          if (bag && !bag.has(groupKey)) bag.set(groupKey, { cells: subset.slice(), color });
          return api.group(subset);
        }
        return subset.map(cell => api.letter(cell)).join('、');
      }).join('、');
    }
    function reserve(cells, bag) {
      for (const { key, subset, color } of split(cells)) {
        if (key.startsWith('c:') && subset.length > 1) {
          const groupKey = subset.join(',');
          if (!bag.has(groupKey)) bag.set(groupKey, { cells: subset.slice(), color });
        }
      }
    }
    return { groups: groupList, colorOf, mention, reserve };
  }

  function mixedCountPhrase(cells, side, value, api, geo, bag) {
    const group = geo.mention(cells, api, bag);
    const length = cells.length;
    if (side === 'exact') {
      if (value === 0) return length === 1 ? `${group}为空` : `${group}均为空`;
      if (value === length) return length === 1 ? `${group}有雷` : `${group}全为雷`;
      return `${group}中恰有 ${value} 颗雷`;
    }
    if (side === 'max') {
      if (value === 0) return length === 1 ? `${group}为空` : `${group}均为空`;
      return `${group}中至多有 ${value} 颗雷`;
    }
    if (side === 'min') {
      if (value === length) return length === 1 ? `${group}有雷` : `${group}全为雷`;
      return `${group}中至少有 ${value} 颗雷`;
    }
    return group;
  }

  function mixedSourceContent(api, item, geo, bag) {
    const clue = item.clue;
    const derived = item.derived;
    const fact = item.fact;
    const phrase = mixedCountPhrase(fact.cells, 'exact', fact.value, api, geo, bag);
    const known = sorted(derived.knownMines);
    const lines = [];
    lines.push(`${api.clue(clue.cell)}按${Local.ruleLabel(clue.rule)}计数（${Local.ruleDescription(clue.rule)}），盘面显示读数为 ${clue.value}。`);
    lines.push(known.length
      ? `它的读取范围里已有 ${known.length} 颗盘面已知雷：${geo.mention(known, api, bag)}。`
      : '它的读取范围里目前没有盘面已知雷。');
    lines.push(`扣去读取范围里的已知雷后，当前未知格是 ${geo.mention(derived.cells, api, bag)}；所以 ${phrase}。`);
    return { title: phrase, text: lines.join('<br>') };
  }

  function contactContent(api, analysis, geo, bag) {
    const group = geo.mention(analysis.cells, api, bag);
    const A = api.letter(analysis.endpoint);
    const B = api.letter(analysis.other);
    const M = api.letter(analysis.mine);
    return {
      title: `${group}中至多有 1 颗雷`,
      text: [
        '[D] 每颗雷上下左右恰好挨着一颗雷，这颗相邻雷就是它的搭档。',
        `已知${M}是雷。${A}挨着已知雷${M}，${A}、${B}不能同时是雷，否则${A}会挨着两颗雷。所以${group}中至多有 1 颗雷。`,
      ],
    };
  }

  function coverContent(api, analysis, factOrigins, geo, bag) {
    const target = api.letter(analysis.target);
    const partners = analysis.partners.map(cell => api.letter(cell));
    const lines = ['[D] 每颗雷上下左右恰好挨着一颗雷，这颗相邻雷就是它的搭档。'];
    for (const source of analysis.sources) {
      const group = geo.mention(source.cells, api, bag);
      const origin = factOrigins.get(factKey(source.ref));
      if (origin?.kind === 'clue') {
        if (source.side === 'exact') {
          const countCells = geo.mention(source.countCells, api, bag);
          const atMost = source.remaining === 0
            ? (source.cells.length === 1 ? `${group}为空` : `${group}均为空`)
            : `${group}中至多有 ${source.remaining} 颗雷`;
          lines.push(`由${api.clue(origin.clue.cell)}（${Local.ruleLabel(origin.clue.rule)}），${countCells}中恰有 ${source.value} 颗雷，所以${atMost}。`);
        } else {
          lines.push(`由${api.clue(origin.clue.cell)}（${Local.ruleLabel(origin.clue.rule)}），${group}中至多有 ${source.remaining} 颗雷。`);
        }
      } else if (origin?.kind === 'contact') {
        const ca = origin.analysis;
        const M = api.letter(ca.mine);
        const A = api.letter(ca.endpoint);
        const B = api.letter(ca.other);
        lines.push(`已知${M}是雷，${A}挨着已知雷${M}，${A}、${B}不能同时是雷，否则${A}会挨着两颗雷，所以${group}中至多有 1 颗雷。`);
      } else {
        lines.push(`由第 ${origin?.number ?? '前'} 步，${group}中至多有 ${source.remaining} 颗雷。`);
      }
    }
    lines.push(`${target}上下左右仍未定的邻格只有${partners.join('、')}` +
      `${analysis.orth.some(cell => analysis.before[cell] === SAFE) ? '；其他上下左右邻格已知为空' : ''}。` +
      `这些就是全部可能与${target}配成雷对的格。`);
    for (const partner of analysis.partners) {
      const cover = analysis.sources.find(source =>
        Array.isArray(source.covers) && source.covers.includes(partner)) ||
        analysis.sources.find(source =>
          source.cells.includes(analysis.target) && source.cells.includes(partner));
      if (!cover) fail('搭档候选缺少至多一雷组来源');
      const group = geo.mention(cover.cells, api, bag);
      lines.push(`候选${api.letter(partner)}与${target}同在${group}这个至多一颗雷的组里，因此候选${api.letter(partner)}不能与${target}同时是雷。`);
    }
    lines.push(`每颗雷都必须有一个上下左右相邻的雷搭档；${target}的所有可能搭档都不能与它同时是雷，所以${target}为空。`);
    return { title: `${target}为空`, text: lines };
  }

  function mixedFillContent(api, item, factBody, origin, before, initialFacts, cellProvenStep, geo, bag) {
    const assignments = item.assignments;
    const title = assignments.length === 1
      ? `${api.letter(assignments[0].cell)}${assignments[0].val === MINE ? '是雷' : '为空'}`
      : assignments.map(item =>
        `${api.letter(item.cell)}${item.val === MINE ? '是雷' : '为空'}`).join('、');
    if (!factBody) return { title, text: [`所以 ${title}。`] };
    const clauses = [];
    const conditions = factBody.cells.filter(cell => before[cell] !== UNK);
    const conditionTexts = conditions.map(cell => {
      const val = before[cell];
      const name = api.letter(cell);
      const outcome = val === MINE ? '是雷' : '为空';
      if (initialFacts[cell] === val) return `盘面已知${name}${outcome}`;
      if (cellProvenStep.has(cell)) return `由第 ${cellProvenStep.get(cell)} 步，${name}${outcome}`;
      return `${name}${outcome}`;
    });
    if (conditionTexts.length) clauses.push(conditionTexts.join('；'));
    const group = geo.mention(factBody.cells, api, bag);
    let sourceClause;
    if (origin?.kind === 'clue') {
      const relation = factBody.side === 'exact' ? `恰有 ${factBody.value} 颗雷`
        : factBody.side === 'max' ? `至多有 ${factBody.value} 颗雷`
          : `至少有 ${factBody.value} 颗雷`;
      sourceClause = `${api.clue(origin.clue.cell)} 在 ${group} 中${relation}`;
    } else {
      const sourceName = origin?.number ? `第 ${origin.number} 步` : '前面的结论';
      const relation = factBody.side === 'exact' ? `恰有 ${factBody.value} 颗雷`
        : factBody.side === 'max' ? `至多有 ${factBody.value} 颗雷`
          : `至少有 ${factBody.value} 颗雷`;
      sourceClause = `${sourceName}在 ${group} 中${relation}`;
    }
    const knownMines = conditions.filter(cell => before[cell] === MINE).length;
    const unknownCells = factBody.cells.filter(cell => before[cell] === UNK);
    let reason;
    if (factBody.side === 'exact') {
      const need = factBody.value - knownMines;
      if (unknownCells.length === 1 && need === 1) {
        reason = `这一颗雷只能在 ${api.letter(unknownCells[0])}`;
      } else if (need === 0) {
        reason = unknownCells.length === 1
          ? `${api.letter(unknownCells[0])}为空`
          : `${geo.mention(unknownCells, api, bag)}均为空`;
      } else if (need === unknownCells.length) {
        reason = unknownCells.length === 1
          ? `${api.letter(unknownCells[0])}是雷`
          : `${geo.mention(unknownCells, api, bag)}全是雷`;
      } else {
        reason = assignments.map(item =>
          `${api.letter(item.cell)}${item.val === MINE ? '是雷' : '为空'}`).join('、');
      }
    } else {
      reason = assignments.map(item =>
        `${api.letter(item.cell)}${item.val === MINE ? '是雷' : '为空'}`).join('、');
    }
    clauses.push(`${sourceClause}，${reason}，所以 ${title}`);
    return { title, text: [clauses.join('；') + '。'] };
  }

  function renderMixedDChain(proof, compiled, model) {
    const writer = View.createProofWriter({ N: proof.N, clues: compiled.clues, target: proof.target });
    const cards = [];
    const shownFacts = new Map();
    const factOrigins = new Map();
    const initialFacts = Array.from(proof.facts || []);
    const cellProvenStep = new Map();
    const contactAnalyses = new Map();
    const coverAnalyses = new Map();
    for (const item of model.steps) {
      if (item.kind === 'contact') {
        if (!DominoContactView || typeof DominoContactView.card !== 'function')
          fail('缺少公共 [D] 已知雷接触图卡接口');
        const built = DominoContactView.card(proof, item.entry, { number: 0 });
        if (!built?.analysis) fail('公共 [D] 已知雷接触图卡未返回检查结果');
        contactAnalyses.set(item, built.analysis);
      }
      if (item.kind === 'cover') {
        if (!DominoPartnerCoverView || typeof DominoPartnerCoverView.inspect !== 'function')
          fail('缺少公共 [D] 搭档覆盖图卡接口');
        const analysis = DominoPartnerCoverView.inspect(proof, item.entry);
        if (!analysis) fail('公共 [D] 搭档覆盖检查未通过');
        coverAnalyses.set(item, analysis);
      }
    }
    const geo = buildMixedMetal(model, contactAnalyses, coverAnalyses, proof.target.cell);
    let number = 1;
    const visualBefore = entry => {
      const before = Array.from(entry.before);
      for (const [cell, val] of shownFacts)
        if (before[cell] === UNK) before[cell] = val;
      return before;
    };
    const finishCard = (card, css) => {
      card.title = String(card.title).replace(/绿框\s*/g, '');
      card.text = String(card.text).replace(/绿框\s*/g, '');
      card.scope = 'root';
      card.role = 'derive';
      cards.push(card);
      return card;
    };
    for (const item of model.steps) {
      if (item.kind === 'source') {
        const bag = new Map();
        geo.reserve(item.fact.cells, bag);
        geo.reserve(item.derived.knownMines, bag);
        geo.reserve(item.derived.cells, bag);
        const conclusions = item.fact.value === 0 || item.fact.value === item.fact.cells.length
          ? item.fact.cells.map(cell => ({ cell, val: item.fact.value === 0 ? SAFE : MINE }))
          : [];
        const card = finishCard(writer.card({
          number: number++,
          before: visualBefore(item.entry),
          conclusions,
          reserved: [...bag.values()],
          css: 'pcount-card plocal-clue-source',
          describe: api => mixedSourceContent(api, item, geo, bag),
        }));
        for (const claim of conclusions) {
          shownFacts.set(claim.cell, claim.val);
          cellProvenStep.set(claim.cell, card.number);
        }
        factOrigins.set(factKey({ kind: 'prop', scope: item.entry.scope, id: item.claimId }), {
          kind: 'clue', clue: item.clue, fact: item.fact, number: card.number,
        });
        continue;
      }
      if (item.kind === 'contact') {
        const analysis = contactAnalyses.get(item);
        const bag = new Map();
        geo.reserve(analysis.cells, bag);
        geo.reserve([analysis.mine, analysis.endpoint, analysis.other], bag);
        const card = finishCard(writer.card({
          number: number++,
          before: visualBefore(item.entry),
          conclusions: [],
          reserved: [...bag.values()],
          css: 'punified-card pd-domino-known-mine-contact plocal-mixed-d',
          describe: api => contactContent(api, analysis, geo, bag),
        }));
        factOrigins.set(factKey({ kind: 'prop', scope: item.entry.scope, id: item.claimId }), {
          kind: 'contact', analysis, fact: item.fact, number: card.number,
        });
        continue;
      }
      if (item.kind === 'cover') {
        const analysis = coverAnalyses.get(item);
        const bag = new Map();
        geo.reserve(analysis.sources.flatMap(source => source.cells), bag);
        geo.reserve(analysis.sources.flatMap(source => source.countCells), bag);
        geo.reserve(analysis.partners, bag);
        geo.reserve([analysis.target], bag);
        for (const source of analysis.sources) {
          const origin = factOrigins.get(factKey(source.ref));
          if (origin?.kind === 'contact') {
            geo.reserve(origin.analysis.cells, bag);
            geo.reserve([origin.analysis.mine, origin.analysis.endpoint, origin.analysis.other], bag);
          }
        }
        const card = finishCard(writer.card({
          number: number++,
          before: visualBefore(item.entry),
          conclusions: analysis.conclusions.map(conclusion => ({ ...conclusion })),
          reserved: [...bag.values()],
          css: 'punified-card pd-domino-partner-cover plocal-mixed-d',
          describe: api => coverContent(api, analysis, factOrigins, geo, bag),
        }));
        for (const conclusion of analysis.conclusions)
          cellProvenStep.set(conclusion.cell, card.number);
        factOrigins.set(factKey({ kind: 'prop', scope: item.entry.scope, id: item.claim.id }), {
          kind: 'cover', analysis, conclusions: analysis.conclusions, number: card.number,
        });
        continue;
      }
      if (item.kind === 'fill') {
        let factBody = null, sourceRef = null;
        for (const premise of Array.isArray(item.entry.premises) ? item.entry.premises : []) {
          const body = premise?.prop?.theory === 'count' ? premise.prop.body
            : premise?.fact && Array.isArray(premise.fact.cells) ? premise.fact : null;
          if (body && Array.isArray(body.cells) &&
              ['exact', 'min', 'max'].includes(body.side) && Number.isInteger(body.value)) {
            factBody = { cells: body.cells.slice().sort((a, b) => a - b), side: body.side, value: body.value };
            sourceRef = premise.ref || null;
            break;
          }
        }
        if (!factBody && item.step.kind === 'derive' && item.step.rule?.from)
          sourceRef = item.step.rule.from;
        const origin = sourceRef ? factOrigins.get(factKey(sourceRef)) : null;
        const before = Array.from(item.entry.before);
        const bag = new Map();
        if (factBody) geo.reserve(factBody.cells, bag);
        geo.reserve(item.assignments.map(assignment => assignment.cell), bag);
        const card = finishCard(writer.card({
          number: number++,
          before: visualBefore(item.entry),
          conclusions: item.assignments.map(assignment => ({ ...assignment })),
          reserved: [...bag.values()],
          css: 'punified-card pcount-card plocal-count-fill',
          describe: api => mixedFillContent(api, item, factBody, origin, before, initialFacts, cellProvenStep, geo, bag),
        }));
        for (const assignment of item.assignments)
          cellProvenStep.set(assignment.cell, card.number);
        continue;
      }
      fail('图卡遇到未支持的混合步骤：' + String(item.kind));
    }
    const html = writer.html(proof, cards);
    const text = writer.text(cards);
    if (!html || !text || /undefined|NaN|\u0001|\u0002/.test(html + text))
      fail('图卡输出不完整或含占位符');
    const colors = new Map();
    for (const card of cards) for (const [cell, color] of card.opts.regionColors) colors.set(cell, color);
    return { writer, cards, model, html, text, colors };
  }

  function validateProofShape(proof) {
    if (!proof || proof.version !== 2 || proof.mode !== 'direct')
      fail('只接受 v2 direct 逐线索局部规则证明');
    if (proof.target?.value !== MINE && proof.target?.value !== SAFE)
      fail('证明目标无效');
    return true;
  }

  function renderChain(proof, input) {
    if (!Local || typeof Local.isLocalProof !== 'function' || !Local.isLocalProof(proof))
      return null;
    if (!ChainView || typeof ChainView.validateClaimsContainers !== 'function')
      fail('公共 claims 检查接口不可用');
    ChainView.validateClaimsContainers(proof, { directChain: true });
    validateProofShape(proof);
    if (!Certificate || typeof Certificate.verifyProof !== 'function' ||
        typeof Certificate.directGoalSteps !== 'function' || !Composition ||
        typeof Composition.uniqueIntersection !== 'function' ||
        !View || typeof View.createProofWriter !== 'function')
      fail('公共证书/重放/ProofWriter 接口不可用');
    let compiled;
    try {
      compiled = Local.compileLocalProofMetadata(proof);
    } catch (error) {
      fail(error.message || String(error));
    }
    let checked;
    try {
      checked = Certificate.verifyProof(proof);
    } catch (error) {
      fail('公共 Certificate.verifyProof 异常：' + (error.message || String(error)));
    }
    if (!checked || !checked.ok || !checked.trace)
      fail('公共 Certificate.verifyProof 未通过：' + ((checked?.errors || ['缺少 trace']).join('；')));
    if (input !== undefined) compileInputBinding(proof, input);
    let model;
    if (compiled.domino === true) {
      model = validateMixedTrace(proof, checked.trace, compiled);
      return renderMixedDChain(proof, compiled, model);
    }
    model = validateTrace(proof, checked.trace, compiled);
    const writer = View.createProofWriter({ N: proof.N, clues: compiled.clues, target: proof.target });
    const meta = makeMetal(compiled, proof.target.cell);
    const cards = [];
    const shownFacts = new Map();
    let number = 1;
    for (const item of model.steps) {
      const bag = new Map();
      const reserve = cells => meta.reserve(cells, bag);
      if (item.kind === 'source') {
        reserve(item.derived.knownMines);
        reserve(item.derived.cells);
      } else {
        for (const premise of item.premises) reserve(premise.fact.cells);
        reserve(item.common);
        for (let i = 0; i < item.premises.length; i++) {
          const others = item.premises.filter((_, j) => j !== i).flatMap(p => p.fact.cells);
          reserve(item.premises[i].fact.cells.filter(cell => !others.includes(cell)));
        }
        reserve(item.whole.fact.cells.filter(cell => !item.common.includes(cell)));
        for (const claim of item.claims) reserve([claim.cell]);
      }
      const describe = item.kind === 'source'
        ? api => {
          const built = sourceContent(api, item, meta.mention, bag);
          return built;
        }
        : api => uniqueContent(api, item, proof, compiled, meta.mention, bag);
      const conclusions = item.kind === 'unique'
        ? item.claims.map(claim => ({ cell: claim.cell, val: claim.val }))
        : item.fact.value === 0 || item.fact.value === item.fact.cells.length
          ? item.fact.cells.map(cell => ({ cell, val: item.fact.value === 0 ? SAFE : MINE }))
          : [];
      // A checked exact zero/full count is already a visible empty/mine
      // conclusion. Paint it now and retain it on later cards, without
      // publishing new certificate claims or changing the replay state.
      const before = Array.from(item.entry.before);
      for (const [cell, val] of shownFacts)
        if (before[cell] === UNK) before[cell] = val;
      const card = writer.card({
        number: number++,
        before,
        conclusions,
        reserved: [...bag.values()],
        css: item.kind === 'source'
          ? 'pcount-card plocal-clue-source'
          : 'punified-card px-unique-intersection plocal-unique-intersection',
        describe,
      });
      card.title = String(card.title).replace(/绿框\s*/g, '');
      card.text = String(card.text).replace(/绿框\s*/g, '');
      card.scope = 'root';
      card.role = 'derive';
      cards.push(card);
      for (const claim of conclusions) shownFacts.set(claim.cell, claim.val);
    }
    const html = writer.html(proof, cards);
    const text = writer.text(cards);
    if (!html || !text || /undefined|NaN|\u0001|\u0002/.test(html + text))
      fail('图卡输出不完整或含占位符');
    const colors = new Map();
    for (const card of cards) for (const [cell, color] of card.opts.regionColors) colors.set(cell, color);
    return { writer, cards, model, html, text, colors };
  }

  function render(proof, input) {
    return renderChain(proof, input);
  }
  function html(proof, input) {
    const out = renderChain(proof, input);
    return out ? out.html : null;
  }
  function text(proof, input) {
    const out = renderChain(proof, input);
    return out ? out.text : null;
  }
  function handles(proof) {
    return !!(Local && typeof Local.isLocalProof === 'function' && Local.isLocalProof(proof));
  }

  return Object.freeze({ handles, render, renderChain, html, text });
});
