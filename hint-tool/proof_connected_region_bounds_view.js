/* Complete, independently replayed [S] region-bound cards.
 * This adapter owns no mathematical operator or search. Source readers remain
 * behind the public Certificate reader checks; only total and physical-space
 * sources have reader-facing explanations here. Numeric clues are not read.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_core.js'), require('./proof_view.js'),
      require('./proof_certificate.js'), require('./proof_snake_block_count.js'));
  else root.HintProofConnectedRegionBoundsView = factory(root.HintProofCore,
    root.HintProofView, root.HintProofCertificate, root.HintProofSnakeBlockCount);
})(typeof self !== 'undefined' ? self : this, function (Core, View, Certificate, Block) {
  'use strict';

  const OP = 'count.conn-separator', BLOCK = 'count.snake-block-max3';
  const OPS = new Set(['count.source', BLOCK, 'count.sum', 'count.remainder', OP, 'count.fill']);
  const fail = message => { throw new Error('[S] 两片雷数图卡：' + message); };
  const plain = value => value !== null &&
    Object.prototype.toString.call(value) === '[object Object]';
  const sorted = cells => [...cells].sort((a, b) => a - b);
  const key = ref => JSON.stringify([ref.kind || 'prop', ref.scope, ref.id]);
  const strip = text => String(text).replace(/<[^>]*>/g, '');
  const BANNED = /名额|容量|份雷|联立|枚举|反证|分类|假设|undefined|NaN|[≤≥⌊⌋]|\u0001|\u0002/;
  const COLORS = ['blue', 'orange', 'violet', 'mint', 'rose', 'gold', 'indigo', 'lime'];
  const paint = groups => groups.map((cells, i) =>
    ({ cells: cells.slice(), color: COLORS[i % COLORS.length] }));

  // Preserve field presence, array order and every replay field. In particular,
  // an extra safe/mine assignment after the last step is never normalized away.
  function same(a, b) {
    if (a === b) return true;
    if (a === null || b === null || typeof a !== 'object' || typeof b !== 'object')
      return false;
    if (Array.isArray(a) || Array.isArray(b)) {
      if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
    } else if (!plain(a) || !plain(b)) return false;
    const ak = Reflect.ownKeys(a), bk = Reflect.ownKeys(b);
    return ak.length === bk.length && ak.every(k =>
      Object.prototype.hasOwnProperty.call(b, k) && same(a[k], b[k]));
  }

  function replay(proof, supplied) {
    if (!Certificate?.verifyProof) fail('公共 Certificate.verifyProof 不可用');
    const checked = Certificate.verifyProof(structuredClone(proof));
    if (!checked.ok || !checked.trace) fail('公共 Certificate.verifyProof 失败：' +
      (checked.errors || []).join('；'));
    const trace = checked.trace;
    if (!same(supplied, trace)) fail('supplied trace 与公共重放的完整 trace 不一致');
    return trace;
  }

  function context(proof, trace) {
    if (proof.version !== 2 || proof.mode !== 'direct' || proof.snake !== true ||
        proof.root?.direct !== true || proof.root.scope !== 'root' ||
        !Number.isInteger(proof.N) || !Core.validRows(proof.N, proof.rows) ||
        !Core.validTarget(proof.target, proof.N * proof.N) || proof.target.value !== 1)
      fail('只解释 [S] 根作用域的 v2 直接目标雷证明');
    // Keep the source reader guard. An unread clue or another numeric/rule mode
    // cannot silently become a premise merely because it is visible on board.
    for (const name of ['conn', 'multi', 'liar', 'wall', 'cancellation', 'cross',
      'p', 'e', 'balance', 'domino', 'outside', 'quad', 'triple'])
      if (proof[name] === true) fail('本 View 不解释其他读数或规则：' + name);
    if (!Array.isArray(proof.clues) || proof.clues.length ||
        !Number.isInteger(proof.total)) fail('只解释已授权总雷数与 [S]，不读取数字线索');
    if (trace.scope !== 'root' || trace.status !== 'proved' ||
        trace.finish?.type !== 'goal' || trace.imports.length ||
        trace.assumptions.length || trace.children?.length ||
        trace.steps.some(entry => entry.children.length))
      fail('完整链不得含导入、假设或子证明');
    const initial = Array.from(Core.parseRows(proof.N, proof.rows));
    if (!same(trace.before, initial) || !same(trace.assumed, initial))
      fail('重放起点与 rows 不一致');
    const unknown = initial.flatMap((value, cell) => value === -1 ? [cell] : []);
    const flags = initial.filter(value => value === 1).length;
    const indices = trace.steps.map((_, i) => i);
    if (!same(Certificate.directGoalSteps(trace, proof.target).map(entry => entry.index), indices))
      fail('完整链含有未进入目标证明的多余步骤');
    return { N: proof.N, n: initial.length, initial, unknown, flags,
      total: proof.total, residual: proof.total - flags, target: proof.target.cell };
  }

  function count(prop, ctx) {
    const b = prop?.body;
    if (prop?.theory !== 'count' || !plain(b) || !Array.isArray(b.cells) ||
        !b.cells.length || !same(b.cells, sorted(new Set(b.cells))) ||
        b.cells.some(c => !Number.isInteger(c) || c < 0 || c >= ctx.n) ||
        !['min', 'max', 'exact'].includes(b.side) ||
        !Number.isInteger(b.value) || b.value < 0 || b.value > b.cells.length)
      fail('计数事实格式无效');
    return b;
  }

  function neighbors(N, cell) {
    const r = Math.floor(cell / N), c = cell % N;
    return [r ? cell - N : null, r + 1 < N ? cell + N : null,
      c ? cell - 1 : null, c + 1 < N ? cell + 1 : null]
      .filter(value => value !== null);
  }

  function bridge(ctx, left, right) {
    // Reconstruct the four-neighbour pieces from known-safe cells. The target
    // stays unknown here: this is geometry, not an assumed cell assignment.
    const active = ctx.initial.flatMap((value, cell) => value !== 0 ? [cell] : []);
    for (const other of neighbors(ctx.N, ctx.target)) {
      if (ctx.initial[other] === 0) continue;
      const seen = new Set([ctx.target]), queue = [ctx.target];
      for (let i = 0; i < queue.length; i++) {
        for (const next of neighbors(ctx.N, queue[i])) {
          if (queue[i] === ctx.target && next === other ||
              queue[i] === other && next === ctx.target ||
              ctx.initial[next] === 0 || seen.has(next)) continue;
          seen.add(next); queue.push(next);
        }
      }
      if (seen.has(other)) continue;
      const a = ctx.unknown.filter(c => seen.has(c));
      const b = ctx.unknown.filter(c => !seen.has(c));
      if (!(same(a, left.cells) && same(b, right.cells) ||
            same(a, right.cells) && same(b, left.cells))) continue;
      const far = new Set([other]), rest = [other];
      for (let i = 0; i < rest.length; i++)
        for (const next of neighbors(ctx.N, rest[i]))
          if (ctx.initial[next] !== 0 && !seen.has(next) && !far.has(next)) {
            far.add(next); rest.push(next);
          }
      if (seen.size + far.size !== active.length) continue;
      const crossing = active.flatMap(c => neighbors(ctx.N, c)
        .filter(d => c < d && ctx.initial[d] !== 0 && seen.has(c) !== seen.has(d))
        .map(d => [c, d]));
      if (crossing.length === 1) return { edge: [ctx.target, other], left, right };
    }
    fail('两条下界没有对应到两片之间唯一的四邻跨边');
  }

  function inspectReplay(proof, trace) {
    const ctx = context(proof, trace), records = [], facts = new Map();
    let total = null;
    for (const entry of trace.steps) {
      const step = entry.step, i = entry.index, op = step.op;
      if (step.kind !== 'operator' || !OPS.has(op))
        fail('不支持的完整链步骤：' + (op || step.kind));
      if (entry.scope !== 'root' || !same(entry.before,
          i ? trace.steps[i - 1].after : ctx.initial))
        fail('原子步骤时序或作用域不一致');
      if (step.claims.length !== 1 || entry.facts.length !== 1)
        fail('每个原子步骤必须恰好发表一条事实');
      const deps = step.premises.map(ref => {
        if (!['prop', 'bound'].includes(ref.kind || 'prop')) return null;
        const record = facts.get(key(ref));
        if (!record) fail('步骤引用了未呈现的前置事实');
        return record;
      });
      const record = { index: i, entry, op, deps, claim: step.claims[0] };
      if (op !== 'count.fill') record.body = count(record.claim.prop, ctx);
      const b = record.body;
      if (op !== 'count.fill' && !same(entry.before, entry.after))
        fail('计数中间事实不得提前改变盘面');
      if (op === 'count.source') {
        if (step.premises.length !== 1) fail('来源必须恰有一个授权读取');
        const ref = step.premises[0];
        let expected;
        if (ref.kind === 'total') {
          if (total || i !== 0) fail('授权总数必须只在完整链开头读取一次');
          expected = { cells: ctx.unknown, side: 'exact', value: ctx.residual };
          record.source = 'total'; total = record;
        } else if (ref.kind === 'capacity') {
          if (!Array.isArray(ref.cells) ||
              ref.cells.some(c => ctx.initial[c] !== -1))
            fail('剩余位置来源必须只包含当前未知格');
          expected = { cells: ref.cells, side: 'max', value: ref.cells.length };
          record.source = 'space';
        } else fail('未支持的来源读取：' + ref.kind);
        if (!same(b, expected) || !same(entry.premises[0].fact, expected))
          fail('来源与授权总数或实际未知格不一致');
      } else if (op === BLOCK) {
        const cells = Block.blockAt(ctx.N, step.args.top);
        if (step.premises.length || !cells ||
            cells.some(c => ctx.initial[c] !== -1) ||
            !same(b, { cells, side: 'max', value: 3 }))
          fail('方块卡只解释当前四个未知格的 2×2 至多三雷');
        record.source = 'block';
      } else if (op === 'count.sum') {
        if (!deps.length || deps.some(d => !d || d.body.side !== 'max') ||
            b.side !== 'max') fail('合计必须使用已证明的上界');
        const cells = deps.flatMap(d => d.body.cells);
        if (new Set(cells).size !== cells.length ||
            !same(b.cells, sorted(cells)) ||
            b.value !== deps.reduce((n, d) => n + d.body.value, 0))
          fail('合计格组必须不相交并完整覆盖结论');
      } else if (op === 'count.remainder') {
        if (deps.length !== 2 || deps[0] !== total || !deps[1] ||
            deps[1].body.side !== 'max' || b.side !== 'min' || b.value < 1 ||
            !['count.source', 'count.sum'].includes(deps[1].op))
          fail('每片下界必须由授权总数与另一片上界直接推出');
        const cap = deps[1].body;
        if (cap.cells.some(c => !ctx.unknown.includes(c)) ||
            !same(b.cells, ctx.unknown.filter(c => !cap.cells.includes(c))) ||
            b.value !== ctx.residual - cap.value)
          fail('两片计数未完整拆分全部未知格');
        record.cap = deps[1];
      } else if (op === OP) {
        if (i !== trace.steps.length - 2 || deps.length !== 2 ||
            deps.some(d => !d || d.op !== 'count.remainder') ||
            !same(b, { cells: [ctx.target], side: 'min', value: 1 }))
          fail('唯一跨边结论必须使用两片的正下界并紧接填格');
        record.bridge = bridge(ctx, deps[0].body, deps[1].body);
      } else {
        const prop = record.claim.prop;
        if (i !== trace.steps.length - 1 || deps.length !== 1 || deps[0]?.op !== OP ||
            !same(prop, { theory: 'bool', body: { cell: ctx.target, val: 1 } }))
          fail('完整链必须以跨边目标格是雷收尾');
        const after = entry.before.slice(); after[ctx.target] = 1;
        if (!same(after, entry.after)) fail('末步只能推出目标格是雷');
      }
      const fact = entry.facts[0];
      if (!same(fact.content, record.claim.prop) ||
          fact.id !== record.claim.id || fact.scope !== 'root')
        fail('原子声明与公开事实不一致');
      facts.set(key(fact), record);
      records.push(record);
    }
    if (!total || records.filter(r => r.op === OP).length !== 1 ||
        records.filter(r => r.op === 'count.remainder').length !== 2 ||
        records.at(-1).op !== 'count.fill' || !records.some(r => r.op === BLOCK))
      fail('不是受支持的完整两片雷数链');
    return { ctx, records, trace };
  }

  function inspect(proof, supplied) {
    return inspectReplay(proof, replay(proof, supplied));
  }

  function plan(records) {
    const groups = [], pending = [];
    const flush = type => {
      if (!pending.length) return;
      groups.push({ type, records: pending.splice(0) });
    };
    for (let i = 0; i < records.length; i++) {
      const record = records[i];
      pending.push(record);
      if (record.op === BLOCK && records[i + 1]?.op !== BLOCK) flush('blocks');
      else if (record.op === 'count.remainder') flush('range');
      else if (record.op === 'count.fill') flush('finish');
    }
    if (pending.length) fail('卡片分组留下了未解释步骤');
    return groups;
  }

  function capLeaves(record) {
    return record.op === 'count.sum'
      ? record.deps.flatMap(capLeaves) : [record];
  }

  const proofRef = number => `<button type="button" class="proof-ref" ` +
    `data-proof-ref="${number}" aria-label="跳转到结论 ${number}">结论 ${number}</button>`;

  function totalLine(api, ctx) {
    return ctx.flags
      ? `全盘共有 ${ctx.total} 颗雷；盘面已有 ${ctx.flags} 颗旗，` +
        `所以全部未知格中恰有 ${ctx.residual} 颗雷。`
      : `全盘共有 ${ctx.total} 颗雷；全部雷都在未定格中。`;
  }

  function render(proof, supplied, options = {}) {
    const claims = value => Array.isArray(value) && value.some(step => step?.op === BLOCK);
    if (!claims(proof?.root?.steps) &&
        !claims(supplied?.steps?.map(entry => entry.step))) return null;
    const analysis = inspect(proof, supplied), { ctx, records, trace } = analysis;
    const writer = options.writer || View.createProofWriter(proof);
    const groups = plan(records), numbers = new Map(), cards = [], items = [];
    const regionKey = cells => sorted(cells).join(',');
    const separator = records.find(r => r.op === OP);
    const regionColors = new Map(separator.deps.slice()
      .sort((a, b) => a.body.cells[0] - b.body.cells[0])
      .map((r, i) => [regionKey(r.body.cells), ['blue', 'orange'][i]]));
    let number = Number.isInteger(options.number) ? options.number : 1;
    for (const group of groups) {
      const cardNumber = number++, indices = group.records.map(r => r.index);
      for (const record of group.records) numbers.set(record.index, cardNumber);
      const first = group.records[0], last = group.records.at(-1);
      let reserved, describe, conclusions = [];
      if (group.type === 'blocks') {
        if (group.records.some(r => ![BLOCK, 'count.source'].includes(r.op)))
          fail('方块卡前含有尚未解释的合计步骤');
        const blocks = group.records.filter(r => r.op === BLOCK);
        const cells = sorted(blocks.flatMap(r => r.body.cells));
        if (new Set(cells).size !== cells.length) fail('同卡的 2×2 方块不能重叠');
        reserved = paint(blocks.map(r => r.body.cells));
        describe = api => {
          const lines = [];
          for (const record of group.records.filter(r => r.op === 'count.source')) {
            if (record.source === 'total') lines.push(totalLine(api, ctx));
            else lines.push(`余下的${api.group(record.body.cells)}只有 ${record.body.cells.length} 格，` +
              `即使全是雷也只有 ${record.body.value} 颗雷。`);
          }
          lines.push('按 [S]，雷必须上下左右连成一条不分叉、不闭合的路径；斜邻不相连。',
            `图中的${api.group(cells)}由 ${blocks.length} 个互不相交的 2×2 方块组成。` +
              '每块四格全是雷就会围成小闭环，不能成为蛇的一部分；所以每块至少有一个空格，至多三颗雷。',
            `逐块核对：${blocks.map(r => api.count(r.body)).join('；')}。`,
            `通用原因见${api.wiki('s-block-three', '任意 2×2 至多三颗雷')}。`);
          return { title: `${api.group(cells)}中${blocks.length === 1 ? '至少有' : '每个方块至少有'}一个空格`,
            text: lines };
        };
      } else if (group.type === 'range') {
        const range = last, cap = range.cap;
        const coveredCounts = new Set();
        const cover = r => {
          coveredCounts.add(r);
          if (r.op === 'count.sum') r.deps.forEach(cover);
        };
        cover(cap);
        if (group.records.slice(0, -1).some(r =>
          r.source !== 'total' && !coveredCounts.has(r)))
          fail('两片下界卡含有未解释的准备或合计步骤');
        const rangeColor = regionColors.get(regionKey(range.body.cells));
        if (!rangeColor) fail('两片下界卡没有对应最后连接的片区');
        const leafColors = COLORS.filter(color => color !== rangeColor);
        reserved = capLeaves(cap).map((r, i) => ({ cells: r.body.cells.slice(),
          color: regionColors.get(regionKey(r.body.cells)) || leafColors[i % leafColors.length] }));
        reserved.push({ cells: range.body.cells.slice(), color: rangeColor });
        describe = api => {
          const leaves = capLeaves(cap), blocks = leaves.filter(r => r.op === BLOCK);
          const lines = [];
          if (group.records.some(r => r.source === 'total')) lines.push(totalLine(api, ctx));
          const refs = [...new Set(blocks.map(r => numbers.get(r.index)))]
            .filter(n => n !== cardNumber);
          if (blocks.length) lines.push(
            (refs.length ? `由${refs.map(proofRef).join('、')}，` : '') +
            `${api.group(blocks.flatMap(r => r.body.cells))}中的 ${blocks.length} 个互不相交的 2×2 方块，` +
            '每块至少留一个空格。');
          for (const leaf of leaves.filter(r => r.source === 'space'))
            lines.push(`余下的${api.group(leaf.body.cells)}只有 ${leaf.body.cells.length} 格，` +
              `即使全是雷也只有 ${leaf.body.value} 颗雷。`);
          lines.push(`${api.group(cap.body.cells)}一共 ${cap.body.cells.length} 格` +
            (blocks.length ? `，其中至少有 ${blocks.length} 个空格` : '') +
            `，所以${api.count(cap.body)}。`,
            `${api.group(cap.body.cells)}放不下未知格中全部 ${ctx.residual} 颗雷；` +
            `所以其余的${api.group(range.body.cells)}有雷。`,
            `这一关系见${api.wiki('s-disjoint-region-bounds', '不相交方块与两片雷数')}。`);
          // The separator needs only a mine in each region. The replayed
          // remainder may prove a stronger lower bound; do not make the reader
          // calculate that unused number.
          return { title: `${api.group(range.body.cells)}有雷`, text: lines };
        };
      } else {
        const separator = group.records.find(r => r.op === OP);
        if (!separator || group.records.length !== 2) fail('跨边与填雷卡必须完整归属最后两步');
        const [left, right] = separator.deps;
        reserved = [left, right].map(r => ({ cells: r.body.cells.slice(),
          color: regionColors.get(regionKey(r.body.cells)) }));
        conclusions = [{ cell: ctx.target, val: 1 }];
        describe = api => ({
          title: `${api.letter(ctx.target)}是雷`,
          text: [
            `由${proofRef(numbers.get(left.index))}、${proofRef(numbers.get(right.index))}，` +
              `${api.group(left.body.cells)}和${api.group(right.body.cells)}各有雷。`,
            '按 [S]，两片中的雷必须沿上下左右相邻的格连在一起，斜邻不能连接。',
            `已知安全格把其余连接全部隔开，两片之间唯一共边的连接是` +
              `${api.blockedEdge(...separator.bridge.edge)}；图中只有这两格跨过蓝区与橙区的边界。`,
            `连接两片必须经过${api.letter(ctx.target)}，所以${api.letter(ctx.target)}是雷。`,
            `四邻分隔的通用说明见${api.wiki('s-four-neighbor-separator', '两片含雷时唯一跨边必经')}。`,
          ],
        });
      }
      const card = writer.card({ number: cardNumber, before: first.entry.before.slice(),
        reserved, conclusions, describe });
      card.before = first.entry.before.slice();
      card.scope = 'root'; card.role = 'derive'; card.recordIndices = indices;
      if (!same(card.after, last.entry.after) ||
          !same(card.before, trace.steps[indices[0]].before))
        fail('卡片盘面未对应首步 before 与末步 after');
      if (card.references.clues.length || BANNED.test(strip(card.title + card.text)) ||
          /[+−≤≥]|\d\s*-\s*\d/.test(strip(card.title + card.text)))
        fail('卡面读取了未授权线索或使用了不可读的长算式');
      if (group.type !== 'finish' && card.opts.newCells.size)
        fail('中间计数卡提前确定了格子');
      cards.push(card);
      items.push({ records: group.records, entries: group.records.map(r => r.entry),
        card, writer });
    }
    if (!same(cards.flatMap(c => c.recordIndices), records.map(r => r.index)))
      fail('recordIndices 必须按原时序覆盖全部原子步骤，每步恰一次');
    analysis.cardCount = cards.length;
    return { analysis, writer, cards, items,
      html: writer.html(proof, cards, options.assumedCells || []),
      text: writer.text(cards) };
  }

  return Object.freeze({ OP, handles: op => op === OP, inspect, analyze: inspect,
    inspectTrace: inspect, render,
    html: (proof, trace, options) => render(proof, trace, options)?.html ?? null,
    text: (proof, trace, options) => render(proof, trace, options)?.text ?? null });
});
