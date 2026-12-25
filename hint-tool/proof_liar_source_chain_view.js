/* Narrow, complete [L] source/count chains. No checker, search or enumeration.
 * The old L comparison View stays unchanged. Its public replay reader is reused
 * for all-operator traces; ordinary bound/derive envelopes use the Certificate.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_core.js'), require('./proof_view.js'),
      require('./proof_certificate.js'), require('./proof_liar_count_source.js'),
      require('./proof_liar_count_view.js'), require('./proof_composition.js'));
  else root.HintProofLiarSourceChainView = factory(root.HintProofCore, root.HintProofView,
    root.HintProofCertificate, root.HintProofLiarCountSource,
    root.HintProofLiarCountView, root.HintProofComposition);
})(typeof self !== 'undefined' ? self : this, function (Core, Writer, Certificate, Source, OldView, Composition) {
  'use strict';
  const OP = 'l.count-source';
  const SUPPORTED = new Set([OP, 'source', 'count.source', 'remainder',
    'count.remainder', 'reduce-known', 'partition-tight', 'count-fill',
    'count.fill', 'bool.unique-intersection']);
  const fail = message => { throw new Error('[L] 完整来源链图卡：' + message); };
  const name = step => step.op || step.rule?.type;
  const sorted = cells => [...cells].sort((a, b) => a - b);
  const key = ref => JSON.stringify([ref.kind || 'prop', ref.scope, ref.id]);
  const strip = text => String(text).replace(/<[^>]*>/g, '');
  const own = (value, key) => Object.prototype.hasOwnProperty.call(value, key);
  const plain = value => value !== null && typeof value === 'object' &&
    Object.getPrototypeOf(value) === Object.prototype;
  function same(a, b) {
    if (Object.is(a, b)) return true;
    if (a === null || b === null || typeof a !== 'object' || typeof b !== 'object') return false;
    if (Array.isArray(a) || Array.isArray(b)) {
      if (!Array.isArray(a) || !Array.isArray(b) ||
          Object.getPrototypeOf(a) !== Array.prototype ||
          Object.getPrototypeOf(b) !== Array.prototype || a.length !== b.length) return false;
    } else if (!plain(a) || !plain(b)) return false;
    const ak = Reflect.ownKeys(a), bk = Reflect.ownKeys(b);
    return ak.length === bk.length && ak.every(k => {
      if (!own(b, k)) return false;
      const da = Object.getOwnPropertyDescriptor(a, k), db = Object.getOwnPropertyDescriptor(b, k);
      if (da.enumerable !== db.enumerable || da.configurable !== db.configurable ||
          own(da, 'value') !== own(db, 'value')) return false;
      return own(da, 'value') ? da.writable === db.writable && same(da.value, db.value)
        : Object.is(da.get, db.get) && Object.is(da.set, db.set);
    });
  }
  // Read raw descriptors before cloning: Certificate's copy intentionally
  // discards prototypes, accessors, hidden fields and array decorations.
  function canonical(value, active = new WeakSet()) {
    if (value === null || typeof value !== 'object')
      return typeof value !== 'function' && typeof value !== 'symbol' &&
        !(typeof value === 'number' && Object.is(value, -0));
    const array = Array.isArray(value), keys = Reflect.ownKeys(value);
    if (array ? Object.getPrototypeOf(value) !== Array.prototype : !plain(value)) return false;
    if (active.has(value)) return false;
    if (array && (keys.length !== value.length + 1 ||
        !keys.every(k => k === 'length' || typeof k === 'string' &&
          String(Number(k)) === k && Number(k) >= 0 && Number(k) < value.length))) return false;
    active.add(value);
    const ok = keys.every(k => {
      const d = Object.getOwnPropertyDescriptor(value, k);
      if (typeof k !== 'string' || !own(d, 'value')) return false;
      if (array && k === 'length') return !d.enumerable && !d.configurable && d.writable;
      return d.enumerable && d.configurable && d.writable && canonical(d.value, active);
    });
    active.delete(value);
    return ok;
  }
  const body = fact => fact.kind === 'bound' ? fact.content : fact.content?.theory === 'count'
    ? fact.content.body : null;
  function groupText(api, cells, before, singles = new Set()) {
    const unknown = cells.filter(c => before[c] === -1);
    const mines = cells.filter(c => before[c] === 1).length;
    const safe = cells.length - unknown.length - mines;
    const parts = [];
    const grouped = unknown.filter(c => !singles.has(c));
    if (grouped.length) parts.push(grouped.length === 1
      ? api.cell(grouped[0]) : api.group(grouped));
    unknown.filter(c => singles.has(c)).forEach(c => parts.push(api.cell(c)));
    if (mines) parts.push(mines === 1 ? '这颗已确定的雷' : `这 ${mines} 颗已确定的雷`);
    if (safe) parts.push(safe === 1 ? '这个已确定的空格' : `这 ${safe} 个已确定的空格`);
    return parts.length ? parts.join('与') : '没有格子';
  }
  const countText = (api, fact, before, singles) => groupText(api, fact.cells, before, singles) +
    (fact.cells.length && fact.side !== 'min' && fact.value === 0
      ? fact.cells.length === 1 ? '为空' : '全为空'
      : fact.cells.length && fact.side !== 'max' && fact.value === fact.cells.length
        ? fact.cells.length === 1 ? '是雷' : '全是雷' : Writer.countWords(fact));
  const conclusionText = (api, items, before, singles) => [1, 0].flatMap(val => {
    const cells = items.filter(item => item.val === val).map(item => item.cell);
    return cells.length ? [groupText(api, cells, before, singles) +
      (cells.length === 1 ? val ? '是雷' : '为空' : val ? '全是雷' : '全为空')] : [];
  }).join('，');
  const refText = number => `<button type="button" class="proof-ref" data-proof-ref="${number}" ` +
    `aria-label="跳转到结论 ${number}">结论 ${number}</button>`;

  function checkedTrace(proof, supplied) {
    if (!canonical(proof)) fail('原 proof 的类型、原型、数组字段或属性描述符不符合完整证书');
    const fields = ['scope', 'imports', 'assumptions', 'steps', 'finish', 'direct'];
    if (!plain(proof.root) || Reflect.ownKeys(proof.root).length !== fields.length ||
        !fields.every(k => own(proof.root, k)) || !Array.isArray(proof.root.steps))
      fail('原 proof.root 的完整字段形状不一致');
    const checked = Certificate.verifyProof(structuredClone(proof));
    if (!checked.ok || !checked.trace) fail('Certificate.verifyProof 失败：' +
      (checked.errors || []).join('；'));
    const trace = checked.trace;
    if (!same(supplied, trace)) fail('supplied trace 与公共重放的完整 trace 不一致');
    if (!same(proof.root.imports, trace.imports) ||
        !same(proof.root.assumptions, trace.assumptions) ||
        !same(proof.root.finish, trace.finish) || proof.root.scope !== trace.scope)
      fail('原 proof.root 的 imports/assumptions/finish 与完整 trace 不一致');
    return trace;
  }

  function context(proof, trace) {
    if (proof.version !== 2 || proof.mode !== 'direct' || proof.root?.direct !== true ||
        proof.liar !== true || trace.scope !== 'root' || trace.status !== 'proved' ||
        trace.finish.type !== 'goal') fail('只解释根作用域 v2 [L] 直接证明');
    for (const rule of ['multi', 'wall', 'cross', 'cancellation', 'p', 'e',
      'snake', 'balance', 'conn', 'domino', 'outside', 'quad', 'triple'])
      if (proof[rule] === true) fail('未支持的混合读法或规则：' + rule);
    if (trace.imports.length || trace.assumptions.length || trace.children?.length ||
        trace.steps.some(e => e.children.length))
      fail('不得包含导入、假设或子证明');
    if (!same(Certificate.directGoalSteps(trace, proof.target).map(e => e.index),
        trace.steps.map((_, i) => i))) fail('完整链含有未进入目标证明的多余步骤');
    for (const entry of trace.steps)
      if (!SUPPORTED.has(name(entry.step)))
        fail('尚不解释奇偶、条件覆盖或其他算子：' + name(entry.step));
    const initial = Array.from(Core.parseRows(proof.N, proof.rows));
    if (!same(initial, trace.before) || !same(initial, trace.assumed))
      fail('完整重放起点与 rows 不一致');
    if (trace.steps.every(e => e.step.kind === 'operator'))
      OldView.readReplay(proof, trace); // Existing scoped publication/ref checks.
    return { ...proof, initial };
  }

  function sourceInfo(ctx, before, clue) {
    const info = Source.analyze(ctx, { st: before, scope: 'root', version: 2 }, clue);
    if (!info) fail('L 来源没有被授权或未通过独立八邻读数重建');
    return info;
  }

  function read(ctx, before, premise, published) {
    const { ref, fact } = premise;
    if (['prop', 'bound'].includes(ref.kind || 'prop')) {
      const owner = published.get(key(ref));
      if (!owner) fail('前提没有完整呈现的公开来源');
      return { fact, owner };
    }
    if (ref.kind === 'clue') {
      const clue = ctx.clues.find(c => c.cell === ref.cell &&
        (ref.value === undefined || c.value === ref.value));
      if (!clue || !sourceInfo(ctx, before, clue).counts.some(b => same(b, fact)))
        fail('步骤直接引用了未经授权的 L 数字');
      return { fact, clue };
    }
    if (ref.kind === 'total') {
      const expected = { cells: before.flatMap((v, c) => v === -1 ? [c] : []),
        side: 'exact', value: ctx.total - before.filter(v => v === 1).length };
      if (!Number.isInteger(ctx.total) || !same(fact, expected))
        fail('未授权或不一致的全盘总数读取');
      return { fact, total: true };
    }
    if (ref.kind === 'capacity') {
      if (!Array.isArray(ref.cells) || ref.cells.some(c => before[c] !== -1) ||
          !same(fact, { cells: ref.cells, side: 'max', value: ref.cells.length }))
        fail('普通位置上界必须只读取当前未知格');
      return { fact, space: true };
    }
    fail('未支持的来源类型：' + ref.kind);
  }

  function inspectReplay(proof, trace) {
    const ctx = context(proof, trace), records = [], published = new Map();
    for (const entry of trace.steps) {
      if (!same(entry.step, proof.root.steps[entry.index]))
        fail('原 proof 步骤与完整 trace 不一致');
      const i = entry.index, op = name(entry.step);
      if (!same(entry.before, i ? trace.steps[i - 1].after : ctx.initial))
        fail('步骤的完整盘面时序不连续');
      const record = { index: i, entry, op,
        parents: entry.premises.map(p => read(ctx, entry.before, p, published)),
        counts: entry.facts.map(body).filter(Boolean),
        changes: entry.after.flatMap((v, c) => v !== entry.before[c] ? [{ cell: c, val: v }] : []) };
      if (op === OP) {
        record.clue = entry.step.args.clue;
        record.info = sourceInfo(ctx, entry.before, record.clue);
        if (record.parents.length || record.counts.length !== entry.facts.length ||
            record.counts.some(b => !record.info.counts.some(c => same(b, c))))
          fail('L 来源发布了读数范围以外的事实');
      } else if (['source', 'count.source'].includes(op)) {
        if (record.parents.length !== 1 || record.counts.length !== 1 ||
            !same(record.counts[0], record.parents[0].fact))
          fail('普通来源与授权读取不一致');
      } else if (['remainder', 'count.remainder'].includes(op)) {
        if (record.parents.length !== 2 || record.counts.length !== 1)
          fail('只解释两条可见计数的简单余量');
        const [whole, part] = record.parents.map(p => p.fact), result = record.counts[0];
        const shared = whole.cells.filter(c => part.cells.includes(c));
        if (!same(result.cells, whole.cells.filter(c => !part.cells.includes(c))) ||
            result.value !== whole.value - part.value ||
            result.side !== 'min' && part.cells.some(c => !whole.cells.includes(c)))
          fail('余量没有对应到共同格与独有格的直接比较');
        const forced = result.side !== 'min' && result.value === 0 ||
          result.side !== 'max' && result.value === result.cells.length;
        if (!forced && part.value > 1 && part.value !== shared.length &&
            part.side !== 'exact') fail('当前余量需要难以逐格核对的连续扣算');
        record.remainder = { whole, part, shared, result };
      } else if (op === 'reduce-known') {
        if (record.parents.length !== 1 || record.counts.length !== 1)
          fail('只解释单个已证计数组的已知格整理');
        const original = record.parents[0].fact, result = record.counts[0];
        const flags = original.cells.filter(c => entry.before[c] === 1).length;
        if (!same(result, { cells: original.cells.filter(c => entry.before[c] === -1),
          side: original.side, value: original.value - flags }))
          fail('已知格整理不一致');
        record.reduced = { original, result, flags };
      } else if (op === 'partition-tight') {
        const [whole, ...parts] = record.parents.map(p => p.fact);
        const cells = parts.flatMap(b => b.cells);
        if (!whole || whole.side !== 'exact' || parts.length < 2 ||
            parts.some(b => b.side === 'min') || new Set(cells).size !== cells.length ||
            !same(sorted(cells), whole.cells) ||
            parts.reduce((n, b) => n + b.value, 0) !== whole.value)
          fail('只解释两两不相交格组刚好放满的结论');
        record.partition = { whole, parts };
      } else if (['count-fill', 'count.fill'].includes(op)) {
        const f = record.parents[0]?.fact;
        if (record.parents.length !== 1 || !f ||
            !(f.side !== 'min' && f.value === 0 ||
              f.side !== 'max' && f.value === f.cells.length))
          fail('填格必须直接来自全空或全雷的计数事实');
        record.fill = f;
      } else {
        const facts = record.parents.map(p => p.fact);
        const projected = facts.map(f => ({ cells: f.cells.filter(c => entry.before[c] === -1),
          side: f.side, value: f.value - f.cells.filter(c => entry.before[c] === 1).length }));
        const v = entry.step.args.val;
        const derived = Composition.uniqueIntersection(projected, v);
        if (!derived) fail('唯一交集不是一颗雷或一个空格的直接定位');
        const claims = entry.step.claims.map(c => c.prop.body);
        if (claims.some(c => !derived.items.some(d => same(c, d))))
          fail('唯一交集的格结论超出公共定理');
        record.unique = { facts: projected, v, common: derived.common };
      }
      if (![OP, 'source', 'count.source', 'remainder', 'count.remainder',
        'partition-tight', 'count-fill', 'count.fill', 'bool.unique-intersection'].includes(op) &&
          record.changes.length) fail('准备步骤不得改变盘面');
      for (const fact of entry.facts) {
        if (published.has(key(fact))) fail('重复发表同一事实');
        published.set(key(fact), record);
      }
      records.push(record);
    }
    return { ctx, trace, records };
  }
  function inspect(proof, supplied) { return inspectReplay(proof, checkedTrace(proof, supplied)); }

  function liarLines(api, record) {
    const { clue, info } = record, q = api.clue(clue.cell);
    const lines = [`按 [L]，${q}显示 ${clue.value}，实际相邻雷数比读数少一或多一；` +
      `它周围已有 ${info.flags.length} 颗确定的雷，还有 ${info.cells.length} 个未知格。`,
      `这些未知格全是雷时，周围也至多有 ${info.flags.length + info.cells.length} 颗雷。`];
    for (const actual of [clue.value - 1, clue.value + 1]) {
      if (actual < 0) lines.push('读数少一会低于零，不能是实际雷数。');
      else if (actual < info.flags.length) lines.push(
        `${actual} 颗雷少于眼前 ${info.flags.length} 颗确定的雷，不符合盘面。`);
      else if (actual > info.flags.length + info.cells.length) lines.push(
        `${actual} 颗雷比这些位置全放雷还多，不符合盘面。`);
    }
    lines.push(info.allowed.length === 1
      ? `所以实际相邻雷数只能是 ${info.allowed[0]} 颗。`
      : `实际相邻雷数可以是 ${info.allowed.join(' 或 ')} 颗；` +
        `这两个读数都符合眼前数量，这是 [L] 规则允许的读数关系。`);
    return lines;
  }

  function render(proof, supplied, options = {}) {
    const has = steps => Array.isArray(steps) && steps.some(step => step?.op === OP);
    if (!has(proof?.root?.steps) && !has(supplied?.steps?.map(e => e?.step))) return null;
    const analysis = inspect(proof, supplied), { records, ctx, trace } = analysis;
    const writer = options.writer || Writer.createProofWriter(proof);
    const groups = [], pending = [];
    for (let i = 0; i < records.length; i++) {
      const r = records[i]; pending.push(r);
      const next = records[i + 1];
      const preparation = ['source', 'count.source', 'reduce-known'].includes(r.op);
      const mergedFill = next && ['count-fill', 'count.fill'].includes(next.op) &&
        next.parents[0]?.owner === r && !r.changes.length;
      if (!preparation && !mergedFill || !next) groups.push(pending.splice(0));
    }
    const cards = [], items = [], numbers = new Map(), stableGroups = new Map();
    let number = Number.isInteger(options.number) ? options.number : 1;
    for (const group of groups) {
      const cardNumber = number++, last = group.at(-1);
      group.forEach(r => numbers.set(r.index, cardNumber));
      const reference = parent => parent.clue ? null : parent.total ? null :
        parent.owner && numbers.get(parent.owner.index) !== cardNumber
          ? refText(numbers.get(parent.owner.index)) : null;
      const describe = api => {
        const lines = [];
        const before = group[0].entry.before;
        const cells = list => groupText(api, list, before, singles);
        const count = fact => countText(api, fact, before, singles);
        const conclusion = changes => conclusionText(api, changes, before, singles);
        const cite = (parent, ref) => {
          const current = sorted(parent.fact.cells.filter(c => before[c] === -1));
          return current.length > 1 && !reserved.some(g => same(g.cells, current))
            ? `按本图配色，${ref}是` : `由${ref}，`;
        };
        const stated = new Set();
        const stateParent = parent => {
          if (!parent?.fact) return;
          const id = parent.owner ? parent.owner.index : JSON.stringify(parent.fact);
          if (stated.has(id)) return;
          stated.add(id);
          const ref = reference(parent);
          const known = parent.fact.cells.filter(c => last.entry.before[c] === 1).length;
          const current = { cells: parent.fact.cells.filter(c => last.entry.before[c] === -1),
            side: parent.fact.side, value: parent.fact.value - known };
          if (parent.total) lines.push(`授权全盘总雷数是 ${ctx.total}，盘面现有 ` +
            `${last.entry.before.filter(v => v === 1).length} 颗确定的雷，未知格${count(parent.fact)}。`);
          else if (parent.clue) lines.push(
            `由已授权${api.clue(parent.clue.cell)}按 [L] 的实际读数，${count(parent.fact)}。`);
          else if (parent.space) lines.push(`${cells(parent.fact.cells)}只有 ` +
            `${parent.fact.cells.length} 格，即使全是雷也只有这么多颗。`);
          else if (ref && current.cells.length) lines.push(cite(parent, ref) +
            (known ? `原组中已有 ${known} 颗确定的雷，尚未确定的` : '') +
            `${count(current)}。`);
        };
        for (const r of group) {
          if (r.op === OP) lines.push(...liarLines(api, r));
          else if (['source', 'count.source'].includes(r.op)) stateParent(r.parents[0]);
          else if (r.reduced) {
            const parent = r.parents[0], ref = reference(parent);
            stated.add(parent.owner ? parent.owner.index : JSON.stringify(parent.fact));
            lines.push(`${ref ? `由${ref}，` : ''}` +
              `原组中已有 ${r.reduced.flags} 颗确定的雷，其余已知安全格不能放雷；` +
              `尚未确定的${count(r.reduced.result)}。`);
          } else if (r.remainder) {
            r.parents.forEach(stateParent);
            const { whole, part, shared, result } = r.remainder;
            lines.push(result.side === 'exact'
              ? `整组${cells(whole.cells)}恰有 ${whole.value} 颗雷，` +
                `其中${cells(part.cells)}恰有 ${part.value} 颗雷，` +
                `所以余下的${count(result)}。`
              : `两条计数共同包含${cells(shared)}。` + (result.side === 'min'
                ? `这些共同格至多有 ${part.value} 颗雷，` +
                  `${cells(whole.cells)}还要有 ${whole.value} 颗雷，余下的${count(result)}。`
                : `其中${cells(part.cells)}已经至少有 ${part.value} 颗雷，` +
                  `${cells(whole.cells)}${whole.side === 'exact' ? '一共只有' : '至多有'} ` +
                  `${whole.value} 颗雷，所以其余的${count(result)}。`));
          } else if (r.partition) {
            r.parents.forEach(stateParent);
            lines.push(`${cells(r.partition.whole.cells)}一共要放 ` +
              `${r.partition.whole.value} 颗雷。它由这些互不重叠的格组组成，` +
              '各组全按已证的最多雷数放，才刚好够；所以每组都必须放到这个雷数。');
          } else if (r.fill) {
            r.parents.forEach(stateParent);
            if (r !== last) lines.push(`因此${conclusion(r.changes)}。`);
          } else if (r.unique) {
            r.parents.forEach(stateParent);
            const { facts: [whole, ...parts], v, common } = r.unique;
            const one = v ? '一颗雷' : '一个空格', unit = v ? '雷' : '空格';
            lines.push(parts.map(p => p.cells.length === 1
              ? `${cells(p.cells)}${v ? '是雷' : '为空'}`
              : `${cells(p.cells)}至少有${one}`).join('；') + '。');
            lines.push(`整组${cells(whole.cells)}仅有${one}，所以${v ? '这颗' : '这个'}${unit}` +
              (parts.length === 1
                ? `一定在${cells(parts[0].cells)}中。`
                : `必须同时在上述格组中，` + (common.length === 1
                  ? `只能是共同的${cells(common)}。`
                  : `一定在共同的${cells(common)}中。`)));
            if (r.changes.length) lines.push(r.changes.every(c => !common.includes(c.cell))
              ? `余下的${conclusion(r.changes)}。` : `因此${conclusion(r.changes)}。`);
          }
        }
        // A source/remainder already states the fact filled immediately below.
        // Both primitive records remain in this card; state that conclusion once.
        const mergedFill = last.fill && group.includes(last.parents[0]?.owner);
        const result = last.remainder?.result;
        const statedRemainder = result && last.changes.every(c =>
          result.cells.includes(c.cell) && c.val === (result.value === 0 ? 0
            : result.value === result.cells.length ? 1 : -1));
        if (last.changes.length && !mergedFill && !statedRemainder && !last.unique)
          lines.push(`因此${conclusion(last.changes)}。`);
        const sourceTitle = last.counts.find(b => b.side === 'exact') ||
          last.counts.find(b => b.side === 'min' && b.value > 0) ||
          last.counts.find(b => b.side === 'max') || last.counts[0];
        const title = last.changes.length
          ? conclusion(last.changes)
          : last.op === OP
            ? count(sourceTitle)
            : count(last.counts[0]);
        return { title, text: lines };
      };
      const before = group[0].entry.before, wanted = new Set();
      const rememberSet = list => {
        const unknown = sorted(list.filter(c => before[c] === -1));
        if (unknown.length > 1) wanted.add(JSON.stringify(unknown));
      };
      for (const r of group) {
        r.counts.forEach(f => rememberSet(f.cells));
        r.parents.forEach(p => rememberSet(p.fact.cells));
        if (r.remainder) rememberSet(r.remainder.shared);
        if (r.unique) rememberSet(r.unique.common);
      }
      for (const val of [0, 1]) rememberSet(last.changes.filter(c => c.val === val).map(c => c.cell));
      // Reuse the public grouping to detect singleton pieces of overlapping
      // groups. Name those pieces through cell(), including inside a union.
      const layout = Writer.coloredCellGroups([...wanted].map(key => JSON.parse(key)));
      const singles = new Set([...wanted].flatMap(key => JSON.parse(key))
        .filter(c => !layout.regionColors.has(c)));
      const reserved = [], occupied = new Set(), colors = new Set();
      for (const saved of [...stableGroups.values()].sort((a, b) => b.cells.length - a.cells.length)) {
        if (!wanted.has(JSON.stringify(saved.cells)) || colors.has(saved.color) ||
            saved.cells.some(c => occupied.has(c)) ||
            [...wanted].some(key => {
              const list = JSON.parse(key);
              return saved.cells.some(c => list.includes(c)) && !saved.cells.every(c => list.includes(c));
            })) continue;
        reserved.push(saved); colors.add(saved.color); saved.cells.forEach(c => occupied.add(c));
      }
      const card = writer.card({ number: cardNumber, before: group[0].entry.before.slice(),
        conclusions: last.changes, reserved, describe, css: 'pcount-card pliar-source-chain' });
      // cell() retains the public target decoration. The figure already marks
      // the target; remove that decoration from the resolved prose only.
      card.title = card.title.replace(/绿框\s*/g, '');
      card.text = card.text.replace(/绿框\s*/g, '');
      card.before = group[0].entry.before.slice(); card.scope = 'root'; card.role = 'derive';
      card.recordIndices = group.map(r => r.index);
      if (!same(card.after, last.entry.after) || group.slice(0, -1).some(r => r.changes.length))
        fail('合卡盘面没有对应最后覆盖步骤的真实 after');
      if (/名额|容量|枚举|联立|反证|分类|undefined|NaN|[+−≤≥]|\u0001|\u0002/.test(strip(card.title + card.text)))
        fail('卡片含有未解释的方法或长算式');
      if (card.references.singles.some(c => card.before[c] === 1))
        fail('已知旗必须保持原生旗，不能被改成字母');
      for (const list of card.references.groups) {
        const cells = sorted(list), color = card.opts.regionColors.get(cells[0]);
        if (color && cells.every(c => card.opts.regionColors.get(c) === color))
          stableGroups.set(JSON.stringify(cells), { cells, color });
      }
      cards.push(card); items.push({ records: group, entries: group.map(r => r.entry), card, writer });
    }
    if (!same(cards.flatMap(c => c.recordIndices), records.map(r => r.index)))
      fail('所有原子 record 必须按时序完整覆盖恰好一次');
    analysis.cardCount = cards.length;
    return { analysis, writer, cards, items,
      html: writer.html(proof, cards, options.assumedCells || []), text: writer.text(cards) };
  }
  return Object.freeze({ OP, handles: op => op === OP, inspect, analyze: inspect,
    inspectTrace: inspect, render,
    html: (proof, trace, options) => render(proof, trace, options)?.html ?? null,
    text: (proof, trace, options) => render(proof, trace, options)?.text ?? null });
});
