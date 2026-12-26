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

  function countPhrase(fact) {
    if (fact.cells.length && fact.side !== 'min' && fact.value === 0)
      return fact.cells.length === 1 ? '为空' : '全为空';
    if (fact.cells.length && fact.side !== 'max' && fact.value === fact.cells.length)
      return fact.cells.length === 1 ? '是雷' : '全是雷';
    return Writer.countWords(fact);
  }

  // Partition all cells that participate in the complete chain by membership in
  // every published count/cell group.  A cell therefore keeps one fixed role
  // and one fixed colour across all cards, independent of the current card's
  // local view.  The target cell is always named as the single cell A.
  function buildLayout(analysis, targetCell) {
    const { records, trace } = analysis;
    const initialUnknown = new Set(trace.before.flatMap((v, c) => v === -1 ? [c] : []));
    const entries = new Map();
    function add(cells, role) {
      if (!Array.isArray(cells)) return null;
      const list = sorted([...new Set(cells)].filter(c => initialUnknown.has(c)));
      if (!list.length) return null;
      const k = list.join(',');
      if (!entries.has(k)) entries.set(k, { cells: list, roles: new Set() });
      if (role) entries.get(k).roles.add(role);
      return entries.get(k);
    }
    for (const r of records) {
      for (const f of r.counts) add(f.cells);
      for (const p of r.parents) add(p.fact.cells);
      if (r.remainder) {
        add(r.remainder.whole.cells); add(r.remainder.part.cells);
        add(r.remainder.shared); add(r.remainder.result.cells);
      }
      if (r.unique) {
        r.unique.facts.forEach(f => add(f.cells));
        add(r.unique.common);
      }
      if (r.changes.length) add(r.changes.map(c => c.cell));
    }
    let wholeSet = null, otherSet = null, commonSet = null, diffSet = null, wholeoutsideSet = null;
    const uniqueRec = records.find(r => r.unique);
    if (uniqueRec && uniqueRec.parents.length >= 2) {
      const raw = uniqueRec.parents.map(p => p.fact);
      wholeSet = sorted(raw[0].cells.filter(c => initialUnknown.has(c)));
      otherSet = sorted([...new Set(raw.slice(1).flatMap(f => f.cells))]
        .filter(c => initialUnknown.has(c)));
      commonSet = sorted(uniqueRec.unique.common.filter(c => initialUnknown.has(c)));
      wholeoutsideSet = wholeSet.filter(c => !commonSet.includes(c));
      diffSet = otherSet.filter(c => !commonSet.includes(c));
    }
    const remRec = records.find(r => r.remainder);
    if (remRec) {
      const { whole, part, shared, result } = remRec.remainder;
      if (!otherSet) otherSet = sorted(whole.cells.filter(c => initialUnknown.has(c)));
      if (!wholeSet) wholeSet = sorted(part.cells.filter(c => initialUnknown.has(c)));
      if (!commonSet) commonSet = sorted(shared.filter(c => initialUnknown.has(c)));
      if (!diffSet) diffSet = sorted(result.cells.filter(c => initialUnknown.has(c)));
      if (!wholeoutsideSet) wholeoutsideSet = wholeSet.filter(c => !commonSet.includes(c));
    }
    const roleSets = { wholeoutside: wholeoutsideSet, common: commonSet,
      diff: diffSet, whole: wholeSet, other: otherSet };
    for (const [role, cells] of Object.entries(roleSets))
      if (cells && cells.length) add(cells, role);
    const allSets = [...entries.values()].map(e => e.cells);
    const relevant = new Set(allSets.flat());
    const classes = new Map();
    for (const cell of [...relevant].sort((a, b) => a - b)) {
      const sig = allSets.map(list => list.includes(cell) ? '1' : '0').join('');
      if (!classes.has(sig)) classes.set(sig, { cells: [], sig });
      classes.get(sig).cells.push(cell);
    }
    const roleColor = { wholeoutside: 'violet', common: 'blue', diff: 'orange' };
    const roleOrder = { wholeoutside: 1, common: 2, diff: 3 };
    const palette = ['mint', 'rose', 'gold', 'indigo', 'lime', 'blue', 'orange', 'violet'];
    const classList = [...classes.values()].map(cls => {
      let role = null;
      for (const [name, cells] of Object.entries(roleSets)) {
        if (cells && cells.length === cls.cells.length &&
            cells.every(c => cls.cells.includes(c))) { role = name; break; }
      }
      return { ...cls, role, color: role ? roleColor[role] || null : null };
    }).sort((a, b) => (roleOrder[a.role] ?? 9) - (roleOrder[b.role] ?? 9) ||
      a.cells[0] - b.cells[0]);
    const usedColors = new Set(classList.map(c => c.color).filter(Boolean));
    let nextColor = 0;
    for (const cls of classList) {
      if (cls.cells.length <= 1) { cls.color = null; continue; }
      if (!cls.color) {
        while (nextColor < palette.length && usedColors.has(palette[nextColor])) nextColor++;
        cls.color = palette[nextColor++] || 'mint';
        usedColors.add(cls.color);
      }
    }
    const regions = classList.filter(cls => cls.cells.length > 1 && cls.color)
      .map(cls => ({ cells: cls.cells.slice(), color: cls.color, role: cls.role }))
      .sort((a, b) => (roleOrder[a.role] ?? 9) - (roleOrder[b.role] ?? 9) ||
        a.cells[0] - b.cells[0]);
    return { unknown: new Set(relevant), roleSets, classes: classList, regions,
      targetCell };
  }

  function groupPhrase(api, cells, layout) {
    const inside = sorted([...new Set(cells)].filter(c => layout.unknown.has(c)));
    const remaining = new Set(inside), parts = [];
    const target = layout.targetCell;
    const roleOrder = { wholeoutside: 1, common: 2, diff: 3 };
    const ordered = layout.classes.slice().sort((a, b) => {
      const at = a.cells.includes(target) ? 0 : 1, bt = b.cells.includes(target) ? 0 : 1;
      if (at !== bt) return at - bt;
      return (roleOrder[a.role] ?? 9) - (roleOrder[b.role] ?? 9) ||
        a.cells[0] - b.cells[0];
    });
    for (const cls of ordered) {
      if (!cls.cells.every(c => remaining.has(c))) continue;
      if (cls.cells.length === 1) parts.push(api.cell(cls.cells[0]));
      else if (cls.color) {
        const group = api.group(cls.cells);
        parts.push(cls.cells.includes(target)
          ? `${group}（含${api.cell(target)}）` : group);
      } else parts.push(api.group(cls.cells));
      cls.cells.forEach(c => remaining.delete(c));
    }
    const rest = [...remaining].sort((a, b) =>
      (a === target ? 0 : 1) - (b === target ? 0 : 1) || a - b);
    for (const cell of rest) parts.push(api.cell(cell));
    if (!parts.length) return '';
    if (parts.length === 1) return parts[0];
    if (parts.length === 2) return `${parts[0]}和${parts[1]}`;
    return `${parts.slice(0, -1).join('、')}和${parts.at(-1)}`;
  }

  function groupText(api, cells, before, layout) {
    const unique = sorted([...new Set(cells)]);
    const inside = unique.filter(c => layout.unknown.has(c));
    const outside = unique.filter(c => !layout.unknown.has(c));
    const parts = [];
    if (inside.length) parts.push(groupPhrase(api, inside, layout));
    const mines = outside.filter(c => before[c] === 1);
    const safe = outside.filter(c => before[c] === 0);
    if (mines.length) parts.push(mines.length === 1
      ? '这颗已确定的雷' : `这 ${mines.length} 颗已确定的雷`);
    if (safe.length) parts.push(safe.length === 1
      ? '这个已确定的空格' : `这 ${safe.length} 个已确定的空格`);
    if (!parts.length) return '没有格子';
    return parts.join('与');
  }

  function countText(api, fact, before, layout) {
    return groupText(api, fact.cells, before, layout) + countPhrase(fact);
  }

  function conclusionText(api, items, before, layout) {
    return [1, 0].flatMap(val => {
      const cells = items.filter(item => item.val === val).map(item => item.cell);
      return cells.length ? [groupText(api, cells, before, layout) +
        (cells.length === 1 ? val ? '是雷' : '为空' : val ? '全是雷' : '全为空')] : [];
    }).join('，');
  }

  function liarLines(api, record, layout) {
    const { clue, info } = record, q = api.clue(clue.cell);
    const flags = info.flags.length, unknown = info.cells.length;
    const total = info.reads ? info.reads.length - 1 : flags + unknown;
    const safe = Math.max(0, total - flags - unknown);
    const max = flags + unknown;
    const group = groupText(api, info.cells, record.entry.before, layout);
    const lines = [
      `按 [L]，${q}显示 ${clue.value}，实际相邻雷数与读数相差一。`,
      safe > 0
        ? `线索周围共有 ${total} 格：${flags} 面旗、${unknown} 个未知格、其余 ${safe} 格已经翻开（已知安全）。`
        : `线索周围共有 ${total} 格：${flags} 面旗、${unknown} 个未知格。`,
    ];
    const d = clue.value;
    const allowed = info.allowed;
    if (allowed.length === 1) {
      const actual = allowed[0], rem = actual - flags;
      if (actual < d) lines.push(
        `周围最多能放 ${max} 颗雷，实际雷数不超过 ${max} 颗，` +
        `又与读数 ${d} 相差一，所以周围实际有 ${actual} 颗雷。`);
      else if (flags > 0) lines.push(
        `周围已有 ${flags} 面旗，实际雷数至少有 ${flags} 颗，` +
        `又与读数 ${d} 相差一，所以周围实际有 ${actual} 颗雷。`);
      else lines.push(
        `周围雷数不能为负，又与读数 ${d} 相差一，` +
        `所以周围实际有 ${actual} 颗雷。`);
      if (flags > 0) {
        if (rem === 0) lines.push(
          `其中 ${flags} 面旗已经是雷，扣除这 ${flags} 颗雷后，` +
          `${unknown} 个未知格里没有雷，也就是${group}${unknown === 1 ? '为空' : '全为空'}。`);
        else if (rem === unknown) lines.push(
          `其中 ${flags} 面旗已经是雷，扣除这 ${flags} 颗雷后，` +
          (unknown === 1
            ? `剩下的 ${rem} 颗雷只能放在唯一的未知格里，也就是${group}是雷。`
            : `剩下 ${rem} 颗雷都在 ${unknown} 个未知格里，也就是${group}全是雷。`));
        else lines.push(
          `其中 ${flags} 面旗已经是雷，扣除这 ${flags} 颗雷后，` +
          `${unknown} 个未知格里还有 ${rem} 颗雷，也就是${group}恰有 ${rem} 颗雷。`);
      } else if (actual === 0) lines.push(
        `周围没有旗，${unknown} 个未知格里没有雷，也就是${group}${unknown === 1 ? '为空' : '全为空'}。`);
      else if (actual === unknown) lines.push(
        `周围没有旗，${unknown} 个未知格里全是雷，也就是${group}${unknown === 1 ? '是雷' : '全是雷'}。`);
      else lines.push(
        `周围没有旗，${unknown} 个未知格里恰有 ${actual} 颗雷，也就是${group}恰有 ${actual} 颗雷。`);
    } else {
      const [low, high] = allowed, rLow = low - flags, rHigh = high - flags;
      lines.push(flags > 0
        ? `周围已有 ${flags} 面旗，最多能放 ${max} 颗雷，实际雷数至少有 ${flags} 颗、至多有 ${max} 颗，` +
          `又与读数 ${d} 相差一，所以周围实际有 ${low} 颗或 ${high} 颗雷。`
        : `周围最多能放 ${max} 颗雷，实际雷数不超过 ${max} 颗，` +
          `又与读数 ${d} 相差一，所以周围实际有 ${low} 颗或 ${high} 颗雷。`);
      lines.push(flags > 0
        ? `其中 ${flags} 面旗已经是雷，扣除这 ${flags} 颗雷后，${unknown} 个未知格里可以有 ${rLow} 颗或 ${rHigh} 颗雷。`
        : `周围没有旗，${unknown} 个未知格里可以有 ${rLow} 颗或 ${rHigh} 颗雷。`);
      lines.push(rLow > 0
        ? `也就是${group}至少有 ${rLow} 颗雷，至多有 ${rHigh} 颗雷。`
        : `也就是${group}至多有 ${rHigh} 颗雷，也可以一颗都没有。`);
    }
    return lines;
  }

  function sourceTitle(api, record, layout) {
    const { info } = record, before = record.entry.before;
    const group = groupText(api, info.cells, before, layout);
    const flags = info.flags.length, unknown = info.cells.length;
    if (info.allowed.length === 1) {
      const rem = info.allowed[0] - flags;
      if (rem === 0) return `${group}${unknown === 1 ? '为空' : '全为空'}`;
      if (rem === unknown) return `${group}${unknown === 1 ? '是雷' : '全是雷'}`;
      return `${group}恰有 ${rem} 颗雷`;
    }
    const rLow = info.allowed[0] - flags, rHigh = info.allowed[1] - flags;
    if (rLow === 0) return `${group}至多有 ${rHigh} 颗雷`;
    return `${group}至少有 ${rLow} 颗雷，至多有 ${rHigh} 颗雷`;
  }

  function directRemainderLines(api, record, layout, refFor) {
    const { whole, part, shared, result } = record.remainder;
    const before = record.entry.before;
    const otherName = groupText(api, whole.cells, before, layout);
    const wholeName = groupText(api, part.cells, before, layout);
    const commonName = groupText(api, shared, before, layout);
    const diffName = groupText(api, result.cells, before, layout);
    const refOther = refFor(record.parents[0]);
    const refWhole = refFor(record.parents[1]);
    const lines = [];
    lines.push(`${refOther ? `由${refOther}，` : ''}${otherName}至少有 ${whole.value} 颗雷。`);
    lines.push(`${refWhole ? `由${refWhole}，` : ''}${wholeName}恰有 ${part.value} 颗雷。`);
    lines.push(`整组${wholeName}只有 ${part.value} 颗雷，` +
      `所以两条计数的共同部分${commonName}至多有 ${part.value} 颗雷。`);
    const need = whole.value - part.value;
    lines.push(`另一组${otherName}至少需要 ${whole.value} 颗雷，` +
      `共同部分${commonName}至多占 ${part.value} 颗，` +
      `所以另一组独有的${diffName}至少要放 ${need} 颗雷。`);
    if (result.cells.length === 2 && need === 2)
      lines.push(`${diffName}正好只有 2 格，因此${diffName}这 2 格全是雷。`);
    else if (result.side !== 'max' && result.value === result.cells.length)
      lines.push(`${diffName}正好只有 ${result.cells.length} 格，` +
        `因此${diffName}这 ${result.cells.length} 格全是雷。`);
    else lines.push(`因此${diffName}${countPhrase(result)}。`);
    return lines;
  }

  function directRemainderTitle(api, record, layout) {
    const { result } = record.remainder;
    const diffName = groupText(api, result.cells, record.entry.before, layout);
    if (result.cells.length === 2 && result.side !== 'max' &&
        result.value === result.cells.length) return `${diffName}两格全是雷`;
    if (result.cells.length === 1 && result.side !== 'max' &&
        result.value === result.cells.length) return `${diffName}是雷`;
    return `${diffName}${countPhrase(result)}`;
  }

  function directUniqueLines(api, record, layout, refFor, priorDiff) {
    const before = record.entry.before;
    const raw = record.parents.map(p => p.fact);
    const wholeFact = raw[0], otherFact = raw[1];
    const common = record.unique.common;
    const wholeName = groupText(api, wholeFact.cells, before, layout);
    const otherName = groupText(api, otherFact.cells, before, layout);
    const commonName = groupText(api, common, before, layout);
    const wholeoutside = wholeFact.cells.filter(c => !common.includes(c));
    const wholeoutsideName = groupText(api, wholeoutside, before, layout);
    const diff = otherFact.cells.filter(c => !common.includes(c));
    const diffName = groupText(api, diff, before, layout);
    const lines = [];
    const refWhole = refFor(record.parents[0]);
    const refOther = refFor(record.parents[1]);
    if (refWhole) lines.push(`由${refWhole}，${wholeName}恰有 ${wholeFact.value} 颗雷。`);
    if (refOther) lines.push(`由${refOther}，${otherName}至少有 ${otherFact.value} 颗雷。`);
    const diffCount = diff.filter(c => before[c] === 1).length;
    const diffRef = priorDiff?.number ? refText(priorDiff.number) : null;
    const diffLabel = diff.length === 2 ? '两格' : `这 ${diff.length} 格`;
    if (diff.length) {
      lines.push(`${diffRef ? `由${diffRef}，` : ''}${diffName}${diffLabel}已经是雷。`);
      const still = otherFact.value - diffCount;
      lines.push(`另一组${otherName}至少需要 ${otherFact.value} 颗雷；` +
        `${diffName}${diffLabel}已经占了 ${diffCount} 颗，` +
        `所以${commonName}仍至少有 ${still} 颗雷。`);
    }
    lines.push(`整组${wholeName}只有 ${wholeFact.value} 颗雷，` +
      `这颗雷一定在${commonName}中，所以${wholeoutsideName}` +
      `${wholeoutside.length === 1 ? '为空' : '全为空'}。`);
    return lines;
  }

  function directUniqueTitle(api, record, layout) {
    const before = record.entry.before;
    const cells = record.changes.filter(c => c.val === 0).map(c => c.cell);
    if (!cells.length) return conclusionText(api, record.changes, before, layout);
    return groupText(api, cells, before, layout) +
      (cells.length === 1 ? '为空' : '全为空');
  }

  function isDirectChain(records, layout) {
    if (records.length !== 4 || records[0].op !== OP || records[1].op !== OP ||
        !records[2].remainder || !records[3].unique ||
        records[3].unique.v !== 1 || records[3].parents.length !== 2) return false;
    const { whole, part, shared, result } = records[2].remainder;
    const raw = records[3].parents.map(p => p.fact);
    const common = records[3].unique.common;
    return result.side === 'min' && result.value === result.cells.length &&
      result.cells.length === 2 &&
      same(sorted(shared), sorted(common)) &&
      same(sorted(whole.cells), sorted(raw[1].cells)) &&
      same(sorted(part.cells), sorted(raw[0].cells)) &&
      same(sorted(whole.cells.filter(c => !shared.includes(c))), sorted(result.cells)) &&
      layout.roleSets.common && layout.roleSets.diff && layout.roleSets.wholeoutside;
  }

  function render(proof, supplied, options = {}) {
    const has = steps => Array.isArray(steps) && steps.some(step => step?.op === OP);
    if (!has(proof?.root?.steps) && !has(supplied?.steps?.map(e => e?.step))) return null;
    const analysis = inspect(proof, supplied), { records, ctx, trace } = analysis;
    const writer = options.writer || Writer.createProofWriter(proof);
    const layout = buildLayout(analysis, proof.target.cell);
    const directChain = isDirectChain(records, layout);
    const groups = [], pending = [];
    for (let i = 0; i < records.length; i++) {
      const r = records[i]; pending.push(r);
      const next = records[i + 1];
      const preparation = ['source', 'count.source', 'reduce-known'].includes(r.op);
      const mergedFill = next && ['count-fill', 'count.fill'].includes(next.op) &&
        next.parents[0]?.owner === r && !r.changes.length;
      if (!preparation && !mergedFill || !next) groups.push(pending.splice(0));
    }
    const cards = [], items = [], numbers = new Map();
    let number = Number.isInteger(options.number) ? options.number : 1;
    for (const group of groups) {
      const cardNumber = number++, last = group.at(-1);
      group.forEach(r => numbers.set(r.index, cardNumber));
      const refFor = parent => {
        if (!parent || parent.clue || parent.total || parent.space || !parent.owner) return null;
        const n = numbers.get(parent.owner.index);
        return n && n !== cardNumber ? refText(n) : null;
      };
      const describe = api => {
        const lines = [];
        const before = group[0].entry.before;
        const cells = list => groupText(api, list, before, layout);
        const count = fact => countText(api, fact, before, layout);
        const conclusion = changes => conclusionText(api, changes, before, layout);
        const stated = new Set();
        const stateParent = parent => {
          if (!parent?.fact) return;
          const id = parent.owner ? parent.owner.index : JSON.stringify(parent.fact);
          if (stated.has(id)) return;
          stated.add(id);
          const ref = refFor(parent);
          const known = parent.fact.cells.filter(c => last.entry.before[c] === 1).length;
          const current = { cells: parent.fact.cells.filter(c => last.entry.before[c] === -1),
            side: parent.fact.side, value: parent.fact.value - known };
          if (parent.total) lines.push(`授权全盘总雷数是 ${ctx.total}，盘面现有 ` +
            `${last.entry.before.filter(v => v === 1).length} 颗确定的雷，未知格${count(parent.fact)}。`);
          else if (parent.clue) lines.push(
            `由已授权${api.clue(parent.clue.cell)}按 [L] 的实际读数，${count(parent.fact)}。`);
          else if (parent.space) lines.push(`${cells(parent.fact.cells)}只有 ` +
            `${parent.fact.cells.length} 格，即使全是雷也只有这么多颗。`);
          else if (ref && current.cells.length) lines.push(`由${ref}，` +
            (known ? `原组中已有 ${known} 颗确定的雷，尚未确定的` : '') +
            `${count(current)}。`);
        };
        for (const r of group) {
          if (r.op === OP) lines.push(...liarLines(api, r, layout));
          else if (directChain && group.length === 1 && r.remainder) {
            lines.push(...directRemainderLines(api, r, layout, refFor));
          } else if (directChain && group.length === 1 && r.unique) {
            const raw = r.parents.map(p => p.fact);
            const diff = raw[1].cells.filter(c => !r.unique.common.includes(c));
            const prior = records.find(x => x.index < r.index && diff.length &&
              diff.every(c => x.changes.some(ch => ch.cell === c && ch.val === 1)));
            lines.push(...directUniqueLines(api, r, layout, refFor,
              prior && numbers.has(prior.index) ? { record: prior, number: numbers.get(prior.index) } : null));
          } else if (['source', 'count.source'].includes(r.op)) stateParent(r.parents[0]);
          else if (r.reduced) {
            const parent = r.parents[0], ref = refFor(parent);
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
        const mergedFill = last.fill && group.includes(last.parents[0]?.owner);
        const result = last.remainder?.result;
        const statedRemainder = result && last.changes.every(c =>
          result.cells.includes(c.cell) && c.val === (result.value === 0 ? 0
            : result.value === result.cells.length ? 1 : -1));
        if (last.changes.length && !mergedFill && !statedRemainder && !last.unique &&
            !(directChain && last.remainder))
          lines.push(`因此${conclusion(last.changes)}。`);
        let title;
        if (directChain && group.length === 1) {
          if (last.op === OP) title = sourceTitle(api, last, layout);
          else if (last.remainder) title = directRemainderTitle(api, last, layout);
          else if (last.unique) title = directUniqueTitle(api, last, layout);
        }
        if (!title) {
          if (last.changes.length) title = conclusion(last.changes);
          else if (last.op === OP) title = sourceTitle(api, last, layout);
          else title = count(last.counts[0]);
        }
        return { title, text: lines };
      };
      const card = writer.card({ number: cardNumber, before: group[0].entry.before.slice(),
        conclusions: last.changes, reserved: layout.regions, describe,
        css: 'pcount-card pliar-source-chain' });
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
      for (const list of card.references.groups)
        if (!Array.isArray(list) || list.length < 2)
          fail('单格必须用字母命名，不能当作色区');
      cards.push(card); items.push({ records: group, entries: group.map(r => r.entry), card, writer });
    }
    if (!same(cards.flatMap(c => c.recordIndices), records.map(r => r.index)))
      fail('所有原子 record 必须按时序完整覆盖恰好一次');
    analysis.cardCount = cards.length;
    analysis.layout = { roles: layout.roleSets, regions: layout.regions,
      targetCell: layout.targetCell };
    return { analysis, writer, cards, items,
      html: writer.html(proof, cards, options.assumedCells || []), text: writer.text(cards) };
  }
  return Object.freeze({ OP, handles: op => op === OP, inspect, analyze: inspect,
    inspectTrace: inspect, render,
    html: (proof, trace, options) => render(proof, trace, options)?.html ?? null,
    text: (proof, trace, options) => render(proof, trace, options)?.text ?? null });
});
