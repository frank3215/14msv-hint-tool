/* Reader-facing card for count.domino-partner-exclusion.
 *
 * The card cites the already published implication and renders the new
 * at-most-one pair through the shared proofwriter. It never re-reads a clue
 * value or reconstructs the implication's provenance.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'), require('./proof_core.js'),
      require('./proof_view.js'), require('./proof_domino_partner_exclusion.js'));
  else root.HintProofDominoPartnerExclusionView =
    factory(root.HintEngine, root.HintProofCore, root.HintProofView,
      root.HintProofDominoPartnerExclusion);
})(typeof self !== 'undefined' ? self : this,
  function (E, Core, View, Exclusion) {
    'use strict';

    const OP = Exclusion.OPERATOR;
    const { UNK, SAFE, MINE } = Core;
    const fail = message => { throw new Error('[D] 搭档排斥图卡：' + message); };
    const handles = op => op === OP;
    const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
    const stable = value => value === null || typeof value !== 'object' ? JSON.stringify(value)
      : Array.isArray(value) ? '[' + value.map(stable).join(',') + ']'
        : '{' + Object.keys(value).sort().map(key =>
          JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
    const same = (a, b) => stable(a) === stable(b);
    const sorted = cells => cells.slice().sort((a, b) => a - b);
    const canonicalRef = ref => {
      if (!plain(ref) || Object.keys(ref).some(key => !['kind', 'scope', 'id'].includes(key)))
        return null;
      if (ref.kind !== undefined && ref.kind !== 'prop') return null;
      if (typeof ref.scope !== 'string' || !Number.isSafeInteger(ref.id) || ref.id < 1) return null;
      return { kind: 'prop', scope: ref.scope, id: ref.id };
    };

    function validState(cells, n) {
      return Array.isArray(cells) && cells.length === n &&
        cells.every(value => value === UNK || value === SAFE || value === MINE);
    }

    function contextOf(proof, entry) {
      if (!proof || proof.version !== 2 || proof.domino !== true)
        fail('只支持已校验的 [D] 直接证明');
      const N = proof.N, n = N * N;
      if (!Number.isInteger(N) || N < 1 || !Core.validRows(N, proof.rows))
        fail('盘面行无效');
      const initial = Array.from(Core.parseRows(N, proof.rows));
      const before = Array.from(entry?.before || []);
      const after = Array.from(entry?.after || []);
      if (!validState(before, n) || !validState(after, n))
        fail('重放前后状态无效');
      for (let cell = 0; cell < n; cell++)
        if (initial[cell] !== UNK && before[cell] !== initial[cell])
          fail('重放前状态与盘面事实不符');
      return {
        ctx: { ...proof, N, n, rows: proof.rows.slice(), facts: initial,
          domino: true, version: 2 },
        before, after, initial, scope: entry.scope || 'root',
      };
    }

    function analyze(proof, entry) {
      if (!entry || !entry.step || !handles(entry.step.op)) return null;
      const info = contextOf(proof, entry);
      const step = entry.step;
      if (!plain(step.args) || Object.keys(step.args).length ||
          !Array.isArray(step.children) || step.children.length ||
          !Array.isArray(step.premises) || step.premises.length !== 1 ||
          !Array.isArray(entry.premises) || entry.premises.length !== 1 ||
          !Array.isArray(step.claims) || step.claims.length !== 1)
        fail('搭档排斥步骤结构无效');

      const published = entry.premises[0];
      const ref = published?.ref || {};
      const publishedProp = published?.prop ||
        (published?.fact?.theory === 'implication' ? published.fact : null);
      if (!plain(ref) || !plain(publishedProp)) fail('重放记录缺少已发表的搭档关系');
      const premiseRef = canonicalRef(ref);
      const rawRef = canonicalRef(step.premises[0]);
      if (!premiseRef || !rawRef || !same(premiseRef, rawRef))
        fail('步骤前提与重放解析出的已发表关系不一致');
      if (premiseRef.scope !== info.scope &&
          !info.scope.startsWith(premiseRef.scope + '/'))
        fail('重放记录引用了当前作用域不可见的来源');
      const fact = {
        kind: 'prop', scope: premiseRef.scope, id: premiseRef.id,
        content: structuredClone(publishedProp),
      };
      const snap = {
        st: info.before.slice(),
        facts: [fact],
        scope: info.scope, version: 2,
      };
      const checked = Exclusion.check(info.ctx, snap, {
        step,
        claims: step.claims.map(claim => ({ id: claim.id, prop: structuredClone(claim.prop) })),
        premises: [structuredClone({ ...published, prop: publishedProp })],
      });
      if (!checked) fail('真实重放记录未通过独立搭档排斥检查');
      if (!same(info.before, info.after))
        fail('发布至多一雷事实不应改变盘面格值');

      const implication = publishedProp.body;
      const x = implication.when.cell, y = implication.then.cell;
      const claim = step.claims[0];
      const cells = sorted(claim.prop.body.cells);
      const z = cells.find(cell => cell !== x);
      const outcomes = step.claims.map(item => {
        const pair = sorted(item.prop.body.cells);
        return { cells: pair, other: pair.find(cell => cell !== x) };
      });
      return {
        op: OP, before: info.before, after: info.after,
        target: { cell: x, value: 1 }, conclusion: claim.prop.body,
        x, y, z, cells, outcomes,
        premiseRef,
        premiseProp: structuredClone(publishedProp),
        support: [x, y, z],
      };
    }

    function citation(reference, ref) {
      if (typeof reference !== 'function') return '前面的结论';
      const text = reference(structuredClone(ref));
      if (text == null || !String(text).trim())
        fail('reference 回调必须返回非空前置结论引用');
      return String(text);
    }

    function cardText(api, info, reference) {
      const X = api.letter(info.x), Y = api.letter(info.y), Z = api.letter(info.z);
      const cited = citation(reference, info.premiseRef);
      const pair = info.cells.map(cell => api.letter(cell)).join('、');
      return {
        title: `${pair}中至多一颗雷`,
        text: [
          `由${cited}，${X}若是雷，${Y}一定也是雷。`,
          `${X}和${Y}上下左右相邻，所以${X}若是雷，就只能与${Y}做雷搭档；在这种情形下，${Y}也只能以${X}为雷搭档。`,
          `${Z}与${X}或${Y}上下左右相邻；因此${X}与${Z}不能同时是雷。`,
          `所以${api.group(info.cells)}中至多一颗雷。` +
            `通用关系见${api.wiki('domino-partner-exclusion', 'A 的搭档只能是 B，旁格不能与 A 同为雷')}。`,
        ],
      };
    }

    function assertCard(rendered, info) {
      if (!same(Array.from(rendered.after), info.after))
        fail('图卡后的状态与重放结果不符');
      for (const cell of info.support)
        if (!rendered.opts.letters.has(cell))
          fail('相关格缺少单格字母');
      if (!rendered.opts.regionColors.has(info.x) ||
          !rendered.opts.regionColors.has(info.z))
        fail('至多一雷的两格没有共同区域颜色');
      if (rendered.references.clues.length)
        fail('搭档排斥卡不得重新引用数字线索');
    }

    function card(proof, entry, options = {}) {
      const analysis = analyze(proof, entry);
      if (!analysis) return null;
      const number = Number.isInteger(options.number) ? options.number :
        Number.isInteger(entry.index) ? entry.index + 1 : 1;
      const writer = options.writer || View.createProofWriter(proof);
      const rendered = writer.card({
        number,
        before: analysis.before.slice(),
        conclusions: [],
        reserved: [{ cells: analysis.cells.slice(), color: 'blue' }],
        css: 'punified-card pd-domino-partner-exclusion',
        describe: api => cardText(api, analysis, options.reference),
      });
      assertCard(rendered, analysis);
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
      let next = Number.isInteger(options.number) ? options.number : null;
      for (const entry of entries) {
        if (!entry?.step || !handles(entry.step.op)) continue;
        const number = next !== null ? next++ :
          Number.isInteger(entry.index) ? entry.index + 1 : items.length + 1;
        const built = card(proof, entry, { ...options, number, writer });
        items.push({
          number, op: OP, analysis: built.analysis, card: built.card,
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

    function html(proof, traceOrEntries, options = {}) {
      return render(proof, traceOrEntries, options).html;
    }

    function text(proof, traceOrEntries, options = {}) {
      return render(proof, traceOrEntries, options).text;
    }

    return Object.freeze({
      OP, handles, inspect: analyze, card, renderStep, renderTrace,
      render, html, text,
    });
  });
