/* Reader-facing card for count.domino-known-mine-contact-cap.
 *
 * The card reads the already checked replay record and the board state. It
 * names the known mine that blocks one endpoint, without reading any clue
 * value or reconstructing another rule's proof.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'), require('./proof_core.js'),
      require('./proof_view.js'), require('./proof_domino_known_mine_contact.js'));
  else root.HintProofDominoKnownMineContactView =
    factory(root.HintEngine, root.HintProofCore, root.HintProofView,
      root.HintProofDominoKnownMineContact);
})(typeof self !== 'undefined' ? self : this,
  function (E, Core, View, Contact) {
    'use strict';

    const OP = Contact.OPERATOR;
    const { UNK, SAFE, MINE } = Core;
    const fail = message => { throw new Error('[D] 已知雷接触图卡：' + message); };
    const handles = op => op === OP;
    const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
    const stable = value => value === null || typeof value !== 'object' ? JSON.stringify(value)
      : Array.isArray(value) ? '[' + value.map(stable).join(',') + ']'
        : '{' + Object.keys(value).sort().map(key =>
          JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
    const same = (a, b) => stable(a) === stable(b);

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
        before, after, scope: entry.scope || 'root',
      };
    }

    function analyze(proof, entry) {
      if (!entry || !entry.step || !handles(entry.step.op)) return null;
      const info = contextOf(proof, entry);
      const step = entry.step;
      if (!plain(step.args) || Object.keys(step.args).length ||
          !Array.isArray(step.children) || step.children.length ||
          !Array.isArray(step.premises) || step.premises.length ||
          !Array.isArray(entry.premises) || entry.premises.length ||
          !Array.isArray(step.claims) || step.claims.length !== 1)
        fail('已知雷接触步骤结构无效');

      const snap = {
        st: info.before.slice(),
        facts: [],
        scope: info.scope,
        version: 2,
      };
      const checked = Contact.check(info.ctx, snap, {
        step,
        claims: step.claims.map(claim => ({ id: claim.id, prop: structuredClone(claim.prop) })),
        premises: [],
      });
      if (!checked) fail('真实重放记录未通过独立已知雷接触检查');
      const inspected = Contact.inspect(info.ctx, snap, step.claims[0].prop);
      if (!inspected) fail('无法从未知相邻对重算出接触的已知雷');
      if (!same(info.before, info.after)) fail('发布至多一雷事实不应改变盘面格值');

      const claim = step.claims[0];
      return {
        op: OP, before: info.before, after: info.after,
        conclusion: claim.prop.body,
        cells: inspected.cells.slice(),
        endpoint: inspected.endpoint,
        other: inspected.other,
        mine: inspected.mine,
        support: [inspected.cells[0], inspected.cells[1], inspected.mine],
      };
    }

    function cardText(api, info) {
      const A = api.letter(info.endpoint);
      const B = api.letter(info.other);
      const M = api.letter(info.mine);
      return {
        title: `${api.letter(info.cells[0])}、${api.letter(info.cells[1])}中至多一颗雷`,
        text: [
          `已知${M}是雷，而且${A}与${M}上下左右相邻，所以${A}若是雷，就只能与${M}做雷搭档。`,
          `${B}与${A}上下左右相邻；若${A}是雷，${B}便不能再同时成为雷。`,
          `所以${api.group(info.cells)}中至多有一颗雷。` +
            `通用关系见${api.wiki('domino-known-mine-contact', '贴着已知雷的两格不能同为雷')}。`,
        ],
      };
    }

    function assertCard(rendered, info) {
      if (!same(Array.from(rendered.after), info.after))
        fail('图卡后的状态与重放结果不符');
      for (const cell of info.support)
        if (!rendered.opts.letters.has(cell))
          fail('相关格缺少单格字母');
      if (!rendered.opts.regionColors.has(info.cells[0]) ||
          !rendered.opts.regionColors.has(info.cells[1]))
        fail('至多一雷的两格没有共同区域颜色');
      if (rendered.references.clues.length)
        fail('已知雷接触卡不得引用数字线索');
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
        css: 'punified-card pd-domino-known-mine-contact',
        describe: api => cardText(api, analysis),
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
