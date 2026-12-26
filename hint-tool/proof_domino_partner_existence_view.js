/* Reader-facing cards for proofs containing count.domino-partner-existence.
 *
 * Primary card: cites the already checked count-positive premise A and
 * explains, from the board state and [D], that every locally feasible partner
 * of every x in A\B lies in B and therefore B has at least one mine.  It never
 * reads any clue value, total, or source number for B and never treats the
 * proof goal as the conclusion.  The card links to the unified Wiki anchor
 * 'domino-partner-cover-positive' (rule name '雷对经过蓝区'); this product
 * clone does not edit proof-wiki.html, so local anchor integration is pending.
 *
 * Scope-limited companion rendering (only when the proof contains the new
 * operator, otherwise card() returns null so existing views remain in charge):
 * - count.domino-known-mine-contact-cap: direct wording for the first card of
 *   the original 4-step chain, without conditional/refutation phrasing.
 * - bool.unique-intersection: final card linked to the new atom fact, naming
 *   target A and only the clue's '另外两个未知格'/'另外一格' (no coordinates).
 *
 * Module interface (UMD):
 *   Node:    module.exports = factory(require('./engine.js'),
 *              require('./proof_core.js'), require('./proof_view.js'),
 *              require('./proof_domino_partner_existence.js'),
 *              require('./proof_domino_known_mine_contact.js'))
 *   Browser: root.HintProofDominoPartnerExistenceView =
 *              factory(root.HintEngine, root.HintProofCore, root.HintProofView,
 *                root.HintProofDominoPartnerExistence,
 *                root.HintProofDominoKnownMineContact)
 * Exports: OP, handles, inspect, card, renderStep, renderTrace, render, html,
 *          text, cardText
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'), require('./proof_core.js'),
      require('./proof_view.js'), require('./proof_domino_partner_existence.js'),
      require('./proof_domino_known_mine_contact.js'));
  else root.HintProofDominoPartnerExistenceView =
    factory(root.HintEngine, root.HintProofCore, root.HintProofView,
      root.HintProofDominoPartnerExistence, root.HintProofDominoKnownMineContact);
})(typeof self !== 'undefined' ? self : this,
  function (E, Core, View, Partner, Contact) {
    'use strict';

    const OP = Partner.OPERATOR;
    const CONTACT_OP = Contact.OPERATOR;
    const UNIQUE_OP = 'bool.unique-intersection';
    const { UNK, SAFE, MINE } = Core;
    const fail = message => { throw new Error('[D] 搭档边覆盖图卡：' + message); };
    const handles = op => op === OP || op === CONTACT_OP || op === UNIQUE_OP;
    const proofHasNew = proof => {
      const visit = node => {
        if (!node || typeof node !== 'object') return false;
        for (const step of node.steps || []) {
          if (step?.op === OP) return true;
          if (Array.isArray(step?.children) && step.children.some(visit)) return true;
          if (step?.rule?.cases?.some(item => visit(item?.node))) return true;
          if (visit(step?.proof) || visit(step?.subproof)) return true;
        }
        return false;
      };
      return visit(proof?.root) || visit({ steps: proof?.steps });
    };
    const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
    const stable = value => value === null || typeof value !== 'object' ? JSON.stringify(value)
      : Array.isArray(value) ? '[' + value.map(stable).join(',') + ']'
        : '{' + Object.keys(value).sort().map(key =>
          JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
    const same = (a, b) => stable(a) === stable(b);
    const sorted = cells => cells.slice().sort((a, b) => a - b);

    function validState(cells, n) {
      return Array.isArray(cells) && cells.length === n &&
        cells.every(value => value === UNK || value === SAFE || value === MINE);
    }

    function canonicalRef(ref) {
      if (!plain(ref) || Object.keys(ref).some(key => !['kind', 'scope', 'id'].includes(key)))
        return null;
      if (ref.kind !== undefined && ref.kind !== 'prop') return null;
      if (typeof ref.scope !== 'string' || !Number.isSafeInteger(ref.id) || ref.id < 1) return null;
      return { kind: 'prop', scope: ref.scope, id: ref.id };
    }

    function clarifyRef(ref) {
      if (!plain(ref)) return null;
      if (ref.kind === 'clue') {
        if (Object.keys(ref).some(key => !['kind', 'cell'].includes(key)) || !Number.isInteger(ref.cell))
          return null;
        return { kind: 'clue', cell: ref.cell };
      }
      return canonicalRef(ref);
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

    function analyzePartner(proof, entry) {
      if (!entry || !entry.step || entry.step.op !== OP) return null;
      const info = contextOf(proof, entry);
      const step = entry.step;
      if (!plain(step.args) || Object.keys(step.args).length ||
          !Array.isArray(step.children) || step.children.length ||
          !Array.isArray(step.premises) || step.premises.length !== 1 ||
          !Array.isArray(entry.premises) || entry.premises.length !== 1 ||
          !Array.isArray(step.claims) || step.claims.length !== 1)
        fail('搭档边覆盖步骤结构无效');

      const published = entry.premises[0];
      const ref = canonicalRef(published?.ref);
      const rawRef = canonicalRef(step.premises[0]);
      if (!ref || !rawRef || !same(ref, rawRef))
        fail('步骤前提与重放解析出的已发表计数事实不一致');
      if (ref.scope !== info.scope && !info.scope.startsWith(ref.scope + '/'))
        fail('重放记录引用了当前作用域不可见的来源');
      const publishedProp = published?.prop;
      const publishedFact = published?.fact;
      if (!plain(publishedProp) || publishedProp.theory !== 'count' || !plain(publishedProp.body) ||
          !plain(publishedFact))
        fail('重放记录缺少已发表的计数事实');
      const fact = structuredClone(publishedFact);
      const factProp = structuredClone(publishedProp);
      const premise = { ref, prop: factProp, fact };
      const snap = {
        st: info.before.slice(),
        facts: [{ kind: 'prop', scope: ref.scope, id: ref.id, content: factProp }],
        scope: info.scope, version: 2,
      };
      const checked = Partner.check(info.ctx, snap, {
        step,
        claims: step.claims.map(claim => ({ id: claim.id, prop: structuredClone(claim.prop) })),
        premises: [premise],
      });
      if (!checked) fail('真实重放记录未通过独立搭档边覆盖检查');
      if (!same(info.before, info.after))
        fail('发布蓝区至少一雷事实不应改变盘面格值');

      const rawClaim = step.claims[0];
      const A = sorted(fact.cells);
      const B = sorted(rawClaim.prop.body.cells);
      const outside = A.filter(cell => !B.includes(cell));
      const rows = outside.map(x => {
        const partners = Partner.feasiblePartners(info.before, info.ctx.N, x);
        if (!partners) fail('无法从未知格局部的正交邻格重算出可行搭档');
        if (!partners.every(y => B.includes(y))) fail('可行搭档没有全部落在 B 中');
        return { x, partners: sorted(partners) };
      });
      return {
        op: OP, before: info.before, after: info.after,
        A, B, outside, rows,
        conclusion: structuredClone(rawClaim.prop.body),
        premiseRef: ref,
        premiseProp: factProp,
        premiseFact: fact,
        support: [...new Set([...A, ...rows.flatMap(row => row.partners)])],
      };
    }

    function analyzeContact(proof, entry) {
      if (!entry || !entry.step || entry.step.op !== CONTACT_OP) return null;
      if (!proofHasNew(proof)) return null;
      const info = contextOf(proof, entry);
      const step = entry.step;
      if (!plain(step.args) || Object.keys(step.args).length ||
          !Array.isArray(step.children) || step.children.length ||
          !Array.isArray(step.premises) || step.premises.length ||
          !Array.isArray(entry.premises) || entry.premises.length ||
          !Array.isArray(step.claims) || step.claims.length !== 1)
        fail('已知雷接触步骤结构无效');
      const snap = { st: info.before.slice(), facts: [], scope: info.scope, version: 2 };
      const checked = Contact.check(info.ctx, snap, {
        step,
        claims: step.claims.map(claim => ({ id: claim.id, prop: structuredClone(claim.prop) })),
        premises: [],
      });
      if (!checked) fail('真实重放记录未通过独立已知雷接触检查');
      const claim = step.claims[0];
      const inspected = Contact.inspect(info.ctx, snap, structuredClone(claim.prop));
      if (!inspected) fail('无法从未知相邻对重算出接触的已知雷');
      if (!same(info.before, info.after)) fail('发布至多一雷事实不应改变盘面格值');
      return {
        kind: 'contact-cap', op: CONTACT_OP,
        before: info.before, after: info.after,
        conclusion: structuredClone(claim.prop.body),
        cells: inspected.cells.slice(),
        endpoint: inspected.endpoint,
        other: inspected.other,
        mine: inspected.mine,
        support: [inspected.cells[0], inspected.cells[1], inspected.mine],
      };
    }


    function uniqueIntersectionCore(facts, v) {
      if (![0, 1].includes(v) || !Array.isArray(facts) || facts.length < 2 ||
          facts.some(fact => !fact || !Array.isArray(fact.cells) || !fact.cells.length)) return null;
      const [whole, ...parts] = facts;
      if (whole.side !== 'exact' || whole.value !== (v ? 1 : whole.cells.length - 1)) return null;
      const domain = new Set(whole.cells);
      if (parts.some(fact => !fact.cells.every(cell => domain.has(cell)) ||
          !(v ? fact.side !== 'max' && fact.value >= 1 : fact.side !== 'min' && fact.value < fact.cells.length))) return null;
      const common = whole.cells.filter(cell => parts.every(part => part.cells.includes(cell)));
      if (!common.length) return null;
      return {
        common,
        items: whole.cells.flatMap(cell => common.includes(cell) ?
          (common.length === 1 ? [{ cell, val: v }] : []) : [{ cell, val: 1 - v }]),
      };
    }

    function findNewClaim(proof, ref) {
      const wanted = canonicalRef(ref);
      if (!wanted) return null;
      let found = null;
      const visit = node => {
        if (!node || typeof node !== 'object' || found) return;
        for (const step of node.steps || []) {
          if (step?.op === OP && Array.isArray(step.claims)) {
            for (const claim of step.claims) {
              if (claim?.id !== wanted.id) continue;
              const prop = claim.prop;
              if (plain(prop) && prop.theory === 'count' && plain(prop.body) &&
                  prop.body.side === 'min' && prop.body.value === 1) {
                found = prop.body;
                return;
              }
            }
          }
          if (Array.isArray(step?.children)) step.children.forEach(visit);
          if (step?.rule?.cases) step.rule.cases.forEach(item => visit(item?.node));
          if (step?.proof) visit(step.proof);
          if (step?.subproof) visit(step.subproof);
        }
      };
      visit(proof?.root);
      return found;
    }

    function analyzeUnique(proof, entry) {
      if (!entry || !entry.step || entry.step.op !== UNIQUE_OP) return null;
      if (!proofHasNew(proof)) return null;
      const info = contextOf(proof, entry);
      const step = entry.step;
      if (!plain(step.args) || Object.keys(step.args).length !== 1 || step.args.val !== 1 ||
          !Array.isArray(step.children) || step.children.length ||
          !Array.isArray(step.premises) || step.premises.length !== 2 ||
          !Array.isArray(entry.premises) || entry.premises.length !== 2 ||
          !Array.isArray(step.claims) || !step.claims.length)
        return null;
      const published = entry.premises;
      const refs = step.premises.map(clarifyRef);
      if (refs.some(ref => !ref) || refs[1].kind !== 'prop') return null;
      if (!same(refs[0], clarifyRef(published[0]?.ref)) || !same(refs[1], clarifyRef(published[1]?.ref)))
        fail('唯一交集步骤的前提与重放解析不一致');
      if (refs[1].scope !== info.scope && !info.scope.startsWith(refs[1].scope + '/')) return null;
      const newBody = findNewClaim(proof, refs[1]);
      if (!newBody) return null;
      const wholeFact = published[0]?.fact;
      const partFact = published[1]?.fact;
      if (!plain(wholeFact) || !plain(partFact)) fail('唯一交集步骤缺少已重放计数事实');
      const wholeMines = wholeFact.cells.filter(cell => info.before[cell] === MINE).length;
      const wholeCells = sorted(wholeFact.cells.filter(cell => info.before[cell] === UNK));
      const wholeValue = wholeFact.value - wholeMines;
      if (wholeFact.side !== 'exact' || wholeValue !== 1 ||
          wholeCells.length !== wholeFact.cells.filter(cell => info.before[cell] !== SAFE).length)
        return null;
      const B = sorted(newBody.cells);
      const Bfact = { cells: B, side: 'min', value: 1 };
      if (!B.every(cell => wholeCells.includes(cell)) ||
          !B.every(cell => info.before[cell] === UNK) ||
          !partFact.cells.every(cell => info.before[cell] === UNK) ||
          !same(sorted(partFact.cells), B) || partFact.side !== 'min' || partFact.value !== 1)
        return null;
      const result = uniqueIntersectionCore([
        { cells: wholeCells, side: 'exact', value: 1 }, Bfact,
      ], 1);
      if (!result || !result.items.length) return null;
      const claimed = step.claims.map(claim => {
        const prop = plain(claim.prop) ? claim.prop : null;
        if (!prop || prop.theory !== 'bool' || !plain(prop.body)) fail('唯一交集结论不是格状态');
        return { cell: prop.body.cell, val: prop.body.val };
      }).sort((a, b) => a.cell - b.cell || a.val - b.val);
      const expected = result.items.slice().sort((a, b) => a.cell - b.cell || a.val - b.val);
      if (!same(claimed, expected)) return null;
      if (!same(info.before, info.after) && !expected.every(item => info.after[item.cell] === item.val))
        fail('唯一交集步骤后的状态与重放结果不符');
      for (let cell = 0; cell < info.before.length; cell++) {
        if (info.before[cell] !== UNK && info.before[cell] !== info.after[cell])
          fail('唯一交集步骤改动了此前已知格');
        if (info.before[cell] === UNK && info.after[cell] !== info.before[cell] &&
            !expected.some(item => item.cell === cell && item.val === info.after[cell]))
          fail('唯一交集步骤改动了结论之外的未知格');
      }
      const targetCell = proof.target?.cell;
      if (!Number.isInteger(targetCell) || !expected.some(item => item.cell === targetCell && item.val === SAFE))
        return null;
      const otherUnknown = wholeCells.filter(cell => !B.includes(cell) && cell !== targetCell);
      return {
        kind: 'unique-intersection', op: UNIQUE_OP,
        before: info.before, after: info.after,
        targetCell, wholeCells, B, otherUnknown,
        clueRef: published[0]?.ref || null,
        newRef: refs[1],
        conclusion: { cells: expected },
        support: wholeCells.slice(),
      };
    }

    function analyze(proof, entry) {
      if (!entry || !entry.step) return null;
      if (entry.step.op === OP) return analyzePartner(proof, entry);
      if (entry.step.op === CONTACT_OP) return analyzeContact(proof, entry);
      if (entry.step.op === UNIQUE_OP) return analyzeUnique(proof, entry);
      return null;
    }

    function citation(reference, ref) {
      if (typeof reference !== 'function') return '前面的结论';
      const text = reference(structuredClone(ref));
      if (text == null || !String(text).trim())
        fail('reference 回调必须返回非空前置结论引用');
      return String(text);
    }

    function cardText(api, info, reference) {
      const cited = citation(reference, info.premiseRef);
      const groupA = api.group(info.A);
      const groupB = api.group(info.B);
      const lines = [
        `由${cited}，${groupA}中至少有一颗雷。`,
        `按 [D]，每颗雷有一个上下左右相邻的雷搭档，所以已有一对相邻的雷经过${groupA}。`,
      ];
      for (const row of info.rows) {
        const X = api.cell(row.x);
        const partners = row.partners.length
          ? `（${row.partners.map(cell => api.cell(cell)).join('、')}）`
          : '';
        lines.push(row.partners.length
          ? `${X}的可行搭档都在${groupB}里${partners}。`
          : `${X}没有可行搭档。`);
      }
      if (info.rows.length)
        lines.push(`这些格其余的正交邻格都已翻开安全，或贴着已知雷、已有搭档关系，不能作搭档。`);
      lines.push(`所以经过${groupA}的所有可能雷对都经过${groupB}；已有一对经过${groupA}的雷，因此${groupB}中至少有一颗雷。` +
        `通用关系见${api.wiki('domino-partner-cover-positive', '雷对经过蓝区')}。`);
      return {
        title: `${groupB}中至少有一颗雷`,
        text: lines,
      };
    }

    function assertCard(rendered, info) {
      if (!same(Array.from(rendered.after), info.after))
        fail('图卡后的状态与重放结果不符');
      for (const row of info.rows) {
        if (!rendered.opts.letters.has(row.x))
          fail('A\\B 中的格缺少单格字母');
        for (const y of row.partners)
          if (!rendered.opts.letters.has(y))
            fail('可行搭档格缺少单格字母');
      }
      if (info.B.length > 1) {
        for (const cell of info.B)
          if (!rendered.opts.regionColors.has(cell))
            fail('B 中的格缺少区域颜色');
      }
      if (rendered.references.clues.length)
        fail('搭档边覆盖卡不得引用数字线索');
    }

    function cardPartner(proof, entry, options = {}) {
      const analysis = analyzePartner(proof, entry);
      if (!analysis) return null;
      const number = Number.isInteger(options.number) ? options.number :
        Number.isInteger(entry.index) ? entry.index + 1 : 1;
      const writer = options.writer || View.createProofWriter(proof);
      const rendered = writer.card({
        number,
        before: analysis.before.slice(),
        conclusions: [],
        reserved: [{ cells: analysis.B.slice(), color: 'blue' }],
        css: 'punified-card pd-domino-partner-existence',
        describe: api => cardText(api, analysis, options.reference),
      });
      assertCard(rendered, analysis);
      return { analysis, card: rendered, writer };
    }

    function contactCardText(api, info) {
      const endpoint = api.letter(info.endpoint);
      const other = api.letter(info.other);
      const mine = api.letter(info.mine);
      return {
        title: `${api.letter(info.cells[0])}、${api.letter(info.cells[1])}中至多一颗雷`,
        text: [
          `${mine}是已知雷，并与${endpoint}上下左右相邻；${other}与${endpoint}上下左右相邻。`,
          `按 [D]，每颗雷只有唯一一个上下左右相邻的雷搭档；${endpoint}的雷搭档只能是${mine}，所以${endpoint}、${other}不能同时为雷。`,
          `所以${api.group(info.cells)}中至多有一颗雷。` +
            `通用关系见${api.wiki('domino-known-mine-contact', '贴着已知雷的两格不能同为雷')}。`,
        ],
      };
    }

    function assertContactCard(rendered, info) {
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

    function cardContact(proof, entry, options = {}) {
      const analysis = analyzeContact(proof, entry);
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
        describe: api => contactCardText(api, analysis),
      });
      assertContactCard(rendered, analysis);
      return { analysis, card: rendered, writer };
    }

    function uniqueCardText(api, info, reference) {
      const A = api.letter(info.targetCell);
      const B = api.group(info.B);
      let clueSource;
      if (info.clueRef?.kind === 'clue') clueSource = api.clue(info.clueRef.cell);
      else clueSource = citation(reference, info.clueRef);
      const citedB = citation(reference, info.newRef);
      const extra = info.otherUnknown.length === 1 ? '另外一格'
        : info.otherUnknown.length === 2 ? '另外两个未知格'
          : info.otherUnknown.length ? `另外${info.otherUnknown.length}个未知格` : '';
      const text = [
        `由${clueSource}，${B}、${A}${extra ? '和' + extra : ''}合起来恰有 1 颗雷。`,
        `由${citedB}，${B}中至少有一颗雷。`,
        `所以${B}以外的未知格都为空：${A}为空${extra ? `，${extra}也为空` : ''}。`,
        `因此${A}为空。`,
      ];
      return { title: `${A}为空`, text };
    }

    function assertUniqueCard(rendered, info) {
      if (!same(Array.from(rendered.after), info.after))
        fail('图卡后的状态与重放结果不符');
      if (!rendered.opts.letters.has(info.targetCell))
        fail('目标格缺少固定字母');
      for (const cell of info.B)
        if (info.B.length > 1 && !rendered.opts.regionColors.has(cell))
          fail('B 中的格缺少区域颜色');
    }

    function cardUnique(proof, entry, options = {}) {
      const analysis = analyzeUnique(proof, entry);
      if (!analysis) return null;
      const number = Number.isInteger(options.number) ? options.number :
        Number.isInteger(entry.index) ? entry.index + 1 : 1;
      const writer = options.writer || View.createProofWriter(proof);
      const rendered = writer.card({
        number,
        before: analysis.before.slice(),
        conclusions: analysis.conclusion.cells.map(item => ({ cell: item.cell, val: item.val })),
        reserved: [{ cells: analysis.B.slice(), color: 'blue' }],
        css: 'punified-card px-unique-intersection',
        describe: api => uniqueCardText(api, analysis, options.reference),
      });
      assertUniqueCard(rendered, analysis);
      return { analysis, card: rendered, writer };
    }

    function card(proof, entry, options = {}) {
      if (!entry || !entry.step) return null;
      if (entry.step.op === OP) return cardPartner(proof, entry, options);
      if (entry.step.op === CONTACT_OP) return cardContact(proof, entry, options);
      if (entry.step.op === UNIQUE_OP) return cardUnique(proof, entry, options);
      return null;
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
          number, op: entry.step.op, analysis: built.analysis, card: built.card,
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
      render, html, text, cardText,
    });
  });
