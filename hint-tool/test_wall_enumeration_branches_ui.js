'use strict';

// Narrow acceptance for the [W] branch-card presentation of both enumeration
// views: the nb07 compact local window elimination (wall-unit) and the
// wall-chain projected enumeration.  Math certificates, targets, evidence and
// the complete inspect/API metadata are unchanged; only the human rendering
// changed from a truth table / flat listing to independent open <details>
// branch cards with a shared facts card and a merged conclusion card.
//
// Run: node hint-tool/test_wall_enumeration_branches_ui.js

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const { chromium } = require('playwright');

const P = require('./prover.js');
const Audit = require('./scan_proof_audit.js');
const Core = require('./proof_core.js');
const Wall = require('./proof_wall_enumeration_view.js');
const Projected = require('./proof_wall_projected_enumeration_view.js');
const WallFixture = require('./pattern_cases/basic-next-w-local-enumeration.js');
const ProjectedFixture = require('./pattern_cases/wall-projected-enumeration.js');

const stripHtml = value => String(value).replace(/<[^>]*>/g, '');
const normalize = value => stripHtml(value).replace(/\s+/g, ' ').trim();

function branchBlocks(html) {
  return [...String(html).matchAll(
    /<details class="proof-branch" open data-proof-branch="(\d+)" data-branch-status="([^"]+)"[^>]*>([\s\S]*?)<\/details>/g,
  )].map(match => ({
    index: Number(match[1]),
    status: match[2],
    html: match[3],
  }));
}

function cellMarkup(html, N, cell) {
  const r = Math.floor(cell / N) + 1, c = cell % N + 1;
  const match = String(html).match(new RegExp(
    `<div class="([^"]*)" style="grid-row:${r};grid-column:${c}[^"]*">([\\s\\S]*?)</div>`));
  return match ? { cls: match[1], inner: match[2] } : null;
}

function branchTitle(block) {
  const match = block.html.match(
    /<b class="proof-branch-title"[^>]*>([\s\S]*?)<\/b><br>/);
  return match ? normalize(match[1]) : '';
}

function branchSummary(block) {
  const match = block.html.match(
    /<summary class="proof-branch-label"[^>]*>([\s\S]*?)<\/summary>/);
  return match ? normalize(match[1]) : '';
}

function assertCommon(html, text, N, targetCell, expectedBranches) {
  assert(!/<table\b|pwall-proj-table/.test(html), 'branch cards never use a table');
  assert(!/共有 \d+ 种雷空组合|全部雷空组合|初始第 \d+ 种|(?:^|\s)方案\s+[A-Z]/.test(text),
    'no 2^focus truth-table narrative');
  assert.equal((html.match(/data-proof-number="/g) || []).length, 3,
    'three top-level writer cards remain');
  assert.equal((html.match(/class="pstep /g) || []).length,
    3 + (html.includes('poverview') ? 1 : 0),
    'branch cards are not counted as top-level pstep cards');
  const blocks = branchBlocks(html);
  assert.equal(blocks.length, expectedBranches);
  assert.deepEqual(blocks.map(block => block.index),
    Array.from({ length: expectedBranches }, (_, i) => i + 1));
  assert(blocks.every(block => block.html.includes('class="proof-branch-card"')));
  assert(blocks.every(block => block.html.includes('class="proof-branch-fig"')));
  assert(blocks.every(block => block.html.includes('class="proof-branch-label"')));
  assert(blocks.every(block => block.html.includes('class="proof-branch-title"')));
  for (const block of blocks) {
    assert.equal((block.html.match(/class="pfig"/g) || []).length, 1,
      'each branch has one independent board figure');
    assert.equal((block.html.match(/class="pc /g) || []).length, N * N,
      'each branch figure is a complete board');
    const target = cellMarkup(block.html, N, targetCell);
    assert(target, 'branch figure contains the target cell');
    assert(target.inner.includes('<span class="pbadge">A</span>'),
      'target letter A is fixed in every branch figure');
    assert((block.html.match(/assumed/g) || []).length >= 1,
      'branch assumption cells are marked assumed, not globally known');
    assert(branchTitle(block).length > 0);
    assert(branchSummary(block).length > 0);
    assert(/设|假设|假定|是雷|是空/.test(branchSummary(block)),
      'branch opening states the assumed mine/empty positions');
  }
  assert(text.includes('不是整盘完整解') || text.includes('局部'),
    'scope note stays in the merged conclusion card');
  assert(!/原证书|预算|maxFocus|maxModels|2\^|逐op|前提核验|逐种核对|本步留下|机器|投影|wallDomain/.test(text),
    'no implementation or machine wording in human prose');
  assert.equal(/undefined|NaN/.test(html + text), false);
  return blocks;
}

// 1. nb07 compact local window elimination: original and promoted frozen inputs.
for (const [name, input, expected] of [
  ['nb07-original', WallFixture.ORIGINAL_INPUT, {
    N: 5, target: 2, rows: ['....1', '..f..', '..2..', 'bbj..', '.....'],
    evidence: [[7, 22], [12, 2]], statuses: ['kept', 'kept', 'excluded'],
    finalTitle: 'A 是雷；B 是空', summaryCount: 3,
    reasonPhrase: '只成一段长1，违背线索 ①的两段各2',
  }],
  ['nb07-promoted', WallFixture.PROMOTED_INPUT, {
    N: 6, target: 26, rows: ['......', '.?....', '..2...', '..f...', '......', '......'],
    evidence: [[14, 2], [20, 22]], statuses: ['excluded', 'excluded', 'kept', 'kept'],
    finalTitle: 'A 是雷；B、C 都是空', summaryCount: 4,
    reasonPhrase: '只成一段长1，违背线索 ②的两段各2',
  }],
]) {
  const frozen = structuredClone(input);
  assert.deepEqual(frozen.rows, expected.rows);
  assert.equal(frozen.N, expected.N);
  assert.equal(frozen.target.cell, expected.target);
  assert.deepEqual(frozen.evidence.map(item => [item.cell, item.value]), expected.evidence);
  const result = P.proveHint(structuredClone(frozen));
  assert.equal(result.ok, true, `${name}: production proveHint succeeds`);
  assert.deepEqual(frozen, input, `${name}: input is not mutated`);
  assert.equal(P.verifyProof(structuredClone(result.proof)).ok, true,
    `${name}: truthful default proof still replays`);
  const allAvoid = {
    forceEnumeration: true, forceRefutation: false,
    avoidRefutation: true, avoidCases: true, avoidAttention: true,
    avoidImplications: true, avoidArithmetic: true,
  };
  const forced = P.proveHint(structuredClone(frozen), { preferences: allAvoid });
  assert.equal(forced.ok, true, `${name}: forced enumeration still succeeds`);
  assert.deepEqual(forced.proof.selection.unmet,
    ['avoidRefutation', 'avoidCases'],
    `${name}: unmet records real cases/refutation but not false implication`);
  const proof = forced.proof;
  assert.equal(proof.root.steps[0].rule.type, 'wall-unit',
    `${name}: forced enumeration keeps the wall-unit branch cards`);
  assert.equal(proof.target.cell, expected.target);
  assert.deepEqual(proof.rows, expected.rows);
  assert.deepEqual(proof.clues.map(item => [item.cell, item.value]), expected.evidence);
  assert.equal(P.verifyProof(structuredClone(proof)).ok, true);
  const before = Array.from(Core.parseRows(input.N, input.rows, true));
  const analysis = Wall.inspect(proof, before, proof.root.steps[0]);
  assert(analysis, `${name}: complete WallEnumeration metadata exists`);
  assert.equal(analysis.mode, 'compact-window-min-gap');
  assert.equal(analysis.evidence.length, 2);
  assert.equal(analysis.rows.length, expected.summaryCount);
  assert.deepEqual(analysis.rows.map(row => row.status === 'exact' ? 'kept' : 'excluded'),
    expected.statuses);
  assert.equal(analysis.models.length, 2);
  // Visible small enumeration: real enumeration/case/exclusion traits, but
  // complete visible enumeration is not an implication certificate.
  assert.equal(analysis.enumeration, true);
  assert.equal(analysis.classification, 'small-enumeration-candidate');
  assert.equal(analysis.hasCases, true);
  assert.equal(analysis.usesCases, true);
  assert.equal(analysis.usesClassification, true);
  assert.equal(analysis.hasRefutation, true);
  assert.equal(analysis.usesRefutation, true);
  assert.equal(analysis.hasImplications, false);
  assert.equal(analysis.usesImplications, false);
  assert.deepEqual(analysis.implications, []);
  assert.deepEqual(analysis.unmet, ['avoidRefutation', 'avoidCases']);
  const rendered = Wall.render(proof, before, proof.root.steps[0], { first: 1 });
  assert(rendered && rendered.cards.length === 3, `${name}: three top-level cards`);
  assert.equal(rendered.usesClassification, true);
  assert.equal(rendered.usesRefutation, true);
  assert.equal(rendered.usesImplications, false);
  assert.deepEqual(rendered.unmet, ['avoidRefutation', 'avoidCases']);
  const forcedAnalysis = Wall.inspect(forced.proof, before, proof.root.steps[0]);
  assert.deepEqual(forcedAnalysis.unmet, ['avoidRefutation', 'avoidCases']);
  assert.equal(forcedAnalysis.usesImplications, false);
  const forcedRendered = Wall.render(forced.proof, before, proof.root.steps[0], { first: 1 });
  assert.deepEqual(forcedRendered.unmet, ['avoidRefutation', 'avoidCases']);
  assert.equal(rendered.cards[0].after[expected.target], -1);
  assert.equal(rendered.cards[1].after[expected.target], -1);
  assert.equal(rendered.cards[2].after[expected.target], proof.target.value);
  assert.equal(normalize(rendered.cards[2].title), expected.finalTitle);
  const publicHtml = P.renderProofHtml(structuredClone(proof));
  const publicText = P.renderProofText(structuredClone(proof));
  assert.equal(publicText, rendered.text, `${name}: public text is View text`);
  const blocks = assertCommon(publicHtml, publicText, input.N, expected.target,
    expected.summaryCount);
  assert.deepEqual(blocks.map(block => block.status), expected.statuses);
  const text = normalize(publicText);
  assert(text.includes('先从线索 ②这条局部开始') || text.includes('先从线索 ①这条局部开始'),
    `${name}: explains why the fewer-arrangement clue starts`);
  assert(text.includes('所以完整雷位只有'), `${name}: complete starting list is explained once`);
  assert(text.includes(expected.reasonPhrase), `${name}: excluded branch gives concrete clue/run mismatch`);
  assert(blocks.some(block => block.status === 'kept' &&
    branchTitle(block).includes('是雷')),
  `${name}: legal branch states derived mines/empties in its title`);
  for (const block of blocks.filter(item => item.status === 'kept')) {
    const target = cellMarkup(block.html, input.N, expected.target);
    assert.match(target.cls, /\bmine\b/);
    assert.equal(/\bassumed\b/.test(target.cls), false,
      `${name}: derived target is not marked as the branch assumption`);
    assert(block.html.includes('safe') && block.html.includes('new'),
      `${name}: legal branch shows derived empty cells`);
  }
  const audit = Audit.auditProof(structuredClone(input), forced);
  assert.equal(audit.classification, 'small-enumeration-candidate');
  assert.equal(audit.renderedCardCount, 3);
  assert.deepEqual(audit.unmet, ['avoidRefutation', 'avoidCases']);
  console.log(`PASS ${name}: ${blocks.length} independent branch cards · target A fixed · ` +
    `all ${analysis.anchorWindows.length} starting arrangements covered`);
}

// 2. wall-chain projected enumeration: original 8-scheme example and promoted
// four-clue example.  The visible presentation is two structural branches
// (kept target value / excluded target value), not the old 8/16-row table.
for (const [name, input, expected] of [
  ['projected-original', ProjectedFixture.ORIGINAL.input, {
    N: 7, target: 15, statuses: ['kept', 'excluded'], initial: 8, final: 3,
    keptTitle: 'A 是雷可以成立，B、C 无需再猜。',
    excludedTitle: 'A 是空行不通：线索 ① 得 B 是雷，线索 ② 得 C 是雷，线索 ③ 又得 A 是雷。',
    chainClues: [1, 2, 3],
    excludedSteps: [
      '线索 ① 的读数是 2、3，没有长 1 的雷段。旗 D 环上两侧是 B、A；已知 A 是空，若 B 也空，旗 D 就独自成 1 格雷段，不符合读数，所以 B 是雷',
      '线索 ② 的读数是 1、3，没有长 2 的雷段。旗 D 一侧是 B，另一侧是 C，B 外侧的 E 已翻开、不能放雷；已知 B 是雷，旗 D 与 B 就连成 2 格雷段，B 外侧已安全中断、停不住，只能经旗另一侧的 C 继续延长到读数的长 3 雷段，所以 C 也是雷',
      '线索 ③ 的读数是 1、3，没有长 2 的雷段。旗 D 一侧是 C，另一侧是 A，C 外侧的 F 已翻开、不能放雷；已知 C 是雷，旗 D 与 C 就连成 2 格雷段，C 外侧已安全中断、停不住，只能经旗另一侧的 A 继续延长到读数的长 3 雷段，所以 A 也是雷，与假设 A 是空矛盾',
    ],
  }],
  ['projected-promoted', ProjectedFixture.PROMOTED.input, {
    N: 7, target: 23, statuses: ['kept', 'excluded'], initial: 16, final: 2,
    keptTitle: 'A 是雷可以成立，B、C、D 无需再猜。',
    excludedTitle: 'A 是空行不通：线索 ① 得 B 是雷，线索 ② 得 C 是雷，线索 ④ 得 D 是雷，线索 ③ 又得 A 是雷。',
    chainClues: [1, 2, 4, 3],
    excludedSteps: [
      '线索 ① 的读数是 2、3，没有长 1 的雷段。旗 E 环上两侧是 B、A；已知 A 是空，若 B 也空，旗 E 就独自成 1 格雷段，不符合读数，所以 B 是雷',
      '线索 ② 的读数是 1、3。旗 E 两侧是 C、B，C 外侧的 F 已翻开、不能放雷，B 外侧的 G 已翻开、不能放雷。如果 C、B 都空，旗 E 独自成 1 格雷段；如果都雷，C–E–B 连成 3 格雷段；如果一雷一空，两端外侧已分别被安全格或棋盘外截断，就会形成 2 格雷段，而读数 1、3 里没有 2。因此 C、B 只能同雷同空；已知 B 是雷，所以 C 也是雷',
      '线索 ④ 的读数是 1、3。旗 E 两侧是 D、C，D 外侧的 H 已翻开、不能放雷，C 外侧的 F 已翻开、不能放雷。如果 D、C 都空，旗 E 独自成 1 格雷段；如果都雷，D–E–C 连成 3 格雷段；如果一雷一空，两端外侧已分别被安全格或棋盘外截断，就会形成 2 格雷段，而读数 1、3 里没有 2。因此 D、C 只能同雷同空；已知 C 是雷，所以 D 也是雷',
      '线索 ③ 的读数是 1、3，没有长 2 的雷段。旗 E 一侧是 D，另一侧是 A，D 外侧的 H 已翻开、不能放雷；已知 D 是雷，旗 E 与 D 就连成 2 格雷段，D 外侧已安全中断、停不住，只能经旗另一侧的 A 继续延长到读数的长 3 雷段，所以 A 也是雷，与假设 A 是空矛盾',
    ],
  }],
]) {
  const frozen = structuredClone(input);
  const result = P.proveHint(structuredClone(frozen), {
    preferences: { forceEnumeration: true, avoidImplications: true },
  });
  assert.equal(result.ok, true, `${name}: forced enumeration succeeds`);
  assert.deepEqual(frozen, input, `${name}: input is not mutated`);
  const proof = result.proof;
  assert.equal(proof.root.steps[0].rule.type, 'wall-chain');
  assert.equal(proof.target.cell, expected.target);
  assert.deepEqual(proof.rows, input.rows);
  assert.deepEqual(proof.clues.map(item => [item.cell, item.value]),
    input.evidence.map(item => [item.cell, item.value]));
  assert.equal(P.verifyProof(structuredClone(proof)).ok, true);
  const before = Array.from(Core.parseRows(input.N, input.rows, true));
  const analysis = Projected.inspect(proof, before, proof.root.steps[0],
    { input: structuredClone(input) });
  assert(analysis, `${name}: complete projected metadata exists`);
  assert.equal(analysis.mode, 'projected-enumeration');
  assert.equal(analysis.classification, 'small-enumeration-candidate');
  assert.equal(analysis.initialCount, expected.initial);
  assert.equal(analysis.initialSchemes.length, expected.initial);
  assert.equal(analysis.finalCount, expected.final);
  assert(analysis.branchPlan, `${name}: short branch plan exists`);
  assert.equal(analysis.branchPlan.branches.length, 2);
  assert.equal(analysis.branchPlan.coverage.length, expected.initial);
  assert.deepEqual(analysis.branchPlan.branches.map(branch => branch.status),
    expected.statuses);
  assert.equal(analysis.branchPlan.coverage.filter(item => item.status === 'kept').length,
    expected.final);
  assert.deepEqual(new Set(analysis.branchPlan.coverage.map(item => item.mask)),
    new Set(analysis.initialSchemes.map(scheme => scheme.mask)));
  assert.deepEqual(analysis.branchPlan.chain.edges.map(edge =>
    input.evidence.findIndex(item => item.cell === edge.clue) + 1),
  expected.chainClues);
  const rendered = Projected.render(proof, before, proof.root.steps[0],
    { first: 1, input: structuredClone(input) });
  assert(rendered && rendered.cards.length === 3);
  const publicHtml = P.renderProofHtml(structuredClone(proof), structuredClone(input));
  const publicText = P.renderProofText(structuredClone(proof), structuredClone(input));
  assert.equal(publicText, rendered.text);
  assert.equal(publicHtml, rendered.html);
  const blocks = assertCommon(publicHtml, publicText, input.N, expected.target, 2);
  assert.deepEqual(blocks.map(block => block.status), expected.statuses);
  assert.deepEqual(blocks.map(branchSummary), ['分支一：假设 A 是雷。', '分支二：假设 A 是空。']);
  assert.deepEqual(blocks.map(branchTitle), [expected.keptTitle, expected.excludedTitle]);
  for (const block of blocks) {
    const target = cellMarkup(block.html, input.N, expected.target);
    assert.match(target.cls, /\bassumed\b/,
      `${name}: target A assumption is marked assumed`);
  }
  const card2Text = normalize(rendered.cards[1].text);
  assert.equal(/空\/空|空\/雷|雷\/雷|种都保留|B、C 可为|B、C、D 只能/.test(card2Text), false,
    `${name}: legal branch does not list B/C combinations`);
  for (const line of expected.excludedSteps) assert(card2Text.includes(line));
  assert(card2Text.includes('排除这一支'));
  assert(card2Text.includes('这一支已经把目标 A 设为雷，不必再判断其它焦点格；保留这一类'));
  assert.equal(card2Text.includes('其余线索'), false,
    `${name}: kept branch does not assert unshown global feasibility`);
  assert.equal(card2Text.includes('能成立'), false,
    `${name}: kept branch does not claim all other clues hold`);
  assert.equal(normalize(rendered.cards[0].title), 'A、B 至少一格是雷');
  assert(normalize(rendered.cards[0].text).includes('连在短旗段链两端'));
  assert(normalize(rendered.cards[0].text).includes('不用一次猜'));
  assert.equal(normalize(rendered.cards[2].title), 'A是雷');
  const excludedTarget = cellMarkup(blocks[1].html, input.N, expected.target);
  assert.match(excludedTarget.cls, /\bsafe\b/);
  assert.match(excludedTarget.cls, /\bassumed\b/);
  assert.match(excludedTarget.cls, /\bbad\b/);
  for (const item of analysis.branchPlan.branches[1].derived) {
    const mark = cellMarkup(blocks[1].html, input.N, item.cell);
    assert(mark && /\bmine\b/.test(mark.cls) && /\bnew\b/.test(mark.cls));
  }
  const finalCard = publicHtml.slice(publicHtml.lastIndexOf('<div data-proof-number="3"'));
  const finalTarget = cellMarkup(finalCard, input.N, expected.target);
  assert(finalTarget && /\bmine\b/.test(finalTarget.cls) &&
    /\bnew\b/.test(finalTarget.cls) && finalTarget.inner.includes('A'));
  assert.deepEqual(result.proof.selection.unmet, ['avoidImplications']);
  assert.deepEqual(analysis.unmet, ['avoidImplications']);
  assert.equal(analysis.usesClassification, true);
  assert.equal(analysis.usesRefutation, true);
  assert.equal(analysis.usesImplications, true);
  assert.deepEqual(rendered.unmet, ['avoidImplications']);
  const audit = Audit.auditProof(structuredClone(input), result);
  assert.equal(audit.classification, 'small-enumeration-candidate');
  assert.equal(audit.renderedCardCount, 3);
  console.log(`PASS ${name}: 2 structural branches cover all ${expected.initial} ` +
    `schemes · ${expected.final} kept · target A fixed`);
}

// 3. Real Chrome through the actual index page: force enumeration on the
// review fixture, inspect branch cards, collapse/expand every branch and
// confirm cards, figures, titles and target letter A survive.  The current
// index already exposes the forceEnumeration switch; the projected default
// preference result (avoidImplications) is intentionally left to the separate
// preference worker and is not simulated here.
(async () => {
  const product = __dirname.replace(/[\\/]hint-tool$/, '');
  const origin = 'http://127.0.0.1:8769';
  const backend = 'http://127.0.0.1:8765';
  const browser = await chromium.launch({
    headless: true,
    executablePath: process.env.CHROME_PATH || '/usr/bin/google-chrome',
  });
  try {
    const cases = [
      {
        name: 'index-nb07-original', level: '[W]5x5-nb07', input: WallFixture.ORIGINAL_INPUT,
        target: 2, branches: 3, targetAssumed: false,
      },
      {
        name: 'index-nb07-promoted', level: '[W]6x6-promoted', input: WallFixture.PROMOTED_INPUT,
        target: 26, branches: 4, targetAssumed: false,
      },
      {
        name: 'index-projected-original', level: '[W]7x7-projected',
        input: ProjectedFixture.ORIGINAL.input, target: 15, branches: 2,
        targetAssumed: true, projected: true,
      },
      {
        name: 'index-projected-promoted', level: '[W]7x7-projected-promoted',
        input: ProjectedFixture.PROMOTED.input, target: 23, branches: 2,
        targetAssumed: true, projected: true,
      },
    ];
    for (const spec of cases) {
      const page = await browser.newPage({ viewport: { width: 1330, height: 900 } });
      const errors = [];
      page.on('pageerror', error => errors.push(error.message));
      page.setDefaultTimeout(12000);
      await page.route(origin + '/**', route => route.fulfill({
        path: path.join(product, 'hint-tool',
          new URL(route.request().url()).pathname.slice(1) || 'index.html'),
      }));
      await page.route(backend + '/**', route => {
        const url = new URL(route.request().url());
        const headers = { 'Access-Control-Allow-Origin': origin };
        if (url.pathname === '/replay/review-problems' &&
            route.request().method() === 'GET')
          return route.fulfill({
            headers,
            json: [{
              source: 'proof', level: spec.level, variant: 'W',
              target: spec.input.target.cell,
              clues: spec.input.evidence.map(item => item.cell),
              grid: spec.input.rows,
            }],
          });
        if (url.pathname === '/replay/health')
          return route.fulfill({ headers, status: 200, body: 'ok' });
        return route.fulfill({ headers, status: 404, body: 'offline test' });
      });
      await page.goto(origin + '/#review');
      await page.getByRole('button', { name: spec.level }).click();
      const record = page.locator('#optRecordViewedProof');
      if (await record.isVisible()) await record.uncheck();
      await page.locator('#reviewProofButton').click();
      const box = page.locator('#reviewProofBox');
      const force = box.locator('input[data-preference="forceEnumeration"]');
      await force.waitFor();
      const hadContent = await box.locator('.proof-content').count();
      if (hadContent)
        await box.locator('.proof-content').evaluate(el =>
          el.setAttribute('data-before-force', '1'));
      await force.check();
      if (hadContent)
        await box.locator('.proof-content:not([data-before-force])').waitFor();
      else
        await box.locator('.proof-content').waitFor();
      await box.locator('.proof-status').filter({ hasText: '已通过形式化校验' }).waitFor();
      assert.equal(await force.isChecked(), true);
      assert.equal(await box.locator('details.proof-branch').count(), spec.branches,
        `${spec.name}: expected branch cards in actual index`);
      assert.equal(await box.locator('details.proof-branch[open]').count(), spec.branches,
        `${spec.name}: every branch defaults expanded`);
      assert.equal(await box.locator('table').count(), 0,
        `${spec.name}: no table in actual index`);
      assert.equal(await box.locator('[data-proof-number]').count(), 3);
      const before = await box.evaluate(root => {
        const branches = [...root.querySelectorAll('details.proof-branch')];
        return {
          cards: root.querySelectorAll('.proof-branch-card').length,
          figures: root.querySelectorAll('.proof-branch .pfig').length,
          titles: branches.map(item =>
            item.querySelector('.proof-branch-title')?.textContent || ''),
          summaries: branches.map(item =>
            item.querySelector('.proof-branch-label')?.textContent || ''),
          aBadges: branches.map(item => {
            const target = item.querySelector('.pfig .pc.target');
            return {
              letter: target?.querySelector('.pbadge')?.textContent || '',
              assumed: target?.classList.contains('assumed') || false,
              assumedCount: item.querySelectorAll('.pfig .pc.assumed').length,
              text: target?.textContent || '',
            };
          }),
          finalLetter: root.querySelector(
            '[data-proof-number="3"] .pfig .pc.target .pbadge')?.textContent || '',
          finalText: root.querySelector(
            '[data-proof-number="3"] .pfig .pc.target')?.textContent || '',
        };
      });
      assert.equal(before.cards, spec.branches);
      assert.equal(before.figures, spec.branches);
      assert.equal(before.aBadges.length, spec.branches);
      assert(before.aBadges.every(item => item.letter === 'A'),
        `${spec.name}: target A stays fixed in all branch figures`);
      assert(before.aBadges.every(item => item.assumedCount >= 1),
        `${spec.name}: branch assumption cells are marked assumed`);
      if (spec.targetAssumed)
        assert(before.aBadges.every(item => item.assumed),
          `${spec.name}: target A is the branch assumption`);
      assert.equal(before.finalLetter, 'A');
      assert(before.finalText.includes('雷'));
      assert(before.titles.every(Boolean) && before.summaries.every(Boolean));
      if (spec.projected) {
        assert(before.titles[0].includes('无需再猜'),
          `${spec.name}: legal branch title is a conclusion without B/C guessing`);
        const boxText = await box.innerText();
        assert(!/空\/空|空\/雷|雷\/雷|种都保留/.test(boxText),
          `${spec.name}: actual index does not show B/C combination table`);
      }
      // Collapse every branch through the native summary control; the cards,
      // figures, titles and A badges must remain in the DOM and unchanged.
      for (let index = 0; index < spec.branches; index++) {
        const details = box.locator('details.proof-branch').nth(index);
        await details.locator('summary.proof-branch-label').click();
        assert.equal(await details.evaluate(el => el.open), false,
          `${spec.name}: summary collapses branch ${index + 1}`);
      }
      const collapsed = await box.evaluate(root => ({
        cards: root.querySelectorAll('.proof-branch-card').length,
        figures: root.querySelectorAll('.proof-branch .pfig').length,
        titles: [...root.querySelectorAll('details.proof-branch')].map(item =>
          item.querySelector('.proof-branch-title')?.textContent || ''),
        aBadges: [...root.querySelectorAll('details.proof-branch')].map(item =>
          item.querySelector('.pfig .pc.target .pbadge')?.textContent || ''),
      }));
      assert.equal(collapsed.cards, before.cards);
      assert.equal(collapsed.figures, before.figures);
      assert.deepEqual(collapsed.titles, before.titles);
      assert.deepEqual(collapsed.aBadges, before.aBadges.map(() => 'A'));
      // Re-open every branch; the visible text and figures must be intact.
      for (let index = 0; index < spec.branches; index++) {
        const details = box.locator('details.proof-branch').nth(index);
        await details.locator('summary.proof-branch-label').click();
        assert.equal(await details.evaluate(el => el.open), true,
          `${spec.name}: summary expands branch ${index + 1}`);
        assert(await details.locator('.proof-branch-fig .pfig').isVisible(),
          `${spec.name}: branch figure visible after re-open`);
      }
      const expanded = await box.evaluate(root => ({
        cards: root.querySelectorAll('.proof-branch-card').length,
        figures: root.querySelectorAll('.proof-branch .pfig').length,
        titles: [...root.querySelectorAll('details.proof-branch')].map(item =>
          item.querySelector('.proof-branch-title')?.textContent || ''),
        summaries: [...root.querySelectorAll('details.proof-branch')].map(item =>
          item.querySelector('.proof-branch-label')?.textContent || ''),
      }));
      assert.equal(expanded.cards, before.cards);
      assert.equal(expanded.figures, before.figures);
      assert.deepEqual(expanded.titles, before.titles);
      assert.deepEqual(expanded.summaries, before.summaries);
      assert.deepEqual(errors, []);
      await page.close();
      console.log(`PASS ${spec.name}: actual index forced enumeration · ` +
        `${spec.branches} branch cards collapse/expand intact`);
    }
  } finally {
    await browser.close();
  }
  console.log('PASS: branch cards UI acceptance');
})().catch(error => {
  console.error(error);
  process.exitCode = 1;
});
