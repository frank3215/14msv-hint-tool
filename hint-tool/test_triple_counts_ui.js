'use strict';
const assert = require('node:assert/strict'), path = require('node:path');
const { chromium } = require('playwright');
const origin = 'http://127.0.0.1:8769';
const logicalCapacity = process.argv.includes('--logical-capacity');
const countSource = process.argv.includes('--count-source');
const testProperties = process.argv.includes('--properties');
const countExchange = testProperties || process.argv.includes('--count-exchange');
const pivotCases = process.argv.includes('--pivot-cases');
const smallGroupCases = process.argv.includes('--small-group-cases');
const deducedHints = process.argv.includes('--deduced-hints');
const cellCountCases = process.argv.includes('--cell-count-cases');
const balancedCapacity = process.argv.includes('--balanced-capacity');
const adjacentRelay = process.argv.includes('--adjacent-relay');
const forwardSources = process.argv.includes('--forward-sources');
const clueLayouts = process.argv.includes('--clue-layouts');
const totalCapacity = process.argv.includes('--total-capacity');
const partitionPack = process.argv.includes('--partition-pack');
const exactGroupCover = process.argv.includes('--exact-group-cover');
const exactRefutation = process.argv.includes('--exact-refutation');
const decidedLayouts = process.argv.includes('--decided-layouts');
const exclusiveCounts = process.argv.includes('--exclusive-counts');
const deficitWriter = process.argv.includes('--deficit-writer');
const forwardDemand = process.argv.includes('--forward-demand');
const pairCover = process.argv.includes('--pair-cover');
const plainLayouts = process.argv.includes('--plain-layouts');
const sharedCapacity = deducedHints || smallGroupCases || process.argv.includes('--shared-capacity');
const comparisonCover = pivotCases || process.argv.includes('--comparison-cover');
const multiRegion = process.argv.includes('--multi-region');
const testPreferences = process.argv.includes('--preferences');
const forcePreferences = process.argv.includes('--force-preferences');
const countRefutation = process.argv.includes('--count-refutation');
const compactCover = process.argv.includes('--compact-cover');
const prunedRefutation = process.argv.includes('--pruned-refutation');
const overlapCases = process.argv.includes('--overlap-cases');
const casePreferences = process.argv.includes('--case-preferences');
const reducedDeficit = process.argv.includes('--reduced-deficit');
const deficit = countRefutation || forcePreferences || testPreferences || reducedDeficit || process.argv.includes('--deficit') || process.argv.includes('--local-relay');
const overlap = process.argv.includes('--overlap');
const packed = process.argv.includes('--pack');
const capacity = process.argv.includes('--capacity');
const clique = process.argv.includes('--clique');
const mine = process.argv.includes('--mine');
const short = process.argv.includes('--short');
const exact = process.argv.includes('--exact');
const forward = exact || process.argv.includes('--forward') || process.argv.includes('--absorb');
const absorb = forward || process.argv.includes('--absorb');
const steps = exactGroupCover || exactRefutation ? 3 : plainLayouts ? null : partitionPack || totalCapacity ? 2 : clueLayouts ? null : forwardSources ? 2 : adjacentRelay ? 4 : balancedCapacity ? 2 : cellCountCases ? null : sharedCapacity ? 3 : comparisonCover || countExchange ? 4 : countSource ? null : logicalCapacity ? 4 : prunedRefutation || overlapCases ? null : compactCover ? 2 : casePreferences ? 4 : deficit ? 5 : multiRegion ? 1 : exact ? 2 : forward ? 3 : absorb ? 5 : short ? 1 : mine ? 2 : clique ? 1 : capacity ? 3 : packed ? 1 : overlap ? 3 : 1;
const fixture = pairCover ? {source:'proof',level:'9036 首条提示',variant:'T',target:9,grid:['...2....','3.4.....','........','F4FF3F3.','2???423.','1F?F..4.','24F.5...','F?F?F...'],clues:[10,25],useTriple:true}
  : deficitWriter || forwardDemand ? {source:'proof',level:'缺额覆盖公共writer',variant:'T',target:36,grid:['........','........','........','.....F..','.....432','.....3F3','....4?FF','.....F4F'],clues:[45,52],useTriple:true}
  : decidedLayouts || exclusiveCounts ? {source:'proof',level:'两线索枚举直接收束',variant:'T',target:12,grid:['..F4F.??','.?F..?FF','F.5.3FF4','4...??5F','F.?.....','........','........','.?......'],clues:[18,20],useTriple:true}
  : exactGroupCover || exactRefutation ? {source:'proof',level:'三线索精确扣减覆盖',variant:'T',target:12,grid:['..F4F.??','.?F..?FF','F.5.3FF4','4...??5F','F.?.....','........','........','.?......'],clues:[3,18,20],useTriple:true}
  : plainLayouts ? {source:'proof',level:'三线索普通雷位枚举',variant:'T',target:10,grid:['..F4F.??','.?...?FF','F.5.3FF4','4...??5F','F.?.....','........','........','.?......'],clues:[3,18,20],useTriple:false}
  : partitionPack ? {source:'proof',level:'[T]8x8 分组全雷覆盖',variant:'T',target:3,grid:['......??','.?...?FF','F.5.3FF4','4...??5F','F.?.....','........','........','.?......'],clues:[18],useTriple:true}
  : totalCapacity ? {source:'proof',level:'[TR]8x8 总雷数容量扣减',variant:'T',target:48,grid:['FF2?2?1?','4F21FF3?','F3?34F3F','3?F3F??3','FF34F?FF','?5F?3F5F','...??F4?','....F3F1'],clues:[],useTriple:true,total:26}
  : clueLayouts ? {source:'proof',level:'[T]8x8 局部雷位枚举',variant:'T',target:61,grid:['FF2?2.1?','4F21F.3?','F3?34F3F','3?F3F.?3','FF34F?FF','?5F?3.5.','...?.F..','........'],clues:[46,44],useTriple:true}
  : forwardSources ? {source:'proof',level:'[T]8x8 扣数来源',variant:'T',target:42,grid:['?FF3FF?0','F434F43?','3?F44F?F','FF4FF45F','3..4?FF?','.4..F5?.','...4....','........'],clues:[26,35],useTriple:true}
  : adjacentRelay ? {source:'proof',level:'[T]8x8 目标相邻局部接力',variant:'T',target:13,grid:['?FF3FF?0','F434F.3?','3?F44...','FF4FF4..','3...?...','........','........','........'],clues:[14,29],useTriple:true}
  : cellCountCases || balancedCapacity ? {source:'proof',level:'[T]8x8 单格雷空分类',variant:'T',target:5,grid:['?FF3F.?0','F434F.3?','3?F44...','FF4FF4..','3...?...','........','........','........'],clues:[14,20],useTriple:true}
  : sharedCapacity ? {source:'proof',level:'[T]8x8 共有区域补雷',variant:'T',target:43,
  grid:['..3.....','........','..3..?..','F.?4....','4...3...','F.5.....','...4....','.?......'],clues:[42,51],useTriple:true}
  : comparisonCover ? {source:'proof',level:'[T]8x8-26-7417',variant:'T',target:27,
  grid:['..3.....','........','..3.....','F.?.....','4...3...','F.5.....','...4....','.?......'],clues:[32,42],useTriple:true}
  : countSource || countExchange ? { source: 'proof', level: '[T] 计数来源回归', variant: 'T', target: 11,
  grid: ['......2', '.......', '...3...', '..F..5.', '..432FF', '?.F?2?4', '?.F21FF'], clues: [6, 26], useTriple: true }
  : logicalCapacity ? { source: 'proof', level: '[T]7x7-20-11235', variant: 'T', target: 32,
  grid: ['F.2.F31', '4...F..', 'F.3.4..', '.....4.', '.....3.', '.......', '.......'], clues: [5, 26], useTriple: true }
  : prunedRefutation || overlapCases ? { source: 'proof', level: '[T]7x7-20-11937', variant: 'T', target: 5,
  grid: ['....3..', '.?3..5.', '..F4...', '..4F?..', '..313..', '..223..', '.......'], clues: [4, 12], useTriple: true }
  : compactCover ? { source: 'proof', level: '[T]6x6-14-8095', variant: 'T', target: 19,
  grid: ['......', '?4....', '1.....', '3.....', 'FF5...', '......'], clues: [7], useTriple: true }
  : casePreferences ? { source: 'proof', level: '[C] 分类偏好', variant: 'C', target: 19,
  grid: ['........', '3...3.FF', '....3.42', '....3.?0', '......?1', '......F2', '.....4F?', '........'], clues: [12, 28], useConn: true }
  : deficit ? { source: 'proof', level: '[T]6x6-14-7618', variant: 'T', target: 4,
  grid: ['2F4F..', '3F...1', 'F4.4..', '......', '......', '2.....'], clues: [11, 15], useTriple: true }
  : multiRegion ? { source: 'proof', level: '[T]5x5 多区域', variant: 'T', target: 7,
  grid: ['.....', '.....', '..6..', '.....', '.....'], clues: [12], useTriple: true }
  : absorb ? { source: 'proof', level: '[T]6x6-14-8681', variant: 'T', target: 2,
  grid: exact ? ['2F....', '..F...', '.4.3..', '.2?F..', '223...', '.F2...'] : ['2.....', '......', '.4....', '.2?F..', '223...', '.F2...'], clues: [13], useTriple: true }
  : short ? { source: 'proof', level: '[T]6x6-14-11564', variant: 'T', target: 31,
  grid: ['.?????', '..11.F', '..3.5F', '.F3FF?', '...5..', '......'], clues: [27], useTriple: true }
  : mine ? { source: 'proof', level: '[T]6x6-14-7998 互斥计数', variant: 'T', target: 12,
  grid: ['2..F4F', 'F..F..', '.4.4?1', '?2FF3?', '?35F?F', '?FF2?.'], clues: [13], useTriple: true }
  : clique ? { source: 'proof', level: '[T]6x6-14-7998 互斥组合', variant: 'T', target: 0,
  grid: ['...F4F', 'F..F..', '.4.4?1', '?2FF3?', '?35F?F', '?FF2?.'], clues: [13], useTriple: true }
  : capacity ? { source: 'proof', level: '[T]6x6-14-7998', variant: 'T', target: 19,
  grid: ['...F4F', '...F..', '.4.4?1', '...F3?', '......', '......'], clues: [15], useTriple: true }
  : packed ? { source: 'proof', level: '[T]6x6-14-9035 全雷组', variant: 'T', target: 18,
  grid: ['.2..F?', '.?23?3', '.F?1FF', '..22?4', '..33FF', '.3FF4F'], clues: [31], useTriple: true }
  : overlap ? { source: 'proof', level: '[T]6x6-14-9035', variant: 'T', target: 21,
  grid: ['......', '.....3', '......', '......', '......', '....4.'], clues: [34], useTriple: true }
  : { source: 'proof', level: '[T]5x5-10-8108', variant: 'T', target: 6,
  grid: ['..2..', '..2.?', '.344.', '.....', '.....'], clues: [12], useTriple: true };
(async () => {
  const browser = await chromium.launch({ executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', headless: true });
  try {
    const page = await browser.newPage(), errors = [];
    page.on('pageerror', e => errors.push(e.message));
    await page.route(origin + '/**', route => route.fulfill({ path: path.join(__dirname, new URL(route.request().url()).pathname.slice(1) || 'index.html') }));
    await page.route('http://127.0.0.1:8765/**', route => {
      const headers = { 'Access-Control-Allow-Origin': origin };
      if (new URL(route.request().url()).pathname === '/replay/review-problems') return route.fulfill({ headers, json: [fixture] });
      return route.fulfill({ headers, status: 404 });
    });
    await page.goto(origin + '/#review');
    await page.getByRole('button', { name: fixture.level }).click();
    if (reducedDeficit) {
      await page.locator('#reviewOnlyReduced').check();
      await page.locator('#reviewReductionSummary').filter({ hasText: '已无法再单项删减' }).waitFor();
      await page.locator('#reviewProofButton').click();
    } else {
      await page.locator('#reviewOpen').click();
      await page.locator('#optRecordViewedProof').uncheck();
      if(deducedHints) {
        await page.locator('#btnAutoHint').click();
        await page.locator('#board .deduced-hint').first().waitFor();
        const markers=page.locator('#board .deduced-hint'),before=await markers.count();assert(before>1);
        const solved=require('./ihs').computeHintsJs(8,fixture.grid,{conn:false,quad:false,triple:true,propagator:true});
        const forced=new Set(solved.lines.filter(l=>/^[HU] /.test(l)).map(l=>Number(l.split(' ')[l.startsWith('H ')?2:1])));
        assert.equal(before+1,forced.size,'所有可确定格应显示感叹号，当前目标使用亮色');
        const marker=markers.first(),cell=await marker.evaluate(b=>Number(b.parentElement.dataset.i));
        assert.equal(await marker.innerText(),'!');
        assert(Number(await marker.evaluate(b=>getComputedStyle(b).opacity))<1);
        await marker.click();
        await page.locator(`#board .target-cell[data-i="${cell}"]`).waitFor();
        assert(!(await page.locator(`#board .cell[data-i="${cell}"]`).getAttribute('class')).includes('mark-'));
        assert.equal(await page.locator('#board .deduced-hint').count(),before);
        assert((await page.locator('#hintBox').innerText()).includes(`(${Math.floor(cell/8)+1},${cell%8+1})`));
        assert.equal(await page.locator('#hintList .hint-item.active').count(),1);
        await page.locator(`#board .cell[data-i="${cell}"]`).click({button:'right'});
        assert.equal(await page.locator('#board .deduced-hint').count(),0,'盘面改变后不能保留过期提示');
        await page.getByRole('button',{name:'清空我的标注',exact:true}).click();
        await page.locator('#hintList .hint-item[data-hi]').first().waitFor();
        assert.equal(await page.locator('#board .mark-mine,#board .mark-empty').count(),0);
        assert.equal(await page.locator('#board .deduced-hint').count(),before,'清空后应恢复全部提示标记');
        assert.equal(await page.locator('#hintList .hint-item.active').count(),1,'清空后应重新显示并选中提示');
        assert.deepEqual(errors,[]);await page.locator('#board').screenshot({path:'/tmp/deduced-hints.png'});
        console.log('PASS: 所有可确定格显示暗淡感叹号、点击切换目标和提示、不写入雷空标注、切换后其余标记保留');return;
      }
      await page.getByRole('button', { name: '生成形式化证明', exact: true }).click();
    }
    const box = page.locator(reducedDeficit ? '#reviewProofBox' : '#proofBox');
    if(exactRefutation){await box.getByRole('switch',{name:'强制使用反证法',exact:true}).check();await box.locator('.pcount-conflict').waitFor();}
    await box.locator('.proof-status').filter({ hasText: '已通过形式化校验' }).waitFor();
    if(pairCover) {
      assert.match(await box.locator('.proof-status').innerText(),/3 步 · 0 个分支/);
      assert.equal(await box.locator('.pcount-derivation').count(),2);assert.equal(await box.locator('.ppair-cover').count(),1);
      const cardsText=(await box.locator('.pcount-derivation,.ppair-cover').allInnerTexts()).join('\n');
      assert(!/枚举|反证/.test(cardsText));assert(!/有雷时/.test((await box.locator('.pcount-derivation').allInnerTexts()).join('\n')));
      for(const card of await box.locator('.pcount-derivation').all())assert(!(await card.locator('.target').innerText()).includes('空'));
      assert((await box.locator('.ppair-cover .target').innerText()).includes('空'));assert.deepEqual(errors,[]);
      await box.screenshot({path:'/tmp/pair-cover.png'});console.log('PASS: 9036 首条提示两组共同格覆盖，3卡0分支、无重复嵌套和未来事实');return;
    }
    if(forwardDemand) {
      assert.match(await box.locator('.proof-status').innerText(),/2 步 · 0 个分支/);
      const cards=box.locator('[data-proof-title]');assert.equal(await cards.count(),2);
      const first=cards.nth(0),last=cards.nth(1);
      assert.equal(await first.locator('.pbadge.c').innerText(),'②');assert.equal(await last.locator('.pbadge.c').innerText(),'①');
      assert.match(await first.innerText(),/至少有 1 颗雷/);assert.equal(await first.locator('.pfig .wr-blue').count(),2);
      assert.equal(await last.locator('.ptriple-line').count(),1);assert(!/线索\s*[（(]\d|缺额|枚举/.test(await first.innerText()+await last.innerText()));
      assert.match(await last.innerText(),/均推出同一结论/);
      assert(!(await first.locator('.target').innerText()).includes('空'));assert((await last.locator('.target').innerText()).includes('空'));
      assert.deepEqual(errors,[]);await box.screenshot({path:'/tmp/forward-demand.png'});console.log('PASS: 默认两格至少一雷→独立条件→存在性覆盖，2卡0分支、writer标记与事实时序');return;
    }
    if(deficitWriter) {
      const P=require('./prover'),Count=require('./count_bounds'),Core=require('./proof_core');
      const input={N:8,rows:fixture.grid,evidence:[{kind:'clue',cell:45,value:3},{kind:'clue',cell:52,value:4},{kind:'triple'}],target:{cell:36,value:0}},result=P.proveHint(input);assert(result.ok,result.error);
      const proof=result.proof;proof.root=Count.proveDeficitCover({...proof,adj:Core.buildAdj(8)},Core.parseRows(8,fixture.grid),input.target);assert(P.verifyProof(proof).ok);
      await page.evaluate(p=>{document.querySelector('#proofBox').innerHTML=HintProver.renderProofHtml(p);},proof);
      const first=box.locator('.pdeficit-cap'),last=box.locator('.pdeficit-cover');assert.equal(await first.count(),1);assert.equal(await last.count(),1);
      assert.equal(await first.locator('.pbadge.c').innerText(),'①');assert.equal(await last.locator('.pbadge.c').innerText(),'②');
      assert.match(await first.innerText(),/由线索\s*①/);assert(!/线索\s*[（(]\d/.test(await box.innerText()));
      assert(!(await first.locator('.target').innerText()).includes('空'));assert((await last.locator('.target').innerText()).includes('空'));
      assert.deepEqual(errors,[]);await box.screenshot({path:'/tmp/deficit-writer.png'});console.log('PASS: 截图缺额覆盖迁移公共writer，线索①②按需标记、无坐标直出、目标事实时序');return;
    }
    if(exclusiveCounts) {
      assert.match(await box.locator('.proof-status').innerText(),/2 步 · 0 个分支/);
      assert.equal(await box.locator('.pexclusive-count-start').count(),1);assert.equal(await box.locator('.pexclusive-count-exclusion').count(),1);
      assert.match(await box.locator('.pexclusive-count-start').innerText(),/3 或 4 颗雷/);
      assert.match(await box.locator('.pexclusive-count-exclusion').innerText(),/不能有 4 颗雷/);
      assert.match(await box.locator('.pexclusive-count-exclusion').innerText(),/3 − 2 − 1 = 0/);
      assert.equal(await box.locator('.playout-case,.playout-merge,.passumption').count(),0);
      assert(!(await box.locator('.pexclusive-count-start .target').innerText()).includes('空'));
      assert((await box.locator('.pexclusive-count-exclusion .target').innerText()).includes('空'));
      assert.equal(await box.locator('.pexclusive-count-exclusion .ptriple-line').count(),3);
      assert.deepEqual(errors,[]);await box.screenshot({path:'/tmp/exclusive-counts.png'});console.log('PASS: 自动选择独有区雷数枚举，3/4雷两档、2卡0分支、排除4雷并直接排空目标');return;
    }
    if(decidedLayouts) {
      await box.getByRole('combobox',{name:'证法',exact:true}).selectOption({label:'局部雷位枚举'});
      await box.locator('.proof-status').filter({hasText:'1 步 · 0 个分支'}).waitFor();
      assert.equal(await box.locator('.playout-start').count(),1);assert.equal(await box.locator('.playout-case,.playout-merge').count(),0);
      assert.match(await box.locator('.playout-start').innerText(),/剩余 3 种组合中.*均为空/);
      assert((await box.locator('.playout-start .target').innerText()).includes('空'));
      await box.locator('.playout-start details summary').click();
      assert(!/局部已知事实|共有格所需雷数/.test(await box.innerText()));assert.equal(await box.locator('.ptriple-line').count(),3);
      assert.deepEqual(errors,[]);await box.screenshot({path:'/tmp/decided-layouts.png'});console.log('PASS: 原两线索枚举1卡0分支，无重复组合证明与汇总卡、完整可展开排除证据');return;
    }
    if (steps != null&&!exactGroupCover) assert.match(await box.locator('.proof-status').innerText(), new RegExp(steps + ' 步 · ' + (casePreferences ? 2 : 0) + ' 个分支'));
    if(exactRefutation) {
      assert.equal(await box.locator('.pcount-remainder').count(),1);assert.equal(await box.locator('.ptriple-batch').count(),1);assert.equal(await box.locator('.pcount-conflict').count(),1);
      assert.match(await box.locator('.pcount-remainder').innerText(),/4 − 3 = 1/);assert.match(await box.locator('.pcount-conflict').innerText(),/仍需 3 颗雷/);
      assert(!/共有格所需雷数|各区域的雷数/.test(await box.innerText()));assert.equal(await box.locator('.ptriple-batch .ptriple-line').count(),2);
      assert.deepEqual(errors,[]);await box.screenshot({path:'/tmp/exact-refutation.png'});console.log('PASS: 强制反证3卡0分支，只推出必要单格、两条三连排空、剩余容量矛盾');return;
    }
    if(exactGroupCover) {
      await box.getByRole('combobox',{name:'证法',exact:true}).selectOption({label:'分组全雷覆盖'});
      await box.locator('.proof-status').filter({hasText:'3 步 · 0 个分支'}).waitFor();
      const cards=box.locator('.pcount-card');assert.equal(await cards.count(),3);
      assert.equal(await box.locator('.passumption').count(),0);
      assert.match(await cards.last().innerText(),/至少一组全为雷/);
      assert.equal(await cards.last().locator('.ptriple-line').count(),3);
      assert(!(await cards.first().locator('.target').innerText()).includes('空'));
      assert((await cards.last().locator('.target').innerText()).includes('空'));
      assert.deepEqual(errors,[]);await box.screenshot({path:'/tmp/exact-group-cover.png'});
      console.log('PASS: 三线索精确扣减默认3卡0分支、三条正向三连、目标事实时序、页面无错误');return;
    }
    if(partitionPack) {
      assert.equal(await box.locator('.ppartition-pack').count(),2);assert.equal(await box.locator('.passumption').count(),0);
      const first=box.locator('.ppartition-pack').first(),last=box.locator('.ppartition-pack').last();
      assert.equal(await first.locator('.pbadge.c').innerText(),'①');assert.equal(await last.locator('.pbadge.c').count(),0);
      assert.equal(await first.locator('.ptriple-line').count(),1);assert.equal(await last.locator('.ptriple-line').count(),2);
      assert.match(await last.innerText(),/至少一组全为雷/);assert(!(await first.locator('.target').innerText()).includes('空'));
      assert.equal(await last.locator('.pfig .wr-gold').count(),2);assert.equal(await last.locator('.pfig .wr-orange').count(),2);
      assert.deepEqual(errors,[]);await box.screenshot({path:'/tmp/partition-pack.png'});console.log('PASS: 分组覆盖默认2卡0分支，底部容量线和两对排空线、染色和按需编号');return;
    }
    if(totalCapacity) {
      assert.equal(await box.locator('.ptotal-capacity').count(),2);assert.equal(await box.locator('.passumption').count(),0);
      assert.equal(await box.locator('.ptotal-capacity .pbadge.c').count(),0);
      assert.match(await box.locator('.ptotal-capacity').last().innerText(),/盘面已有 21 颗雷/);assert.match(await box.locator('.ptotal-capacity').last().innerText(),/还需 5 颗雷/);
      assert(!(await box.locator('.ptotal-capacity').first().locator('.target').innerText()).includes('雷'));assert((await box.locator('.ptotal-capacity').last().locator('.target').innerText()).includes('雷'));
      assert.equal(await box.locator('.ptotal-capacity').first().locator('.ptriple-line').count(),2);assert.deepEqual(errors,[]);
      await box.screenshot({path:'/tmp/total-triple-capacity.png'});console.log('PASS: 无数字线索的[T]+总雷数，2卡0分支，双三连容量直接补雷');return;
    }
    if(clueLayouts || plainLayouts) {
      await box.getByRole('combobox',{name:'证法',exact:true}).selectOption({label:'局部雷位枚举'});
      if(plainLayouts) {
        await box.locator('.proof-status').filter({hasText:'1 步 · 0 个分支'}).waitFor();
        assert.equal(await box.locator('.playout-start').count(),1);assert.equal(await box.locator('.playout-case,.playout-merge').count(),0);
        assert((await box.locator('.playout-start .target').innerText()).includes('雷'));
        await box.locator('.playout-start details summary').click();assert.match(await box.locator('.playout-start details').innerText(),/合计至多 4 颗雷/);
        assert.deepEqual(errors,[]);console.log('PASS: 普通线索枚举两种组合直接定雷，1卡0分支，无重复分类证明');return;
      }
      await box.locator('.proof-status').filter({hasText:'4 步 · 2 个分支'}).waitFor();
      assert.equal(await box.locator('.playout-start').count(),1);assert.equal(await box.locator('.playout-case').count(),2);assert.equal(await box.locator('.playout-merge').count(),1);
      assert.match(await box.locator('.playout-start').innerText(),plainLayouts?/共枚举 3 种组合，排除 1 种，只剩 2 种/:/共枚举 6 种组合，排除 4 种，只剩 2 种/);
      assert(!(await box.locator('.playout-start .target').innerText()).includes(plainLayouts?'雷':'空'));
      for(const card of await box.locator('.playout-case').all())assert((await card.locator('.target').innerText()).includes(plainLayouts?'雷':'空'));
      await box.locator('.playout-start details summary').click();assert.match(await box.locator('.playout-start details').innerText(),plainLayouts?/合计至多 4 颗雷/:/违反无三连/);
      assert.equal(await box.locator('.passumption').count(),0);assert.deepEqual(errors,[]);await box.screenshot({path:'/tmp/clue-layout-cases.png'});
      console.log('PASS: 局部雷位枚举可选、6种筛为2种、4卡2分支、展开排除证据、目标按分支排空');return;
    }
    if(forwardSources) {
      const card=box.locator('.ptriple-forward');assert.equal(await card.count(),1);
      assert.equal(await card.locator('.pbadge.c').innerText(),'②');
      const text=await card.innerText();assert.match(text,/数值 4/);assert.match(text,/盘面已知雷/);assert.match(text,/本分支条件B有雷/);assert.match(text,/合计占 4 颗雷/);
      assert(!/前面推出的雷|此前推出的雷/.test(text));
      for(const cell of [24,27,28,44,34])assert(await card.locator('.pc').nth(cell).locator('.pbadge:not(.c)').count()>0);
      assert.deepEqual(errors,[]);await box.screenshot({path:'/tmp/triple-forward-sources.png'});console.log('PASS: 结论2明确线索②、全部已知旗和B有雷条件，盘面字母对应，无虚构雷来源');return;
    }
    if(adjacentRelay) {
      assert.equal(await box.locator('.plocal-group').count(),2);assert.equal(await box.locator('.plocal-cover').count(),2);
      assert.equal(await box.locator('.passumption').count(),0);assert.match(await box.getByRole('combobox',{name:'证法',exact:true}).innerText(),/局部格组接力/);
      assert.equal(await box.locator('.plocal-group').first().locator('.pbadge.c').innerText(),'①');
      assert.equal(await box.locator('.plocal-group').nth(1).locator('.pbadge.c').innerText(),'②');
      assert(!(await box.locator('.plocal-group').first().locator('.target').innerText()).includes('空'));
      assert(!/undefined|NaN|\(3,/.test(await box.locator('.proof-content').innerText()));assert.deepEqual(errors,[]);
      await box.screenshot({path:'/tmp/adjacent-local-relay.png'});
      for(const [label,pivot]of [['单格雷空分类（3,6）',21],['单格雷空分类（3,7）',22]]) {
        await box.getByRole('combobox',{name:'证法',exact:true}).selectOption({label});
        await box.locator('.proof-status').filter({hasText:'3 步 · 2 个分支'}).waitFor();
        assert.equal(await box.locator('.poverlap-case').count(),2);assert.equal(await box.locator('.passumption').count(),0);
        assert.equal(await box.locator('.poverlap-case').first().locator('.pc').nth(pivot).locator('.pbadge:not(.c)').innerText(),'A');
        assert((await box.locator('.poverlap-merge .target').innerText()).includes('空'));
      }
      assert.deepEqual(errors,[]);await box.screenshot({path:'/tmp/safe-cell-cases.png'});
      console.log('PASS: 原盘默认4卡接力、(3,6)/(3,7)两种单格分类均可选、3卡2分支、无反证');return;
    }
    if(balancedCapacity) {
      assert.equal(await box.locator('.pexchange-count').count(),2);assert.equal(await box.locator('.passumption').count(),0);
      const first=box.locator('.pexchange-count').first();assert.match(await first.innerText(),/≤ 1 \+ 1 \+ 2 \+ 1 = 5/);
      assert.match(await first.innerText(),/⌊5\/2⌋ = 2/);assert.equal(await first.locator('.ptriple-line').count(),2);
      assert.equal(await first.locator('.pbadge.c').innerText(),'②');assert.deepEqual(errors,[]);
      await box.screenshot({path:'/tmp/balanced-capacity.png'});console.log('PASS: 默认区域容量合并2卡0分支，双三连线，二重计数取整，公共图卡');return;
    }
    if(cellCountCases) {
      await box.getByRole('combobox',{name:'证法',exact:true}).selectOption({label:'单格雷空分类'});
      await box.locator('.proof-status').filter({hasText:'3 步 · 2 个分支'}).waitFor();
      assert.equal(await box.locator('.poverlap-case').count(),2);assert.equal(await box.locator('.poverlap-start').count(),0);
      assert.equal(await box.locator('.poverlap-merge').count(),1);
      assert.match(await box.locator('.poverlap-case').first().innerText(),/A为空时/);
      assert.equal(await box.locator('.poverlap-case').first().locator('.pc').nth(13).locator('.pbadge:not(.c)').innerText(),'A');
      assert.equal(await box.locator('.passumption').count(),0);assert.deepEqual(errors,[]);
      await box.screenshot({path:'/tmp/cell-count-cases.png'});console.log('PASS: 原截图按(2,6)雷空分类可选、3卡2分支、公共图卡字母和连线');return;
    }
    if(testProperties) {
      await page.getByRole('button',{name:'搜索局部性质',exact:true}).click();
      await page.locator('#propertyStatus').filter({hasText:'精确雷数性质'}).waitFor();
      const result=page.locator('#propertyResults');assert.equal(await result.locator('details').count(),8);
      await result.getByText('(3,6)、(4,5) 恰有 1 颗雷',{exact:true}).click();assert.equal(await result.locator('.pfig').count(),1);
      await page.getByRole('textbox',{name:'查询未知格集合'}).fill('(3,6),(4,5)');await page.getByRole('button',{name:'查询集合雷数范围'}).click();
      assert.match(await page.locator('#propertyQueryResult').innerText(),/恰有 1 颗雷/);
      await page.getByRole('textbox',{name:'查询未知格集合'}).fill('(3,6)');await page.getByRole('button',{name:'查询集合雷数范围'}).click();
      assert.match(await page.locator('#propertyQueryResult').innerText(),/0–1/);assert.deepEqual(errors,[]);
      await page.locator('#propertyPanel').screenshot({path:'/tmp/property-search-ui.png'});console.log('PASS: 当前提示性质搜索、全量8条、蓝区图卡、精确与非精确集合查询');return;
    }
    if(smallGroupCases) {
      await box.getByRole('combobox',{name:'证法',exact:true}).selectOption({label:'小集合雷数分类'});
      await box.locator('.proof-status').filter({hasText:'4 步 · 2 个分支'}).waitFor();
      assert.equal(await box.locator('.poverlap-case').count(),2);
      assert.equal(await box.locator('.poverlap-start').count(),1);
      assert.equal(await box.locator('.poverlap-merge').count(),1);
      assert.match(await box.locator('.poverlap-start').innerText(),/1 或 2/);
      assert.match(await box.locator('.poverlap-start .target').innerText(),/!/);
      assert(!(await box.locator('.poverlap-case').first().innerText()).includes('(7,3)'));
      const singleLabel=await box.locator('.poverlap-case').first().locator('.pfig .pc').nth(50).locator('.pbadge').innerText();
      assert.match(singleLabel,/^[A-Z][0-9]*$/);
      assert((await box.locator('.poverlap-case').first().innerText()).includes(singleLabel));
      assert.equal(await box.locator('.poverlap-case').nth(1).locator('.pfig .pc').nth(50).locator('.pbadge').innerText(),singleLabel);
      const overlaps=await box.locator('.poverlap-case .pfig').evaluateAll(figures=>figures.flatMap(fig=>{
        const badges=[...fig.querySelectorAll('.pbadge')];return badges.flatMap((a,i)=>badges.slice(i+1).flatMap(b=>{
          const x=a.getBoundingClientRect(),y=b.getBoundingClientRect();return Math.min(x.right,y.right)>Math.max(x.left,y.left)&&Math.min(x.bottom,y.bottom)>Math.max(x.top,y.top)?[a.textContent+' / '+b.textContent]:[];
        }));
      }));assert.deepEqual(overlaps,[],'字母与线索序号不能重叠');
      assert(await box.locator('.poverlap-case .pbadge:not(.c)').evaluateAll(badges=>badges.every(b=>{
        const badge=b.getBoundingClientRect(),cell=b.parentElement.getBoundingClientRect();return badge.left<cell.left&&badge.top<cell.top;
      })),'字母必须标在格子边缘');
      assert.equal(await box.locator('.poverlap-start .pfig .wr-blue').count(),3);
      assert.equal(await box.locator('.poverlap-start .pfig .wr-gold').count(),2);
      assert.equal(await box.locator('.poverlap-start .pbadge.c').count(),1);
      assert.equal(await box.locator('.poverlap-start .pbadge.c').innerText(),'①');
      assert(!/线索\s*[①②③④]\s*\(/.test(await box.locator('.proof-content').innerText()));
      assert(await box.locator('.poverlap-start .pbadge:not(.c)').count()>0);
      assert.equal(await box.locator('.poverlap-merge .pbadge:not(.c)').count(),0);
      for(const card of await box.locator('.poverlap-case').all()) {
        assert(await card.locator('.pfig .pc').nth(33).locator('.pbadge:not(.c)').count()>0);
      }
      assert.equal(await box.locator('.poverlap-case').first().locator('.pbadge.c').count(),1);
      assert.equal(await box.locator('.poverlap-case').nth(1).locator('.pbadge.c').count(),2);
      assert.equal(await box.locator('.poverlap-merge .pbadge.c').count(),0);
      assert.match(await box.locator('.poverlap-start').innerText(),/≤ 2/);
      for(const card of await box.locator('.poverlap-start,.poverlap-case').all()) {
        for(const color of ['blue','orange','violet','mint','rose','gold'])if(await card.locator(`.wr-token.wr-${color}`).count())
          assert(await card.locator(`.pfig .wr-${color}`).count(),`正文 ${color} 缺少盘面染色`);
      }
      assert.equal(await box.locator('.passumption').count(),0);
      assert(!/undefined|NaN/.test(await box.innerText()));assert.deepEqual(errors,[]);
      await box.screenshot({path:'/tmp/small-group-cases.png'});console.log('PASS: 网页证法切换、4张图2分支、1/2雷范围、无反证卡及无脚本错误');return;
    }
    if(sharedCapacity) {
      assert.equal(await box.locator('.pexchange-count').count(),3);assert.equal(await box.locator('.passumption').count(),0);
      assert.equal(await box.locator('.pexchange-count').nth(0).locator('.pbadge.c').count(),1);
      assert.equal(await box.locator('.pexchange-count').nth(1).locator('.pbadge.c').count(),0);
      assert.equal(await box.locator('.pexchange-count').nth(2).locator('.pbadge.c').innerText(),'②');
      assert(!(await box.locator('.pexchange-count').nth(0).locator('.target').innerText()).includes('雷'));
      assert(!(await box.locator('.pexchange-count').nth(1).locator('.target').innerText()).includes('雷'));
      const text=await box.locator('.pexchange-count').last().innerText();assert.match(text,/≥ 2 \+ 4 = 6/);assert.match(text,/≥ 6 − 5 = 1/);assert.match(text,/B = 1/);
      assert(!/除以|向上取整|算一次|每颗雷计入/.test(text));assert.equal(await box.locator('.proof-content .pformula').count(),0);
      assert.equal(await box.locator('.pexchange-count').nth(1).locator('.ptriple-line').count(),3);
      await box.screenshot({path:'/tmp/shared-capacity-direct.png'});
      await box.getByRole('combobox',{name:'证法',exact:true}).selectOption({label:'反证'});
      await box.locator('.proof-status').filter({hasText:'4 步 · 0 个分支'}).waitFor();
      assert.equal(await box.locator('.ptriple-batch').count(),1);assert.equal(await box.locator('.passumption').count(),1);
      assert.match(await box.locator('.proof-content').innerText(),/三格.*全为雷/);
      assert.deepEqual(errors,[]);await box.screenshot({path:'/tmp/shared-capacity-short-refutation.png'});console.log('PASS: 共有区域三步直接证明及跨线索四步短反证');return;
    }
    if(pivotCases) {
      await box.getByRole('combobox',{name:'证法',exact:true}).selectOption({label:'单格雷空分类'});
      await box.locator('.ppivot-case').first().waitFor();
      assert.match(await box.locator('.proof-status').innerText(),/4 步 · 2 个分支/);
      assert.equal(await box.locator('.ppivot-case').count(),2);assert.equal(await box.locator('.ppivot-merge').count(),1);
      assert.equal(await box.locator('.passumption').count(),0);
      const text=await box.locator('.proof-content').innerText();assert(!/抵消|名额|反证假设/.test(text));
      assert(text.includes('剩下 2 格必须全为雷'));assert(text.includes('这些区域互不重叠，相加得'));assert(text.includes('至少有 1 颗雷'));assert(!text.includes('同时有雷'));
      assert.deepEqual(errors,[]);await box.screenshot({path:'/tmp/pivot-cases-direct.png'});
      console.log('PASS: 单格雷空分类，四步两分支，无反设与加权计数');return;
    }
    if (countExchange || comparisonCover) {
      assert.equal(await box.locator('.passumption').count(), 0);
      assert.equal(await box.locator('.plogical-capacity').count(), 2);
      assert.equal(await box.locator('.pexchange-count').count(), 2);
      assert.equal(await box.locator('.proof-content .pformula').count(), 0);
      assert(!await box.locator('.pc[style*="gradient"]').count());
      assert(!/若 .*有雷|有雷时/.test(await box.locator('.proof-content').innerText()));
      assert.match(await box.locator('.plogical-capacity').last().innerText(), /下界这份计数.*上界这份计数.*同时扣除相同部分.*上界这边只剩.*下界这边只剩/s);
      if(comparisonCover) assert.match(await box.locator('.plogical-capacity').last().innerText(), /以下 3 条上界.*结论 1.*无三连.*格数上界.*分别为 2、2、1.*合计 5/s);
      assert.deepEqual(errors, []);
      await box.screenshot({ path: comparisonCover ? '/tmp/comparison-cover-direct.png' : '/tmp/count-exchange-direct.png' });
      console.log('PASS: 通用比较推广到四步，无反设、无候选接力、单格不染色'); return;
    }
    if (countSource) {
      await box.getByRole('switch', { name: '强制使用反证法', exact: true }).check();
      await box.locator('.proof-status').filter({ hasText: '4 步 · 0 个分支' }).waitFor();
      const text = await box.locator('.proof-content').innerText();
      assert(!text.includes('共 1 格，至多有 0'));
      assert(text.includes('同时有雷'));
      assert.equal(await box.locator('.pcount-remainder').count(), 0);
      assert.equal(await box.locator('.pcount-conflict').count(), 1);
      assert.equal(await box.locator('.pjoint-cap').count(), 1);
      assert.deepEqual(errors, []);
      console.log('PASS: 截图盘面前置推导可见，零雷上界有来源，浏览器无异常'); return;
    }
    if (logicalCapacity) {
      assert.equal(await box.locator('.plogical-capacity').count(), 3);
      assert.equal(await box.locator('.passumption').count(), 0);
      assert.match(await box.locator('.plogical-capacity').nth(2).innerText(), /每格都计入 2 次/);
      await box.screenshot({ path: '/tmp/logical-capacity-direct.png' });
      await box.getByRole('combobox', { name: '证法', exact: true }).selectOption({ label: '反证' });
      assert.match(await box.locator('.proof-status').innerText(), /5 步 · 0 个分支/);
      assert.equal(await box.locator('.passumption').count(), 1);
      assert.equal(await box.locator('.plemma').count(), 0);
      assert.match(await box.locator('.proof-preference-fallback').innerText(), /反证/);
      await box.screenshot({ path: '/tmp/logical-capacity-refutation.png' });
      await box.getByRole('combobox', { name: '证法', exact: true }).selectOption({ label: '格组全雷分类' });
      assert.match(await box.locator('.proof-status').innerText(), /5 步 · 2 个分支/);
      assert.equal(await box.locator('.pcapacity-case').count(), 2);
      assert.equal(await box.locator('.pcapacity-merge').count(), 1);
      assert.match(await box.locator('.proof-content').innerText(), /由结论 4/);
      assert.equal(await box.locator('.passumption').count(), 0);
      assert.deepEqual(errors, []);
      await box.screenshot({ path: '/tmp/logical-capacity-cases.png' });
      console.log('PASS: 实盘直接4步、分类5步2分支、彩色三连图卡、无浏览器异常'); return;
    }
    if (overlapCases) {
      await box.getByRole('combobox', { name: '证法', exact: true }).selectOption({ label: '交集雷数分类' });
      assert.match(await box.locator('.proof-status').innerText(), /4 步 · 2 个分支/);
      const cases = box.locator('.poverlap-case'); assert.equal(await cases.count(), 2);
      assert.match(await cases.first().innerText(), /金区恰有 1 颗雷/);
      assert.match(await cases.first().innerText(), /因此/);
      assert.match(await cases.first().innerText(), /≥ 2/);
      assert.match(await cases.first().innerText(), /有雷/);
      assert.match(await cases.last().innerText(), /有雷/);
      assert.equal(await cases.first().locator('.ptriple-line').count(), 2);
      assert.equal(await box.locator('.passumption').count(), 0);
      assert.match(await box.locator('.proof-preference-fallback').innerText(), /当前所选证法.*分类讨论/);
      assert.deepEqual(errors, []); await box.screenshot({ path: '/tmp/overlap-cases-ui.png' });
      console.log('PASS: 交集1/2雷分类选项、4张图、两条三连线、手动偏好提示'); return;
    }
    if (prunedRefutation) {
      await box.getByRole('switch', { name: '强制使用反证法', exact: true }).check();
      await box.locator('.proof-status').filter({ hasText: '3 步 · 0 个分支' }).waitFor();
      assert.equal(await box.locator('.plemma').count(), 0);
      assert.equal(await box.locator('.pcount-conflict').count(), 1);
      const text = await box.locator('.proof-content').innerText();
      assert(!/\(4,2\).*无雷|\(1,3\).*无雷/.test(text));
      assert.equal(await box.locator('.passumption').count(), 1);
      assert.deepEqual(errors, []);
      await box.screenshot({ path: '/tmp/pruned-refutation-ui.png' });
      console.log('PASS: 无用结论移除、三步反证、无嵌套引理与浏览器无异常'); return;
    }
    if (compactCover) {
      const premise = box.locator('.pcount-remainder'), cover = box.locator('.ptriple-cover');
      assert.equal(await premise.count(), 1); assert.equal(await cover.count(), 1);
      assert.equal(await box.locator('.proof-content .pformula').count(), 0);
      assert.equal(await premise.locator('.ptriple-line').count(), 1);
      assert.equal(await cover.locator('.ptriple-line').count(), 2);
      assert.equal(await premise.locator('.pfig .pc.wr-gold').count(), 2);
      assert.equal(await cover.locator('.pfig .pc.wr-gold').count(), 2);
      assert.match(await premise.innerText(), /金区至少有 1 颗雷/);
      assert.match(await cover.innerText(), /由结论 1/);
      assert.match(await cover.innerText(), /蓝色无三连、紫色无三连/);
      assert.equal(await cover.locator('.new.target.safe').count(), 1);
      assert.deepEqual(errors, []); await box.screenshot({ path: '/tmp/compact-triple-cover-ui.png' });
      console.log('PASS: 前置结论一张三连图，覆盖一张图，同色区域，2 步零分支'); return;
    }
    if (countRefutation) {
      await box.getByRole('switch', { name: '强制使用反证法', exact: true }).check();
      await box.locator('.proof-status').filter({ hasText: '3 步 · 0 个分支' }).waitFor();
      assert.equal(await box.locator('.passumption').count(), 1);
      assert.equal(await box.locator('.plemma').count(), 0);
      assert.equal(await box.locator('.pcount-remainder').count(), 1);
      assert.equal(await box.locator('.ptriple-batch').count(), 1);
      assert.equal(await box.locator('.pcount-conflict').count(), 1);
      assert.match(await box.locator('.pcount-remainder').innerText(), /C有雷/);
      assert.match(await box.locator('.ptriple-batch').innerText(), /B、E无雷/);
      assert.match(await box.locator('.pcount-conflict').innerText(), /至多有 2 颗雷.*仍需 3 颗雷/s);
      assert.match(await box.locator('.pcount-conflict').innerText(), /结论 3：矛盾/);
      assert.deepEqual(errors, []);
      await box.screenshot({ path: '/tmp/count-refutation-ui.png' });
      console.log('PASS: 三步区域反证、彩色三连、无嵌套引理、零分支'); return;
    }
    if (casePreferences) {
      const fallback = box.locator('.proof-preference-fallback');
      await fallback.waitFor({ state: 'visible' }); assert.match(await fallback.innerText(), /本次搜索.*分类讨论/);
      await box.getByRole('switch', { name: '尽量不用分类讨论', exact: true }).uncheck();
      await fallback.waitFor({ state: 'hidden' });
      assert(await box.getByRole('switch', { name: '尽量不用反证法', exact: true }).isChecked());
      assert.deepEqual(errors, []); console.log('PASS: 分类开关独立生效，无法满足时明确回退'); return;
    }
    if (testPreferences) {
      const attention = box.getByRole('switch', { name: '尽量不用高观察负担的中间结论', exact: true });
      const refutation = box.getByRole('switch', { name: '尽量不用反证法', exact: true });
      const cases = box.getByRole('switch', { name: '尽量不用分类讨论', exact: true });
      assert(await attention.isChecked()); assert(await refutation.isChecked()); assert(await cases.isChecked());
      await attention.uncheck();
      await box.locator('.proof-status').filter({ hasText: '2 步 · 0 个分支' }).waitFor();
      assert.equal(await box.locator('.pdeficit-cover').count(), 1);
      assert(await refutation.isChecked()); assert(await cases.isChecked());
      await attention.check(); await box.locator('.proof-status').filter({ hasText: '5 步 · 0 个分支' }).waitFor();
      assert.equal(await box.locator('.plocal-group').count(), 2);
      await refutation.uncheck(); await cases.uncheck();
      const saved = await page.evaluate(() => JSON.parse(localStorage.getItem('14msv-proof-preferences')));
      assert.deepEqual(saved, {
        avoidRefutation: false, avoidArithmetic: true, avoidCases: false,
        avoidImplications: true, avoidAttention: true, excludeMisc: false,
        forceRefutation: false, forceEnumeration: false,
      });
      await page.reload(); await page.goto(origin + '/#review');
      await page.getByRole('button', { name: fixture.level }).click(); await page.locator('#reviewOpen').click();
      await page.getByRole('button', { name: '生成形式化证明', exact: true }).click();
      await box.locator('.proof-status').waitFor();
      assert(!await box.getByRole('switch', { name: '尽量不用反证法', exact: true }).isChecked());
      assert(!await box.getByRole('switch', { name: '尽量不用分类讨论', exact: true }).isChecked());
      assert(await box.getByRole('switch', { name: '尽量不用高观察负担的中间结论', exact: true }).isChecked());
      assert.equal(await box.locator('.proof-preferences').count(), 1); assert.deepEqual(errors, []);
      await box.screenshot({ path: '/tmp/proof-preferences-ui.png' });
      console.log('PASS: 三个独立开关、自动重选证法、保存偏好、刷新恢复'); return;
    }
    if (forcePreferences) {
      const force = box.getByRole('switch', { name: '强制使用反证法', exact: true });
      const avoid = box.getByRole('switch', { name: '尽量不用反证法', exact: true });
      assert(!await force.isChecked()); assert(await avoid.isChecked());
      await force.check();
      await box.locator('.passumption').waitFor();
      assert(!await avoid.isChecked()); assert(await force.isChecked());
      assert.match(await box.locator('.proof-status').innerText(), /已通过形式化校验/);
      assert.match(await box.locator('.passumption').innerText(), /反证假设/);
      let saved = await page.evaluate(() => JSON.parse(localStorage.getItem('14msv-proof-preferences')));
      assert.equal(saved.forceRefutation, true); assert.equal(saved.avoidRefutation, false);
      await avoid.check();
      await box.locator('.proof-status').filter({ hasText: '5 步 · 0 个分支' }).waitFor();
      assert(!await force.isChecked()); assert(await avoid.isChecked());
      assert.equal(await box.locator('.passumption').count(), 0);
      assert(await box.getByRole('switch', { name: '尽量不用分类讨论', exact: true }).isChecked());
      assert(await box.getByRole('switch', { name: '尽量不用高观察负担的中间结论', exact: true }).isChecked());
      saved = await page.evaluate(() => JSON.parse(localStorage.getItem('14msv-proof-preferences')));
      assert.equal(saved.forceRefutation, false); assert.equal(saved.avoidRefutation, true);
      assert.deepEqual(errors, []); console.log('PASS: 强制反证开关、互斥切换、自动重新生成和保存'); return;
    }
    if (deficit) {
      const groups = box.locator('.plocal-group'), units = box.locator('.plocal-unit'), finish = box.locator('.plocal-cover');
      assert.equal(await groups.count(), 2); assert.equal(await units.count(), 1); assert.equal(await finish.count(), 2);
      const text = await box.locator('.proof-content').innerText();
      assert(!/反证|分类|假设|未满|未填满|缺额|饱和|达到上界|[A-Z]\s*[+≤≥=]/.test(text));
      assert.equal(await box.locator('.proof-content .passumption, .proof-content .plemma').count(), 0);
      assert.match(text, /结论 2/); assert.match(text, /结论 4/);
      assert.match(await units.innerText(), /C有雷时，E无雷/);
      assert.match(await finish.last().innerText(), /结论 5：绿框无雷/);
      assert.equal(await groups.first().locator('.ptriple-line').count(), 2);
      assert.equal(await units.locator('.ptriple-line').count(), 1);
      assert.equal(await groups.last().locator('.ptriple-line').count(), 1);
      assert.equal(await finish.first().locator('.ptriple-line').count(), 1);
      assert.equal(await finish.last().locator('.new.target.safe').count(), 1);
      assert.deepEqual(errors, []);
      await box.screenshot({ path: '/tmp/local-relay-ui.png' });
      console.log('PASS: 小格组接力五图、逐图一两条线、无算式、引用正确、零分支');
      return;
    }
    if (multiRegion) {
      const card = box.locator('.pexact-partition');
      assert.equal(await card.count(), 1);
      assert.match(await card.innerText(), /a\. 蓝区恰有/);
      assert.match(await card.innerText(), /b\. 橙区恰有/);
      assert.match(await card.innerText(), /c\. 紫区恰有/);
      assert.match(await card.innerText(), /d\. 青区恰有/);
      assert.equal(await card.locator('.ptriple-line').count(), 2);
      assert.deepEqual(errors, []);
      await box.screenshot({ path: '/tmp/multi-region-ui.png' });
      console.log('PASS: 四区域同图、a–d 精确结论、彩色三连来源、零分支');
      return;
    }
    if (forward) {
      const card = box.locator('.ptriple-forward');
      assert.equal(await card.count(), 1);
      const text = await card.innerText();
      assert.match(text, /绿框必为空/); assert(!/正向蕴含覆盖/.test(text));
      assert.match(text, exact ? /由结论 1a，[^。]*恰有 1 颗雷/ : /由结论 2，A \+ B \+ C ≥ 1/);
      assert.match(text, exact ? /若 A 有雷，则由蓝色无三连，C 无雷/ : /若 A 有雷，则由蓝色无三连，B 无雷/);
      assert(!/(?:^|[，；\n])[A-Z] (?:= [01]|≤ 0)|⇒/.test(text));
      assert.match(await box.innerText(), /恰有 1 颗雷/);
      assert.match(await box.innerText(), /恰有 2 颗雷/);
      assert.match(text, exact ? /由结论 1b，蓝区恰有 2 颗雷，因此 D、E 有雷/ : /由结论 \d+[a-z]，蓝区恰有 2 颗雷，因此 E、F 有雷/);
      assert(!/精确雷数扣去|D \+ E = 2/.test(text));
      assert.equal(await card.locator('.pfig .pc.wr-blue').count(), 2);
      assert.equal(await box.locator('.pexact-partition').count(), 1);
      const partition = box.locator('.pexact-partition').last();
      if (exact) {
        assert.match(await partition.innerText(), /a\. 蓝区恰有 1 颗雷\s+b\. 橙区恰有 2 颗雷/);
        assert.equal(await partition.locator('.pfig .pc.wr-blue').count(), 2);
        assert.equal(await partition.locator('.pfig .pc.wr-orange').count(), 3);
      } else assert.match(await partition.innerText(), /c\./);
      assert.equal(await partition.locator('.ptriple-line').count(), 2);
      assert(!/未填满|临时条件|假设|反证|它|自身|总数/.test(text));
      assert.equal(await card.locator('.new.target.safe').count(), 1);
      assert(await card.locator('.ptriple-line').count() >= 3);
      assert.equal(await card.locator('.ptriple-line-label').count(), 0);
      assert.deepEqual(errors, []);
      await box.screenshot({ path: '/tmp/triple-forward-ui.png' });
      console.log('PASS: 正向蕴含图卡、彩色三连线、零分支与浏览器无异常');
      return;
    }
    assert.equal(await box.locator('.proof-content .pstep.pformula').count(), absorb ? 4 : short || mine || clique ? 0 : capacity ? 2 : packed ? 0 : overlap ? 3 : 2);
    assert.equal(await box.locator('.proof-content .pstep.pformula .pfig').count(), absorb ? 8 : short || mine || clique ? 0 : capacity ? 4 : packed ? 0 : overlap ? 6 : 4);
    assert(!/反证|分类|假设/.test(await box.locator('.proof-content').innerText()));
    assert.match(await box.innerText(), absorb ? /计入 B 的一雷/ : mine ? /2 − 1 = 1/ : short || clique ? /至少一个候选组全雷/ : packed ? /至少一个候选组全为雷/ : overlap || capacity ? /全部候选雷位/ : /4 − 2 = 2/);
    if (absorb) {
      const text = await box.locator('.ptriple-clique').innerText();
      assert.match(text, /A \+ C \+ E ≤ 2/);
      assert.match(text, /A \+ B ≤ 1/);
      assert.match(text, /D = 0；B \+ C ≤ 1/);
      assert.match(text, /A.*由青线及已知雷排空；.*C.*由 B \+ C ≤ 1 的临时条件排空/);
      assert.match(text, /A \+ C \+ E ≤ 2（仅由粉线的无三连约束）/);
      assert(!/起始格组：.*上述未满条件/.test(text));
      const lineColors = await box.locator('.ptriple-clique .ptriple-line').evaluateAll(nodes => nodes.map(n => n.dataset.color));
      assert.equal(new Set(lineColors).size, 5);
      assert.deepEqual(lineColors, ['#4ea3ff', '#ff9f43', '#2fe0c8', '#c08cff', '#ff87b3']);
      assert.equal(await box.locator('.ptriple-clique .ptriple-line-label').count(), 0);
      assert(await box.locator('.ptriple-clique .ptriple-line').evaluateAll(nodes => nodes.every(n => !n.hasAttribute('data-label'))));
      assert(!/[蓝橙青紫粉绿黄灰]线[①-⑳]/.test(text));
      assert.match(text, /1 \+ 1 = 2 ≤ 2/);
      assert.match(text, /B = 0 时，A \+ B \+ C \+ E = A \+ C \+ E ≤ 2/);
      assert(!/它|自身|总数/.test(text));
      assert.match(text, /A \+ B \+ C \+ E ≤ 2/);
      assert.match(text, /总容量 ≤ 2 = 2/);
      assert.match(text, /因此至少一个候选组全雷/);
      assert(!/要凑够.*必须有雷/.test(text));
    }
    if (mine) {
      const cards = box.locator('.pclique-count');
      assert.equal(await cards.count(), 2);
      assert.equal(await cards.first().locator('.ptriple-line').count(), 3);
      assert.match(await cards.first().innerText(), /A \+ B \+ C ≤ 1/);
      assert.match(await cards.last().innerText(), /A \+ B \+ C \+ D = 2/);
      const labels = async card => card.locator('.pfig .pc .pbadge').evaluateAll(nodes =>
        nodes.map(n => ({ label: n.textContent, cell: n.parentElement.getAttribute('style') })));
      const first = await labels(cards.first()), last = await labels(cards.last());
      for (const a of first) assert(last.some(b => b.label === a.label && b.cell === a.cell));
      assert(!/取整|除以|三连关系：/.test(await cards.allInnerTexts().then(x => x.join(''))));
    }
    if (clique || short || absorb) {
      const card = box.locator('.ptriple-clique');
      assert.equal(await card.count(), 1);
      assert.equal(await card.locator('.ptriple-line').count(), absorb ? 5 : short ? 3 : 4);
      assert.equal(await card.locator('.new.target.safe').count(), 1);
      assert.equal(await card.locator('.new.mine, .assumed').count(), 0);
      assert(!/三连关系：|—|反证|假设|分类|取整/.test(await card.innerText()));
    }
    if (capacity) {
      const card = box.locator('.ptriple-cover');
      assert.equal(await card.count(), 1);
      assert.equal(await card.locator('.flag.wr-orange').count(), 2);
      assert.equal(await card.locator('.blank.wr-blue').count(), 2);
      assert(!/取整|除以|假设|反证/.test(await box.locator('.proof-content').innerText()));
      assert.equal(await card.locator('.ptriple-line').count(), 2);
      assert(!/三连关系：|—/.test(await card.innerText()));
    }
    if (packed) {
      const card = box.locator('.ptriple-pack');
      assert.equal(await card.count(), 1);
      assert.equal(await card.locator('.blank.wr-blue').count(), 2);
      assert.equal(await card.locator('.blank.wr-orange').count(), 1);
      assert.equal(await card.locator('.flag.wr-gold').count(), 1);
      assert.equal(await card.locator('.new.target.safe').count(), 1);
      assert.equal(await card.locator('.new.mine, .assumed').count(), 0);
      assert(!/反证|假设|分类|取整|除以/.test(await card.innerText()));
      assert.equal(await card.locator('.ptriple-line').count(), 2);
      assert(!/三连关系：|—/.test(await card.innerText()));
    }
    if (overlap) {
      const cover = box.locator('.ptriple-cover');
      assert.equal(await cover.count(), 1);
      assert.equal(await cover.locator('.pfig').count(), 1);
      assert.equal(await cover.locator('.pfig .mine.wr-orange').count(), 2);
      assert.equal(await cover.locator('.pfig .blank.wr-blue').count(), 2);
      assert(!/取整|除以|反证|假设/.test(await cover.innerText()));
      assert.equal(await cover.locator('.ptriple-line').count(), 2);
      assert(!/三连关系：|—/.test(await cover.innerText()));
    }
    await page.locator('#proofPanel').screenshot({ path: absorb ? '/tmp/14msv-triple-absorb-proof.png' : short ? '/tmp/14msv-triple-short-proof.png' : mine ? '/tmp/14msv-triple-mine-proof.png' : clique ? '/tmp/14msv-triple-clique-proof.png' : capacity ? '/tmp/14msv-triple-capacity-proof.png' : packed ? '/tmp/14msv-triple-pack-proof.png' : overlap ? '/tmp/14msv-triple-overlap-proof.png' : '/tmp/14msv-triple-counts-proof.png' });
    assert.deepEqual(errors, []);
    console.log('PASS: ' + fixture.level + ' 真实可见盘面、单线索证据、' + steps + ' 张直接证明卡和零分支');
  } finally { await browser.close(); }
})().catch(e => { console.error(e); process.exitCode = 1; });
