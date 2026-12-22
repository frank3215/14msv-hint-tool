'use strict';
const assert = require('node:assert/strict'), fs = require('node:fs'), vm = require('node:vm');
const E = require('./engine'), I = require('./ihs'), P = require('./prover');
const sandbox = { window: { HintEngine: E }, HintEngine: E, HintProver: P, setTimeout: fn => { fn(); } };
vm.runInNewContext(fs.readFileSync(require.resolve('./replay.js'), 'utf8'), sandbox);
const Replay = sandbox.window.GameReplay;
const grid = rows => rows.join('').split('').map(ch => ch === 'F' ? { type: 'flag' } :
  ch === '?' ? { type: 'question' } : { type: 'unknown' });
async function test(flags, reject = false, change = false) {
  let state = 'original', clicks = 0, plays = 0, checked = false, requests = [];
  const original = ['F??', '?F?', '???'], reset = ['F?.', '?F?', '???'];
  const rules = { conn: false, quad: false, multi: false, liar: false, ...flags, total: flags.triple ? -1 : 2 };
  // For [T] alone, use two adjacent flags so its constraint is indispensable.
  if (flags.triple) { original[0] = 'FF?'; original[1] = '???'; reset[0] = 'FF.'; reset[1] = '???'; }
  const frame = async () => ({ N: 3, token: 'frame', window: 'game', level: 'same-level',
    gameRules: change && state !== 'original' ? { ...rules, triple: false } : rules,
    retry: { click: { x: 9, y: 9 }, viewport: {} }, failed: [], uncertain: [],
    geo: { W: 300, H: 300, rows: [1, 2, 3], cols: [1, 2, 3] },
    grid: grid(state === 'reset' ? reset : original), img: state });
  const run = Replay.restore({ frame, checkRules: async options => {
    checked = true;
    for (const key of E.ruleFlags) assert.equal(Boolean(options[key]), Boolean(rules[key]));
    if (reject) throw new Error('后端不支持规则');
  }, click: async () => { assert(checked); clicks++; state = 'reset'; },
  moves: async request => {
    requests.push(JSON.parse(JSON.stringify(request)));
    for (const key of E.ruleFlags) assert.equal(Boolean(request[key]), Boolean(rules[key]));
    const out = I.computeHintsJs(3, request.grid, { ...request, total: request.total >= 0 ? request.total : undefined });
    assert(!out.err, out.err);
    const forced = Array(9).fill(-1); out.backbone.forEach(x => { forced[x.cell] = x.value; });
    return forced;
  }, play: async (_token, batch) => { assert.equal(batch.length, 1); plays++; state = 'restored'; }, progress() {} });
  if (reject || change) {
    await assert.rejects(run, reject ? /不支持规则/ : /原关卡/);
    assert.equal(plays, 0); if (reject) assert.equal(clicks, 0);
  } else {
    const result = await run; assert.equal(result.replayed, 1); assert.equal(result.remaining, 0);
    assert.equal(clicks, 1); assert.equal(plays, 1); assert.equal(requests.length, 1);
  }
}
(async () => {
  for (const flags of [{}, { conn: true }, { quad: true }, { triple: true }, { multi: true }, { liar: true },
    { wall: true }, { conn: true, triple: true }, { multi: true, triple: true }, { multi: true, liar: true }]) await test(flags);
  await test({ triple: true }, true);
  await test({ triple: true }, false, true);
  console.log('PASS: 通用重放参数、[T] 独立求解、多个规则组合、能力拒绝前不重试及规则变化停止');
})().catch(e => { console.error(e); process.exitCode = 1; });
