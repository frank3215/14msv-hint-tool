'use strict';

// Read-only X5 cohort verification. This replays archived certificates through
// the public Certificate registry and runs the strict complete View. It does
// not call P.proveHint again: this is certificate verification/render, not a
// fresh no-options search scan.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const readline = require('node:readline');
const zlib = require('node:zlib');
const Certificate = require('../proof_certificate');
const CrossView = require('../proof_cross_count_view');
const Support = require('./x5-render-count-support');

const RESULTS =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/frozen-replay-5fd42c8-cohort/runs/X-5/results.jsonl.gz';

async function main() {
  const counts = {
    records: 0, replayed: 0, noProof: 0, errors: 0, verified: 0,
    rendered: 0, replayedUnclaimed: 0,
    safeSingle: 0, safeMulti: 0, mineSingle: 0, mineMulti: 0,
  };
  const input = fs.createReadStream(RESULTS).pipe(zlib.createGunzip());
  const lines = readline.createInterface({ input, crlfDelay: Infinity });
  for await (const line of lines) {
    if (!line) continue;
    counts.records++;
    const record = JSON.parse(line);
    if (record.status === 'replayed') {
      counts.replayed++;
      const replay = Certificate.verifyProof(structuredClone(record.result.proof));
      assert.equal(replay.ok, true, record.id + ': ' + (replay.errors || []).join('；'));
      const rendered = CrossView.renderChain(record.result.proof, replay.trace);
      assert.equal(rendered, null,
        record.id + ': 两步完整 View 不应抢接已经由其他链重放的证明');
      counts.replayedUnclaimed++;
    }
    else if (record.status === 'no-proof') counts.noProof++;
    else if (record.status !== 'error') {
      throw new Error('未知冻结状态：' + record.status);
    } else {
      counts.errors++;
      const proof = record.result.proof;
      const replay = Certificate.verifyProof(structuredClone(proof));
      assert.equal(replay.ok, true, record.id + ': ' + (replay.errors || []).join('；'));
      counts.verified++;
      const rendered = CrossView.renderChain(proof, replay.trace);
      assert(rendered, record.id + ': 完整 View 没有接受已重放错误证书');
      counts.rendered++;
      assert.equal(rendered.cards.length, 1);
      assert.deepEqual(rendered.cards[0].recordIndices, [0, 1]);
      const info = rendered.analysis.source;
      Support.assertChainPresentation(rendered, info, record.id);
      const multi = info.cells.length > 1;
      const key = info.need === 0 ? 'safe' : 'mine';
      counts[key + (multi ? 'Multi' : 'Single')]++;
    }
  }
  assert.equal(counts.records, 2117);
  assert.equal(counts.replayed, 738);
  assert.equal(counts.noProof, 0);
  assert.equal(counts.errors, 1379);
  assert.equal(counts.verified, 1379);
  assert.equal(counts.rendered, 1379);
  assert.equal(counts.replayedUnclaimed, 738);
  console.log(JSON.stringify({
    ok: true,
    mode: 'certificate-replay-and-strict-view-render-only',
    note: '未重复运行 P.proveHint；不是新的 no-options 搜索扫描',
    counts,
  }, null, 2));
}

if (require.main === module)
  main().catch(error => {
    console.error(error.stack || error);
    process.exitCode = 1;
  });

module.exports = { main };
