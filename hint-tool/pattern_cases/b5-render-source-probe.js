'use strict';

/*
 * One-shot bounded probe:
 * 1. run the two standard fixtures through the real no-options Prover;
 * 2. replay every B5 frozen proof through Certificate.verifyProof and the
 *    strict view with the complete generated trace.
 *
 * It intentionally does not call Prover.proveHint for the 670 frozen records.
 */
const assert = require('node:assert/strict');
const Support = require('./b5-render-source-support.js');
const Original = require('./b5-render-source-original.js');
const Promoted = require('./b5-render-source-promoted.js');
const Core = require('../proof_core.js');

function runFixture(fixture) {
  const N = fixture.input.N;
  const initial = Array.from(Core.parseRows(N, fixture.input.rows));
  const ctx = {
    ...fixture.board,
    N,
    clues: fixture.board.clues.map(item => ({ ...item })),
  };
  const root = fixture.find(ctx, initial, { ...fixture.input.target });
  assert(root?.direct);
  return root;
}

async function main() {
  runFixture(Original);
  console.log('PASS production find ' + Original.id + ' · default no options · 3 primitives · 1 card');
  runFixture(Promoted);
  console.log('PASS production find ' + Promoted.id + ' · default no options · 3 primitives · 1 card');
  const cohort = await Support.verifyFrozenCohort();
  assert.equal(cohort.total.errors, 670);
  assert.equal(cohort.total.accepted, 595);
  assert.equal(cohort.total.rejected, 75);
  console.log('PASS frozen B5 complete replay · 670 error records · ' +
    cohort.total.accepted + ' accepted / ' + cohort.total.rejected + ' multi-compare unresolved');
  console.log('PASS frozen source cohort manifest · hint-tool/pattern_cases/' +
    'b5-render-source-cohort.json · ' + cohort.manifestRecords +
    ' records match public View classification and card counts');
  console.log('accepted cards · ' + JSON.stringify(cohort.byCards));
  console.log('accepted families · ' + JSON.stringify(cohort.byPattern));
  console.log('source error kinds · ' + JSON.stringify(cohort.byError));
  console.log('rejections · ' + JSON.stringify(cohort.rejectionReasons));
}

if (require.main === module)
  main().catch(error => {
    console.error('FAIL: ' + (error.stack || error.message || error));
    process.exitCode = 1;
  });

module.exports = { main };
