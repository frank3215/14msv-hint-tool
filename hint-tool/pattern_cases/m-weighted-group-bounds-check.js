'use strict';

// One-command validation for the uniform-group proof, default search chains,
// strict reader, stronger k=2 replay, and every rejection case.
require('./m5-12885-r10-research.js');
const { checkPattern } = require('../check_pattern.js');
const Support = require('./m-weighted-group-bounds-support.js');
const Original = require('./m-weighted-group-bounds-original.js');
const K2 = require('./m-weighted-group-bounds-k2.js');

for (const [name, fixture] of [['original', Original], ['k2', K2]]) {
  const result = checkPattern(fixture);
  console.log(
    `PASS pattern-${name} · ${result.ops.join(' → ')}` +
    ` · 关键前提移除后拒绝 ${result.negative}`,
  );
}
Support.runAll();
