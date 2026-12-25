'use strict';

// One command for the reviewed local/global relay and proof presentation slice.
const path = require('node:path');
const { spawnSync } = require('node:child_process');

const checks = [
  ['test_local_clue_rules.js'],
  ['test_global_local_clue_rules.js'],
  ['pattern_cases/l5-direct-readable-support.js'],
  ['test_wall_projected_enumeration_view.js'],
  ['test_proof_writer.js'],
  ['test_mixed_mode_manifest.js'],
  ['check_pattern.js', 'c8-long-next-original', 'c8-long-next-promoted'],
];

for (const [file, ...args] of checks) {
  const result = spawnSync(process.execPath, [path.join(__dirname, file), ...args], {
    cwd: path.resolve(__dirname, '..'),
    stdio: 'inherit',
  });
  if (result.error) {
    console.error(result.error.message);
    process.exit(1);
  }
  if (result.status !== 0) process.exit(result.status || 1);
}
console.log('PASS: 简单证明与混合规则当前切片验收');
