'use strict';
const fs = require('fs');
const { computeHintsJs } = require('./ihs.js');

// [C]8x8-26-11624 progress board (14 clues, 5 flags, 3 question marks):
// same board used for the C# backend timing (see /tmp/hint_c.txt).
const N = 8;
const rows = [
  '........',
  '3.3.3.FF',
  '..213.42',
  '..3.3F?0',
  '......?1',
  '......F2',
  '.....4F?',
  '........',
];

const useProp = process.argv.includes('--prop');
const maxItersArg = process.argv.find(a => a.startsWith('--iters='));
const r = computeHintsJs(N, rows, {
  propagator: useProp,
  verbose: process.argv.includes('--verbose'),
  maxIters: maxItersArg ? parseInt(maxItersArg.split('=')[1], 10) : 300,
});
console.log('mode:', useProp ? 'JS CDCL + [C] propagator (lazy clause generation)' : 'JS CDCL + [C] CNF encoding');
if (r.err) { console.log('ERR', r.err); process.exit(1); }
const t = r.timing, s = r.stats;
console.log(`total ${t.totalMs}ms | backbone ${t.backboneMs}ms | per-target ${t.targetsMs}ms`);
console.log(`SAT calls ${s.calls} (backbone ${s.backboneCalls}) | build ${t.buildMs}ms | solve ${t.solveMs}ms`);
if (s.conflicts != null) console.log(`conflicts ${s.conflicts} | decisions ${s.decisions}`);
console.log('IHS iterations per target:', s.ihsIters.join(','));
console.log('per-target ms:', t.targetMs.join(','));
console.log('--- output ---');
console.log(r.lines.join('\n'));

// Compare with the C# server output if present (/tmp/hint_c_cs.txt)
const csPath = '/tmp/hint_c_cs.txt';
if (fs.existsSync(csPath)) {
  const cs = fs.readFileSync(csPath, 'utf8').trim().split('\n')
    .filter(l => l.startsWith('H ') || l.startsWith('U '));
  const js = r.lines.filter(l => l.startsWith('H ') || l.startsWith('U '));
  const same = cs.length === js.length && cs.every((l, i) => l === js[i]);
  console.log('--- compare with C# ---');
  console.log('C# H/U lines:', cs.length, 'JS H/U lines:', js.length, 'identical:', same);
  if (!same) {
    for (let i = 0; i < Math.max(cs.length, js.length); i++) {
      if (cs[i] !== js[i]) console.log(`diff @${i}\n  C#: ${cs[i]}\n  JS: ${js[i]}`);
    }
  }
}
