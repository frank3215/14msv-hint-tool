'use strict';
const assert = require('node:assert/strict');
const { Find, runCase, omitTripleWitness } = require('./t6-11478-r4-support');

module.exports = {
  board: {
    rows: [
      '?????',
      '?...?',
      '?.6.?',
      '?...?',
      '?????',
    ],
    clues: [{ cell: 12, value: 6 }],
    triple: true,
    target: { cell: 11, value: 1 },
  },
  uses: ['remainder'],
  maxSteps: 3,
  find(ctx, st, target) {
    const { root, reads } = runCase(ctx, st, target, {
      clueCell: 12,
      groups: [[6, 7, 8], [16, 17, 18]],
      rest: [11, 13],
      target: 11,
    });
    const finalRule = root.steps.at(-1).rule;
    assert.equal(finalRule.from.length, 3, '两条三连上界都必须进入同一 remainder');
    for (const source of reads.sources) {
      const omitted = source.step.rule.from[0].cells;
      assert(omitTripleWitness(ctx, st, target, 12, 6, omitted),
        '删去任一条三连限制后都应存在目标为空的模型：' + omitted.join(','));
    }
    assert.equal(Find.prove({ ...ctx, triple: false }, st, target), null,
      '没有 [T] 时不能推出目标');
    return root;
  },
};
