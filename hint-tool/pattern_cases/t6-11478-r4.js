'use strict';
const assert = require('node:assert/strict');
const { Find, runCase, omitTripleWitness } = require('./t6-11478-r4-support');

module.exports = {
  board: {
    rows: [
      '..F2..',
      '..32..',
      '..?22.',
      '......',
      '4.....',
      '......',
    ],
    clues: [{ cell: 24, value: 4 }],
    triple: true,
    target: { cell: 18, value: 1 },
  },
  uses: ['remainder'],
  maxSteps: 2,
  find(ctx, st, target) {
    const { root, reads } = runCase(ctx, st, target, {
      clueCell: 24,
      groups: [[19, 25, 31]],
      rest: [18, 30],
      target: 18,
    });
    assert.equal(Find.prove({ ...ctx, triple: false }, st, target), null,
      '没有 [T] 时不能由这组三格推出目标');
    assert(omitTripleWitness(ctx, st, target, 24, 4, reads.sources[0].step.rule.from[0].cells),
      '去掉竖线三连限制后应存在目标为空的模型');
    return root;
  },
};
