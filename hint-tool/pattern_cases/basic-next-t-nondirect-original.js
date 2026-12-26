'use strict';
const Support = require('./basic-next-t-nondirect-support');

module.exports = {
  board: Support.clone(Support.ORIGINAL_BOARD),
  uses: ['total-triple-capacity'],
  maxSteps: 1,
  find(ctx, initial, target) {
    return Support.defaultProof(ctx, target).root;
  },
  reject: {
    op: 'total-triple-capacity',
    change(board) {
      board.total = 25;
      if (Array.isArray(board.evidence))
        for (const item of board.evidence)
          if (item && item.kind === 'total') item.value = 25;
    },
  },
};
