'use strict';
// [X] 簇 I 推广：三条互不相交的私有臂段，定额 1+1+1 恰好占满总额剩余
// 3 个名额；任何两条线索（含 total）都不能定空外部格 O。
// 生产搜索入口 Cross.solveGoal 自行选出该 3 核；证书仍是 x-network。
const CP = require('../cross_proof');

module.exports = {
  board: {
    N: 8,
    cross: true,
    reach: 2,
    total: 6,
    rows: ['2F.??F.2', '.??????.', '.??????.', '??????.?', '????????', '.???????', 'F???????', '2..?????'],
    clues: [{ cell: 0, value: 2 }, { cell: 7, value: 2 }, { cell: 56, value: 2 }],
    target: { cell: 30, value: 0 },
  },
  find(ctx, st, target) {
    const solved = CP.solveGoal(ctx, st, target, { deadline: Date.now() + 2000 });
    if (!solved) return null;
    return { direct: true, steps: solved.steps };
  },
  uses: ['x-network'],
  reject: {
    op: 'x-network',
    change(board) { delete board.total; },
  },
};
