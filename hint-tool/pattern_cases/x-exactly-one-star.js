'use strict';
// [X] 簇 II 推广：两片私有基数段 + 三叶等一星簇 + 唯一余量格。
// 必须合用全部 5 条线索（任删一条夹逼失效）；容量把中心夹到空、余量格清空。
// 证书仍是单个 x-network，不新增平行校验器。
const CP = require('../cross_proof');

module.exports = {
  board: {
    N: 9,
    cross: true,
    reach: 2,
    total: 7,
    rows: ['2F..?????', '.??1?????', '.????????', '.1?.?????', '????????.', '???1?????', '????????.', '???.????F', '??????..2'],
    clues: [
      { cell: 28, value: 1 }, { cell: 12, value: 1 }, { cell: 48, value: 1 },
      { cell: 0, value: 2 }, { cell: 80, value: 2 },
    ],
    target: { cell: 44, value: 0 },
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
