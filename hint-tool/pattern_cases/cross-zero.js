'use strict';
// [X] 单十字零：边线索 0 的整条十字未知臂全空。
// 生产搜索入口 proof_search 与本样例共用 Cross.solveGoal；这里直接取其证书节点。
const CP = require('../cross_proof');

module.exports = {
  board: {
    N: 5,
    cross: true,
    reach: 2,
    rows: ['.....', '.....', '0....', '.....', '.....'],
    clues: [{ cell: 10, value: 0 }],
    target: { cell: 0, value: 0 },
  },
  find(ctx, st, target) {
    const solved = CP.solveGoal(ctx, st, target, { deadline: Date.now() + 2000 });
    if (!solved) return null;
    return { direct: true, steps: solved.steps };
  },
  uses: ['x-clue-fill'],
};
