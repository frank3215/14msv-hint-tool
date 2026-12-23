'use strict';
// [D] 路径护盾的旋转推广：原 9261 盘顺时针旋转 90°，线索与目标坐标随之旋转。
// 同一图关系应仍由同一通用算子找到，不依赖绝对坐标或朝向。
module.exports = {
  source: { rank: 2, note: '9261 state5 rotated 90°' },
  board: {
    rows: [
      '.F??.?',
      '3.22F2',
      '..3?.3',
      '.....F',
      '....4.',
      '......',
    ],
    clues: [{ cell: 14, value: 3 }],
    domino: true,
    target: { cell: 26, value: 0 },
  },
  find: (ctx, st, goal) =>
    require('../proof_rules').proveDominoPathShieldGoal(ctx, st, goal),
  uses: ['domino-path-shield-safe'],
  maxSteps: 1,
  reject: {
    op: 'domino-path-shield-safe',
    change: b => { b.rows[3] = '......'; }, // 移除旋转后位于 (3,5)=cell23 的已知旗
  },
};
