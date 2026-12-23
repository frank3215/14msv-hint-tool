'use strict';
// [D] 路径护盾代表样例：9261 推进盘 #1（仅 (4,3)=3 + [D] 最小证据）。
// 线索未知邻格在棋盘上排成链，端点分叉的两条配对路径都封死目标 (4,5)=cell22。
module.exports = {
  source: { rank: 1, note: '9261 state5 minimal-evidence path shield' },
  board: {
    rows: [
      '?23F..',
      '.F..4.',
      '?2?...',
      '?23...',
      'F.....',
      '.3....',
    ],
    clues: [{ cell: 20, value: 3 }],
    domino: true,
    target: { cell: 22, value: 0 },
  },
  find: (ctx, st, goal) =>
    require('../proof_rules').proveDominoPathShieldGoal(ctx, st, goal),
  uses: ['domino-path-shield-safe'],
  maxSteps: 1,
  reject: {
    op: 'domino-path-shield-safe',
    // 关键前提：把链中 E=25 与已知旗 24 的相邻关系破坏——将旗 24 改回未知，
    // 则 A 安全分支的“E 必配旗”不再成立，枚举/角色见证必须被拒绝。
    change: b => { b.rows[4] = '......'; },
  },
};
