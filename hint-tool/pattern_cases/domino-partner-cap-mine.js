'use strict';
// [D-PC] 搭档容量算子 domino-partner-cap-mine 的原盘代表（9261 state7，目标 (1,5)）。
// 只用 #1 证据线索 20=(4,3)=3、31=(6,2)=3 与 [D] 规则，不使用全盘总雷数。
//   线索20 的未知邻 U={15,21,25,26,27}，还需 3 雷；其中两对“至多一雷”：
//     {25,26}：25 正交贴着已知雷 24，若 25/26 同雷，25 就有两个雷邻；
//     {21,27}：饥饿链——已知雷24 的未知正交候选 {25,30} 恰一雷，线索31 代入后
//              若 21/27 同雷互配会封死 26，迫使 32 为雷，而 32 正交邻全非雷、无搭档。
//   两对各至多 1 雷，自由格只剩目标 15（注：15 即本算子定格的中间雷），
//   除 15 外最多容纳 2 雷 < 需要 3，故 15 必雷。随后三格块 3-9-15 排空 9，
//   已知雷 3 只剩 4 可配，目标 4 必雷。
// 单删线索31 后饥饿链失去支持线索，{21,27} 容量见证无法重算，算子必须被拒绝。
module.exports = {
  source: { rank: 1, note: 'user-9261 state7 first #1' },
  board: {
    rows: [
      '?23F..',
      '.F..4.',
      '?2?...',
      '?23.?.' ,
      'F.....',
      '.3....',
    ],
    clues: [
      { cell: 20, value: 3 },
      { cell: 31, value: 3 },
    ],
    domino: true,
    target: { cell: 4, value: 1 },
  },
  find: require('../proof_rules').proveDominoPartnerCapChainGoal,
  uses: ['domino-partner-cap-mine', 'domino-run-cap', 'domino-partner-mine'],
  maxSteps: 3,
  reject: {
    op: 'domino-partner-cap-mine',
    change: b => { b.clues = b.clues.filter(c => c.cell !== 31); },
  },
};
