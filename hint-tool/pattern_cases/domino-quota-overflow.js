'use strict';
// [D] 共享格上界 -> 名额缺口 -> 闭合搭档对唯一出口。
// 原盘 [D]8x8-20-11984 round5 cell62=(7,6)：
//   线索 45=(5,5)=1 的未知邻格 {36,37,38,46,54}；线索 53=(6,5)=2 的未知邻格
//   {46,54,61,62}。共有 S={46,54}，低线索把 S 压到至多 1 雷；高线索还差 2，
//   独有 B={61,62} 至少 1 雷。61=(7,5) 除 62 外正交邻全是线索安全格，不能孤雷，
//   故唯一出口 62 必雷。两条线索单独都不能定 62（53 可由 {46,54} 成对满足）。
module.exports = {
  source: { rank: 1, note: '[D]8x8-20-11984 round5 cell62' },
  board: {
    rows: [
      '.F3F....',
      '3.5.4...',
      '..F.....',
      '.?......',
      '........',
      '...211..',
      '....12..',
      '....1...',
    ],
    clues: [
      { cell: 45, value: 1 },
      { cell: 53, value: 2 },
    ],
    domino: true,
    target: { cell: 62, value: 1 },
  },
  find: require('../proof_rules').proveDominoQuotaOverflowGoal,
  uses: ['domino-quota-overflow'],
  maxSteps: 1,
  // 抽掉缺口线索 53 后只剩容量线索，算子必须被拒绝。
  reject: {
    op: 'domino-quota-overflow',
    change: b => { b.clues = b.clues.filter(c => c.cell !== 53); },
  },
};
