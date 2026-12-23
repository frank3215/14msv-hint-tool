'use strict';
// [D-PC] domino-partner-cap-mine 的最小推广：只含一条“搭档饥饿链”容量对（无已知雷接触型），
// 几何改为横向、出口贴底角；主线索 24=(4,4)=3 与支持线索 36=(6,2)=3 分离。
//   主线索24 的未知邻 U={25,30,31,32}，需 3 雷；相邻对 {31,32} 由饥饿链证明至多 1 雷
//   （已知雷35 的候选 {28,42} 恰一；支持线索36 代入后桥30 被封，逼出出口37 为雷却无搭档）。
//   于是除目标25 外最多 2 雷 < 3，25 必雷。
// 与原盘的关键差异：容量只靠一条饥饿链（原盘需接触型+饥饿型两对合用），且任一单线索都
// 无法产生该容量——删支持线索36 后饥饿见证无法重算，算子必须被拒绝。
module.exports = {
  source: { rank: 1, note: 'minimal partner-starvation-only horizontal gadget' },
  board: {
    rows: [
      '.......',
      '.......',
      '..???..',
      '..?3...',
      '.?.....',
      'F3.....',
      '.??....',
    ],
    clues: [
      { cell: 24, value: 3 },
      { cell: 36, value: 3 },
    ],
    domino: true,
    target: { cell: 25, value: 1 },
  },
  find: (ctx, st, goal) => {
    const step = require('../proof_rules').createLocalRules(ctx).partnerCapCandidates(st)
      .find(s => s.rule?.type === 'domino-partner-cap-mine' &&
        s.conclusions.some(c => c.cell === goal.cell && c.val === goal.value));
    return step ? { assume: null, direct: true, steps: [step] } : null;
  },
  uses: ['domino-partner-cap-mine'],
  maxSteps: 1,
  reject: {
    op: 'domino-partner-cap-mine',
    change: b => { b.clues = b.clues.filter(c => c.cell !== 36); },
  },
};
