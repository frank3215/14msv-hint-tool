'use strict';
// [D] 相邻线索差二 + 高值独有三格直连块容量占满。
// R1 of [D]8x8-20-10110：线索 cell27=2、cell28=4（八邻域），目标 cell18=0。
// 高值独有外组 {21,29,37} 是竖直三连；D 下三格不能全雷（中心 29 会有两个
// 正交雷邻），故至多两雷；差为 2，逼出低值独有组 {18,26,34} 全空。
module.exports = {
  board: {
    rows: ['........', '........', '........', '...24...', '........', '........', '........', '........'],
    clues: [{ cell: 27, value: 2 }, { cell: 28, value: 4 }],
    domino: true,
    target: { cell: 18, value: 0 },
  },
  find: require('../count_bounds_core').proveDifferenceCapacity,
  uses: ['clue-difference-capacity'],
  maxSteps: 1,
  // 移除 [D] 前提后，该差容量证书必须被拒绝（普通规则下高值三格可全雷）。
  reject: { op: 'clue-difference-capacity', change: b => { b.domino = false; } },
};
