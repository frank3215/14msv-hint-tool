'use strict';
// [D] 同一范式的 L 形/旋转推广盘：高值线索 (0,2)=4 的独有外组
// {3=(0,3),8=(1,3),7=(1,2)} 是以 8 为拐角的 L 三格组（不是直三连）。
// 低值线索 (0,0)=2 的独有格只有目标 5=(1,0)；两线索公共邻格为 {1,6}。
// D 下 L 三格不能全雷（拐角 8 会有 3、7 两个正交雷邻），至多两雷；
// 线索差为 2，逼出目标 5 为空。任何单条线索或关闭 D 都推不出 5 必空。
module.exports = {
  board: {
    rows: ['2.4..', '.....', '.....', '.....', '.....'],
    clues: [{ cell: 0, value: 2 }, { cell: 2, value: 4 }],
    domino: true,
    target: { cell: 5, value: 0 },
  },
  find: require('../count_bounds_core').proveDifferenceCapacity,
  uses: ['clue-difference-capacity'],
  maxSteps: 1,
  reject: { op: 'clue-difference-capacity', change: b => { b.domino = false; } },
};
