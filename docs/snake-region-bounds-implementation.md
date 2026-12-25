# S 大范围上界组合配方的独立实现

本次实现只新增一个候选组合模块、它的专项样例和本说明。未修改
`proof_composition.js`、`proof_operators.js`、共享图卡或页面，也未改变全局
`MAX_GROUP`。模块不新增数学算子；候选中的每一步都是已经注册并由公共
checker 重放的 `count.source`、`count.snake-block-max3`、
`count.sum`、`count.remainder`、`count.conn-separator` 或 `count.fill`。

父代理已经把既有 `count.snake-block-max3` 与 P 分组登记进 Composition、
浏览器全局和默认 registry，四邻 `count.conn-separator` 也已可用，并把本模块
接入 `Operators` 的 Common/browser `ConnectedRegionBounds` 配方生成入口。
因此标准样例中的 `find` 现在直接调用无 options 的 `Prover.proveHint`，
返回的证书再由公共 `Certificate.verifyProof` 完整重放。

## 模块职责与接口

新模块为 `hint-tool/proof_connected_region_bounds.js`，CommonJS 与浏览器 UMD
均可在独立脚本中使用。主要导出如下。

```js
const Bounds = require('./proof_connected_region_bounds.js');

Bounds.VARIANT;   // 's-connected-region-bounds'
Bounds.RECIPE;    // 'connected-region-bounds'
Bounds.budgets;   // 只限制候选发现
Bounds.bridges(ctx, snapshot);
Bounds.generate(ctx, snapshot, objective, options);
Bounds.propose;   // generate 的别名
Bounds.recipe;    // 可交给父入口调用的 recipe 描述
Bounds.extension; // { recipes: { 'connected-region-bounds': recipe } }
```

`generate` 返回一个迭代器。每个候选都是完整的顺序片段：

```js
{
  steps,
  provider: 'composition',
  trust: 'atomic',
  variant: 's-connected-region-bounds',
  discoveryEffort: steps.length,
}
```

调用方应提供当前不透明状态和 registry：

```js
Bounds.generate(ctx, snapshot, objective, {
  state,
  registry,
  inspect, // 可省略；省略时用 registry 创建公共 inspector
});
```

`options.state` 必填的情形是快照中已经有可见事实；空事实的初始状态可由模块
用 `State.createState` 创建。模块生成每一步后都会通过给定公共 inspector
检查，再交给 Certificate runtime 重放。它不会提交调用方状态，也不会把预览
状态当成后续候选的事实来源。

`extension.recipes` 只是供父入口读取的描述对象。现有
`Composition.createRegistry` 只合并 `theories` 和 `operators`，不会自动装载
配方；生产入口由 `proof_operators.js` 直接迭代本模块的 `generate`。保留
`extension` 只是避免父入口再写一套名称或入口描述。

## 四邻桥只选计数范围

模块先取当前所有非安全格（未知格与已知雷格），按上下左右四邻建立无向图。
已知安全格不进入图。`bridges` 用 Tarjan 低链算法找桥边；删掉桥边后分别从
两端做四邻可达，得到两个非空格组。

目标只用于筛选“以该未知目标为桥端”的桥，并作为最后的门格。目标本身在
找桥时仍作为普通非安全节点留在图中；删去的是桥边，不是目标格。几何步骤
不假定目标为空或雷，也不生成任何格值。

对删桥后的两个范围，计数作用域取其中当前仍未知的格。已知雷格仍参与四邻
连通与桥判断，并把已授权总雷数减去全盘已知雷后，才得到剩余未知格上的
全盘精确计数。普通数字线索、`ctx.adj`、原始行串和证据列表都不被本模块
读取。

## 可变长上界覆盖

每个桥端目标要证明“另一侧至少一雷”，需要先给该侧以外的范围合成上界。
设当前所有未知格为 `U`，桥边分出两个未知范围 `A`、`B`：

- 为推出 `A` 至少一雷，对 `U \ A` 合成上界，再用全盘下界做
  `count.remainder(whole, cap(U \ A))`；
- 为推出 `B` 至少一雷，对 `U \ B` 合成上界，再做同一个
  `count.remainder`。

这样即使棋盘还有别的未知连通片，余数的格组仍精确等于桥的一侧，不会把
别的连通片误当成该侧。

上界目录有两个来源：

1. 当前快照已经公开的 `count.max` / `count.exact` 事实。若原格组包含已知
   安全格或已知雷，先用现有 `count.reduce-known` 化成当前未知格上的读数。
2. 已有 `proof_snake_block_count.js` 的真实 `generate` 输出。模块不手填
   2×2，也不按样例坐标挑块；生成器找到的完整原子若含有已知雷，同样先用
   `count.reduce-known` 去掉已知格。选中某块时，来源原子作为前缀步骤进入
   候选，随后 `count.sum` 引用的都是当时已经公开的计数命题。

对一个范围，模块在完全落在该范围内的上界中搜索**任意数量**的两两不交
子组。选中的子组与未覆盖格的物理上界一起进入一个 `count.sum`；若只剩一块
完整覆盖该范围，就直接使用该块，避免单项自加。未覆盖格由
`count.source` 的 `{kind:'capacity', cells}` 产生，每个未知格至多一雷。
这里没有“最多两块”“最多三块”或格组长度不得大于 8 的规则。N=11 样例的
一次 `count.sum` 接收三块，余数格组长度为 12，公共 checker 照常接受。

搜索先最小化证书步数，再减少额外块来源，最后用稳定签名定序。因此原盘
右上四格已有物理上界就足够使下方非空时，不需要再发布右上 2×2 的 `max 3`
事实。

## 发现预算

预算只约束候选组合，不进入任何数学 checker：

| 预算 | 默认值 | 作用 |
| --- | ---: | --- |
| `blockWork` | 4096 | 传给已有 snake-block generator 的扫描预算 |
| `bridgeWork` | 4096 | 四邻找桥与删边分区的遍历预算 |
| `catalogWork` | 4096 | 收集公开上界与 block 候选的工作量 |
| `coverWork` | 4096 | 枚举不交上界子组的递归节点数 |
| `candidates` | 8 | 一次调用最多产出的完整候选数 |

可通过 `{ budgets: { coverWork: ... } }` 或同名顶层选项覆盖。非法负值会被
拒绝。预算耗尽只是截断本轮候选发现，不改变任何算子的接受条件；模块也
不读取或放宽 `proof_operators.js` 的 `MAX_GROUP`。

## 原盘实际 source 链

输入与冻结记录
`normal:S:5x5/[S]5x5-10-12508@r9` 逐字一致。标准入口调用无 options 的
`Prover.proveHint`，公共 `Certificate.verifyProof` 重放以下完整 10 步；
全部步骤都在 `Certificate.directGoalSteps` 的中心目标读取链上。

```text
1  count.source                 total -> U exact 10
2  count.snake-block-max3@15    {15,16,20,21} max 3
3  count.snake-block-max3@17    {17,18,22,23} max 3
4  count.source                 capacity -> {14,19,24} max 3
5  count.sum                    L={14,...,24} max 9
6  count.remainder              U(10) - L(9) -> R={3,4,8,9} min 1
7  count.source                 capacity -> R={3,4,8,9} max 4
8  count.remainder              U(10) - R(4) -> L min 6
9  count.conn-separator         L min 6 与 R min 1，门格 [9] -> [9] min 1
10 count.fill                   [9] min 1 -> cell 9 是雷
```

下方 11 格实际由两块不交 2×2 与剩余 3 格物理上界合成。生成器在等价的
最大覆盖中按稳定签名选到了上方列出的两块与余格 `{14,19,24}`；它们与
左下/右下两块的组合在数学上完全等价，数量与上界都是“两块 2×2 + 三格
物理界 -> max 9”。右上 2×2 的 block 上界没有进入证书。右上物理上界
`max 4` 已足够推出下方 `min 6`，所以目标读取链上的更强结论也不是冗余
前提。

## N=11 真实推广

`s5-12508-r9-research` 的两片 2×6 推广盘有两个各 12 格的未知范围，唯一
四邻桥为 `16-27`。生产入口从 11×11 全盘中找到有效 2×2 候选，再自行选出
每侧三块互不重叠、恰好铺满该侧的块。无 options 的生产证书共 13 步：

```text
1  count.source            total -> U exact 10
2-4 count.snake-block-max3  桥下方 B 的 {27,28},{29,30},{31,32} 起始三块
5  count.sum               B max 9
6  count.remainder         U(10) - B(9) -> A min 1
7-9 count.snake-block-max3  桥上方 A 的 {0,1},{2,3},{4,5} 起始三块
10 count.sum               A max 9
11 count.remainder         U(10) - A(9) -> B min 1
12 count.conn-separator    A min 1 与 B min 1，门格 [16] -> [16] min 1
13 count.fill              [16] min 1 -> cell 16 是雷
```

每侧三个 block 都是完整 2×2，检查时实际使用的 `sum` 前提数都是 3，格组
长度都是 12，超过旧局部组合常用的 8 格，但没有改动 `MAX_GROUP`。

## 关键条件必需性

生产探针沿公共 `Certificate` 的真实前提解析每一步来源，不按算子名计数。

1. **必须启用 `[S]`。** 模块的 `guard` 要求 `ctx.snake === true`，
   `count.snake-block-max3` 的公共 checker 也只对启用 `[S]` 的盘面接受
   2×2 上界；总数来源本身不依赖 `[S]`。
2. **必须有已授权全盘计数。** 模块只从 `ctx.total` 或已发表的全盘精确计数
   建立基数，不读取线索或行串补总数。没有这个基数时 `generate` 不产出
   候选；实际两例的首步都是 `count.source` 发布 `U exact 10`。
3. **桥两侧都必须得到正下界。** 实际 trace 中 `count.conn-separator` 的
   两个前提分别解析为两次 `count.remainder` 发布的 `min 1`，且两次余数
   各自解析为「总数来源 + 对侧上界」：推广盘的对侧上界是三块合成的
   `max 9`，原盘分别是两块加三格合成的 `max 9` 和右上四格的物理
   `max 4`。公共 checker 在完整重放中同时核对两侧和门格。
4. **门格必须是桥端。** 实际证书的 separator 门格分别是原盘 `[9]` 和推广
   `[16]`，与生产目标的桥端一致；桥只用于分范围和选门格，不预设目标值。
5. **原盘两块上界缺一不可。** `count.sum` 的两个前提实际解析为两块真实
   2×2 来源，第三个前提是未覆盖的 `[14,19,24]` 物理上界。若删去任一块，
   保留一块占 4 格、最多 3 颗，剩余 7 格物理上界为 7，合计仍是
   `3 + 7 = 10`，不能推出右上至少一雷。
6. **N=11 每侧三块缺一不可。** 六块均通过 `Block.blockAt` 核对为真实
   2×2，每侧三块两两不交并恰好覆盖该侧 12 格。每个 `count.sum` 恰好有三
   个前提，且逐个解析到这三个真实 block 来源；两个 `count.sum` 分别进入
   一次 `count.remainder`，没有装饰性步骤。若删去任一块，保留两块最多
   6 颗，余下 4 格物理上界为 4，合计仍为 `3 + 3 + 4 = 10`，等于总数，
   无法得到另一侧的 `min 1`。

## 专项验证与当前边界

运行：

```bash
node hint-tool/check_pattern.js s5-12508-r9-composition-original s5-12508-r9-composition-promoted
node hint-tool/pattern_cases/s5-12508-r9-composition-support.js
```

两个 fixture 均含标准 `board`、`find`、`uses` 和 `maxSteps`。`find` 从
公开盘面构造与冻结记录一致的输入，直接调用无 options 的
`Prover.proveHint(input)`；`uses` 覆盖完整链上的六种算子。实际结果：

- 原盘：`Prover.proveHint` 返回 `verified: true`；公共
  `Certificate.verifyProof` 成功重放全部 10 步，`directGoalSteps` 按顺序
  包含全部 10 步，无假设、无子证明。
- N=11 推广：`Prover.proveHint` 返回 `verified: true`；公共
  `Certificate.verifyProof` 成功重放全部 13 步，`directGoalSteps` 按顺序
  包含全部 13 步。六块实际依赖、每侧三块不交满覆盖与每块不可少均已由
  生产证书探针核对。
- `check_pattern.js` 同时核对 `uses` 中每个算子确实出现在目标的真实依赖链
  上，以及步数不超过承诺的 10/13 步。

本配方已经由父代理接入默认生产入口，上述命令就是无 options 生产验收。
本轮只验证标准原例与 N=11 推广，没有运行全量回归或浏览器测试；共享图卡、
页面的接入与展示由父代理继续审核。本模块不要求修改 `Composition` 或全局
`MAX_GROUP`。

对无法由授权总数、公开上界和四邻桥清楚解释的盘面，模块直接不产出候选，
不增加枚举兜底或未解释的长传播步骤。

## 修改文件

- `hint-tool/proof_connected_region_bounds.js`
- `hint-tool/pattern_cases/s5-12508-r9-composition-original.js`
- `hint-tool/pattern_cases/s5-12508-r9-composition-promoted.js`
- `hint-tool/pattern_cases/s5-12508-r9-composition-support.js`
- `docs/snake-region-bounds-implementation.md`
