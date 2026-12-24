当前接入状态：默认 registry、默认 `P.proveHint` 与公共重放已接入 `x.count-source`。
共享 writer 已挂接专用 X 来源图卡；原盘实际输出四卡，后续格组组合复用已有 writer。
各卡文字与实际浏览器视觉均已通过父代理核对。下文记录各阶段的研究，旧的“尚未接入”判断属于历史状态。

# X5-8955 r0：十字线公共臂直证与独立 X 计数来源桥

研究对象是
`/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/x5-first-pending.json`。
盘面是 5×5 的 `[X]` 规则，十字线 `reach=2`。默认目标格是 `cell=1`，结论为空。

原记录的状态是 `proofStatus="pending_audit"`、`humanReadableReview="pending"`、
`accepted=false`。它已有形式成立、证据边界成立的证书，等待的是人工可读性审核，
不是数学缺口。

## 原盘和最小证据

盘面如下，字母是本文为单格所加的单格标记，圈号标出两条授权线索：

```text
     c0 c1 c2 c3 c4
r0    .  A  B  ①  C
r1    3  .  .  D  .
r2    .  .  .  E  .
r3    3  F  G  ②  2
r4    .  .  .  H  .
```

严格证据只有两条：

- 线索①是 `cell=3` 的读数 1，十字线覆盖 `A、B、C、D、E` 五个未知格。
- 线索②是 `cell=18` 的读数 4，十字线覆盖 `D、E、F、G、H` 五个未知格。

其中 `A、B、C = {1,2,4}` 只在第一条十字线上，`D、E = {8,13}` 在两条线上，
`F、G、H = {16,17,23}` 只在第二条十字线上。`A = cell=1` 是绿框目标格。
盘面另外两个 `3` 和一个 `2` 只作为已翻开的安全格，它们的读数不进入证明，
也不使用总雷数。

## 可变通用命题

在任意尺寸的 `[X]` 盘面中，任取当前授权证据里的两条十字线线索。两条线的
`reach` 可以不同，棋盘边界可以裁短任意一条臂，线上也可以已有任意数量的旗。
先扣去各自线上的已知旗并排除已知安全格，再看两条线仍未知的格：

- 第一条线索独有的格，只落在第一条十字线上；
- 公共格，同时落在两条十字线上；
- 第二条线索独有的格，只落在第二条十字线上。

第二条线索的独有格全放雷仍不够它的读数时，缺少的雷必须落在公共格。
第一条线索还要的雷不超过公共格已经必有的雷时，第一条线索还要的雷全在公共格，
第一条线索的独有格全为空。

棋盘尺寸、两条线索的位置、各自 `reach`、边界裁剪、公共臂和独有臂的格数与形状、
已知旗数量都可以变化。这条命题不依赖本例的两条竖线、五个未知格或三格独有臂。

原盘中，第二条线索的独有格 `F、G、H` 全放雷仍少一颗雷，所以公共格 `D、E`
至少有一颗雷；第一条线索只数一颗雷，这一颗已经落在公共格，所以第一条线索的
独有格 `A、B、C` 全为空。

## 原盘的两卡直证

用蓝区标出第一条线索独有格 `A、B、C`，用斜纹公共区标出 `D、E`，
用橙区标出第二条线索独有格 `F、G、H`。两张卡只写正向的雷、空事实。

**D、E 中至少有一颗雷**

> 线索②的十字线共有五格未定，包括橙区的 F、G、H 和斜纹公共区的 D、E。
> 橙区三格全放雷，也只有三颗雷。线索②要四颗，所以斜纹公共区的 D、E 中至少有一颗雷。

**A、B、C 全为空**

> 线索①的十字线只有蓝区的 A、B、C 和斜纹公共区的 D、E，只数一颗雷。
> 斜纹公共区的 D、E 已经至少有一颗雷，线索①的一颗雷就在这里。
> 因此蓝区的 A、B、C 全为空，绿框 A 为空。

读者只要看两条十字线共用的 `D、E`，就能核对第二条线索为什么必须在公共区补雷，
再核对第一条线索为什么必须清空自己的独有区。卡片只写正向的雷空事实。

## 独立 X 来源模块

[proof_cross_count_source.js](../hint-tool/proof_cross_count_source.js) 只导入
`engine.js`。它不导入组合器、证书、搜索或展示层；模块自身不登记默认表，父任务
已在 `proof_composition.js` 显式接入其 operators。模块只提供一种来源算子
`x.count-source`，把一条授权 X 线索变成普通精确计数事实，供已有计数算子组合。

### 独立校验条件

`analyze` 和 `check` 都按以下条件重算，不信任调用者写入的格组或雷数：

1. 当前上下文必须是 `ctx.cross === true` 的纯 `[X]` 局面；被引用的线索格必须在
   `ctx.clues` 这份授权表中唯一匹配，且读数相同。盘面保留 `rows` 时，还要核对该格
   上的数字就是授权读数。
2. `reach` 取自授权线索，缺省时依次取 `ctx.reach` 和 2；它必须是合法正整数。
   来源直接调用 `E.crossRegion(N, cell, reach)` 取格，不读取也不改写 `ctx.adj`。
3. 线索格必须是已翻开的安全格。来源排除中心格，独立数出十字线内的已知旗和未定格；
   授权读数扣去已知旗后，所得雷数必须在零和未定格格数之间，且未定格不能为空。
4. 一条来源步骤必须无前提，只声明一个标准
   `{ theory: "count", body: { cells, side: "exact", value } }`。`cells` 正是当前
   未知的十字线格，`value` 正是扣除已知旗后的剩余雷数；`check` 从当前状态重新
   调用 `E.crossRegion` 核对这两项。

因此撤销授权线索、改动授权读数、让盘面数字与授权不符、移除已知旗或改变 `reach`
都会使旧来源声明失效。普通八邻格即使写成同样形状的计数声明，也会因与
`E.crossRegion` 重算结果不符而被 `check` 拒绝。

### 原盘与真实改变前提的推广

原盘在初始状态下，两次来源独立得到：

- 线索①的未知十字线格为 `[1,2,4,8,13]`，精确有 1 颗雷；
- 线索②的未知十字线格为 `[8,13,16,17,23]`，精确有 4 颗雷。

推广盘是 6×6，十字线 `reach=1`，上臂受边界裁短，并且高读数线索的十字线上已有
一颗已知旗：

```text
..1...
......
.F4...
......
......
......
```

它的两条授权线索是 `cell=2` 的读 1 和 `cell=14` 的读 4，目标仍是 `cell=1` 为空。
来源独立得到：

- 低读数线索的未知十字线格为 `[1,3,8]`，精确有 1 颗雷；
- 高读数线索的未知十字线格为 `[8,15,20]`，已知旗为 `[13]`，扣除该旗后精确有
  3 颗雷。

原盘与推广盘改变了棋盘尺寸、`reach`、边界裁剪和已知旗，仍由同一个来源模块输出
标准精确计数。模块的 `generate` 只在调用者显式提供扩展时枚举授权线索，预算为
256 条，这个预算只是发现成本，不限制前述命题适用的线索数或盘面尺寸。

## 实际生产搜索入口与自动结果

当前样例不手填 `project / remainder / fill`，不手选组合。原盘与推广盘都调用同一个
现有生产入口：

```js
Cases.generateProof(ctx, facts, target, options, services)
```

父任务已在 `proof_composition.js` 登记 `x.count-source`，当前样例直接使用默认
registry；若默认表尚未含该算子，样例会显式加入同一份 `Source.extension.operators`。
调用 `Cases.generateProof` 时传入的服务为：

```js
const registry = Composition.registry;
const runtime = Certificate.createRuntime(registry);
const services = {
  registry,
  inspectOperator: runtime.inspectOperator,
  generateOperators: runtime.generateOperators,
  replayNode: runtime.replayNode,
  createReplayHandle: runtime.createReplayHandle,
  createConflictHandle: runtime.createConflictHandle,
};
```

共享 generic v2 计数组合解除普通线索门控后，这个入口由生产搜索自行找到并完成：

- 原盘自动链为
  `x.count-source → x.count-source → remainder → bool.unique-intersection`，共 4 步。
  两次来源先给出两条十字线的精确雷数；已有 `remainder` 规则从高读数线和低读数线
  推出第二条线的独有格三格全为雷；已有 `bool.unique-intersection` 再结合这两个
  精确计数和三格已知雷，推出 `cell=1、2、4` 全为空。runtime
  `verifyProof` 通过，且证书无假设、无分支。
- 推广盘自动链为
  `x.count-source → x.count-source → count-fill → count-fill`，共 4 步。
  第二次 `count-fill` 同时推出目标格 `cell=1` 和 `cell=3` 全为空。runtime
  `verifyProof` 同样通过，且无假设、无分支。

这是一条可调用的实际生产搜索入口及其验收结果，不依赖直接写死两条中间命题。
脚本 `proof_cross_count_source.js` 没有自建 BFS；组合搜索全部复用共享实现。

## 普通线索守卫保持不变

`count_bounds_core.js` 的 `physicalClue` 与 `proof_operators.js` 的 `clueInfo`
仍对 `ctx.cross` 返回空。样例直接验证了：

- `Count.physicalClue` 对本盘 X 线索仍返回空；
- 普通 `count.source` 读取授权 X 线索仍被公共 inspector 拒绝；
- 生产搜索使用真实的 `Core.buildAdj(N)` 和 `ctx.cross === true`，没有伪造
  `ctx.adj`，也没有隐藏 `ctx.cross`；
- 新来源的 `check` 直接依赖 `E.crossRegion`。另一个独立单元探针去掉 `ctx.adj`
  后仍得到相同十字线格，并拒绝把普通八邻格写成 `x.count-source` 结论。

这使来源与普通八邻读取保持语义隔离：普通计数规则仍只消费来源已发布的精确计数事实，
原始 X 线索只由独立来源解释。

## 独立 X 来源图卡 sidecar

[proof_cross_count_view.js](../hint-tool/proof_cross_count_view.js) 是只依赖
`Core`、`View`、`Source` 的 UMD 模块，不导入证书校验器、组合器或搜索器，也不把
自身加入 audit 白名单。它提供：

- `handles('x.count-source')`；
- `card(proof, entry, { number, writer })`；
- `html`、`text`、`renderStep`、`renderTrace` 和统一 `render` 接口。

`card` 只接收已经由 runtime replay 产生的单步 `entry`，不重跑整棵证明。它先从
`proof` 重建授权 X 上下文，再独立核对：

1. 步骤只引用一条 `clue`，没有前提、子证明或额外引用；
2. 步骤恰有一个 `count.exact` 结论，重放 `entry.facts` 恰有一项并与该 claim 一致；
3. `before` 与盘面已知事实相容，`after` 与 `before` 在所有格上完全相同，来源步骤
   不夹带任何定格；
4. 调用 `Source.check`，由它按当前 `before` 重算 `E.crossRegion`、已知旗和剩余雷数；
   再用 `Source.analyze` 取回同一份十字线格组、已知旗与读数，并核对重放 `reads`。

图卡继续使用共享 `proofwriter`：

- 标题直接写这条 X 线索推出的精确雷、空事实，例如「蓝区恰有 1 颗雷」
  「蓝区全为雷」。
- 正文说明该 X 数字只数自身横向左右、纵向上下各到第 `reach` 格的十字线，
  棋盘边界外自然裁短。
- 线索用带圈序号；已知旗用带字母的已知雷表示；未知格组成着色区域；目标在
  未知组内时单列字母并加绿框。
- 着色区域只来自 `Source` 的 X 十字线未知组，不读取普通八邻，也不使用
  抽象术语。

原盘与推广盘都直接取真实 runtime replay 的两个 `x.count-source` 步骤做断言：

- 原盘第一张标题为「蓝区恰有 1 颗雷」，蓝区恰为 `[1,2,4,8,13]`，线索①
  编号正确，组内目标 `cell=1` 单列为绿框字母 A；第二张标题为
  「蓝区恰有 4 颗雷」，蓝区恰为 `[8,13,16,17,23]`，线索②编号正确，目标不在
  这组时不额外单列。
- 推广盘第一张仍使用 `reach=1` 且边界裁短，蓝区为 `[1,3,8]`，组内目标
  `cell=1` 单列字母，标题为「蓝区恰有 1 颗雷」。第二张蓝区为 `[8,15,20]`，
  已知旗 `cell=13` 单列为字母，标题为「蓝区全为雷」。

`html` 与 `text` 都直接走共享 `writer.html` 和 `writer.text`，不改默认 writer 输出。
样例会核对 HTML 的证明编号、蓝区着色、线索徽章和旗字母，以及纯文本中没有
普通八邻和禁用抽象词。

对真实 replay 步骤做篡改后，sidecar 全部拒绝：普通八邻格、非精确计数、
`facts` 与 claim 不一致、`after` 夹带定格、带前提、多结论、未授权线索、
改变 `reach` 和移除已知旗。这样图卡层不会绕过来源校验，也不会把旧结论画成
当前结论。

## 默认接入现状

父任务已经完成默认 registry 与搜索接入：`proof_composition.js` 登记了
`x.count-source`，`proof_search.js` 的 `[X]` 入口先调用统一计数组合，再保留旧
`Cross.solveGoal` 作为未找到统一证书时的回退。本盘现在默认 `verifyProof` 通过，
`node hint-tool/check_pattern.js x5-8955-r0` 也直接通过。

共享 writer 尚未调用新的 X 来源 sidecar。`Certificate.planProofCards` 仍只返回
四个中性计划项；直接调用默认 `unifiedProofCards` 会在 `x.count-source` 处报
「尚未支持的计数图卡：x.count-source」。父任务接入 `CrossCountView.handles` 与
`CrossCountView.card` 后，来源步骤才能进入默认图卡流程。其余计数步骤继续由现有
共享 writer 处理，不需要为新组合另写数学算子。

## 已检查的失败方向

以下方向均实际核对过，不能直接成为所需的两卡直证或生产验收：

1. **沿用旧 `x-network`。** 形式校验能过，但正文依靠“所有可行摆法”和全组界限作结，
   属于隐藏枚举式说明，不符合朴素直证要求。
2. **只用任意一条线索。** 原盘或推广盘缺少任意一条授权线索后，同一个
   `Cases.generateProof` 都返回 `open`，单条线索不能单独定出目标。
3. **继续让普通八邻读取 X 线索。** 普通八邻与本盘十字线取到的格不同，且
   `physicalClue` 与 `clueInfo` 的 `cross` 守卫会拒绝；不能通过删除守卫或伪造
   `ctx.adj` 得到真实结论。
4. **隐藏 `ctx.cross` 或用普通 `count.source` 冒充来源。** 这样得到的“通过”使用了
   错误语义，不能证明公共生产在真实 `[X]` 上下文可组合；本轮保留 `ctx.cross` 与
   两条普通守卫，并实际核对普通 `count.source` 被拒绝。
5. **让来源只复制调用者给出的格组。** 若 `check` 不重新调用 `E.crossRegion`，
   普通八邻格或其他伪造格组就会蒙混过关。本模块实测会拒绝这样的声明。
6. **把 `Certificate.planProofCards` 的中性计划当作渲染成功。** 当前计划仍是四个
   描述项，包含两个没有默认文案的来源步骤，不能形成所需的两张雷空卡。
7. **不接 sidecar 就直接调用默认 `unifiedProofCards`。** 默认校验虽已支持来源，
   共享 writer 仍在 `x.count-source` 处报“尚未支持的计数图卡”；父任务必须显式
   接入 `CrossCountView` 的句柄和卡片接口。
8. **直接继续旧的手填 `project / remainder / fill` 诊断链。** 它不能证明生产搜索
   会自行找到组合。该样例已改为调用同一个 `Cases.generateProof`，由生产搜索自行
   得到上列两条链。
9. **让图卡直接信任重放 `entry` 的格组和雷数。** 这样普通八邻格、旧 `reach`
   或移旗前的旧计数会画出错误事实。sidecar 每次都调用 `Source.check` 重算并拒绝
   这九类篡改。

## 关键前提移除与复现

当前工作树是 `/home/cgf/文档/GitHub/14msv-hint-tool-proof-scan`。独立样例会检查：

- 原盘缺低读数线索或高读数线索时，同一个生产搜索都返回 `open`；
- 推广盘缺任一条授权线索时，同一个生产搜索都返回 `open`；
- 授权读数改为盘面不符的值、授权线索不在 `ctx.clues`、或盘面数字被改坏时，
  来源拒绝发布；
- 把普通八邻格伪造成 `x.count-source` 声明时，独立 `check` 拒绝；
- 推广盘移除已知旗 `cell=13` 后，旧的“三颗雷”声明被拒绝，重算得到四颗雷；
- 推广盘把 `reach` 从 1 改为 2 后，旧格组声明被拒绝，重算得到新的十字线格；
- 普通 `physicalClue` 和 `clueInfo` 的 X 守卫仍拒绝普通线索读取；
- 原盘与推广盘的真实 runtime replay 来源步骤都生成 sidecar 图卡，验证蓝区只覆盖
  X 未知组、线索编号、旗字母、组内目标字母和前后无定格；九类被篡改的 replay
  副本全部被图卡入口拒绝。

运行独立 research 样例：

```bash
node hint-tool/pattern_cases/x5-8955-r0.js
```

当前通过输出包含：

```text
PASS x5-8955-r0 production X source search
original.ops: x.count-source, x.count-source, remainder, bool.unique-intersection
promotion.ops: x.count-source, x.count-source, count-fill, count-fill
guards: physicalClue=false, clueInfo=false
negativeSearch: 原盘缺高/低线索 open；推广盘缺高/低线索 open
defaultRegistered: true
defaultVerify: ok
plannedCards: x.count-source, x.count-source, remainder, bool.unique-intersection
viewChecks.originalTitles: 蓝区恰有 1 颗雷；蓝区恰有 4 颗雷
viewChecks.promotionTitles: 蓝区恰有 1 颗雷；蓝区全为雷
```

其中 `defaultRegistered` 当前实际为 `true`；样例按默认表动态选择默认 registry，
并保留缺登记时显式加入 `Source.extension.operators` 的兼容路径。

公共入口命令为：

```bash
node hint-tool/check_pattern.js x5-8955-r0
```

当前通过输出：

```text
PASS x5-8955-r0 · x.count-source → x.count-source → remainder → bool.unique-intersection；关键前提移除后拒绝 x.count-source
```

本轮改动四个 X 专属文件：
`hint-tool/proof_cross_count_source.js`、
`hint-tool/proof_cross_count_view.js`、
`hint-tool/pattern_cases/x5-8955-r0.js` 和本报告。没有修改共享生成器、公共校验器、
普通线索守卫、默认 writer、默认注册表、audit 白名单或 Wiki，没有自建 BFS，
没有提交。父任务在共享层的 registry 与 search 接入由父任务单独维护。
