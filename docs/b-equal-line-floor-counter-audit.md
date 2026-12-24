# [B] 等线下界原子与严格视图独立反审计

审计日期：2026-12-25（UTC+08:00）。本次只读核对当前工作树中的
`b.equal-line-floor`、其 recipe、严格视图、真实默认入口、公共回放、审计分类与
三张公共图卡。未修改生产源码、共享 Wiki、扫描或外部产物，也未启动扫描。

## 固定快照

```text
8de650c95b4a176e6ed43a7cc63b715e859de7b7211a1d21a6ee35f3c29ba0fb  hint-tool/proof_composition.js
723844e5bd4e09c0c17d2c75219810952d7fd81812ac7a9d9f3539fb734cc023  hint-tool/proof_operators.js
22d0c3f9372afef7aa0094cdc51784619a9fb109d80e895ab30256a73d915af7  hint-tool/prover.js
399d169e038b9313dee477d78c115a8d236f30f32164d99de449c5f30d7a764e  hint-tool/proof_balance_equal_line_floor.js
d18d2a46f07715422a03e6abd5242ee4d17cb09ada310c4c7caec4c8e50b4f97  hint-tool/proof_balance_equal_line_floor_recipes.js
3b0ddc7523e492ff9e20f7a5ded9b57920bb7dda06a8cd650c14ceb19128d5a9  hint-tool/proof_balance_equal_line_floor_view.js
71a913df386addb95e899b0fe411a123fc35e4572233e4d7fc12a45999f2ab86  hint-tool/proof_algebra_view.js
5599ecfe7f318fab0bdddcc6335d8590a04776e450bd6c5ea031a7fdadbb29bf  hint-tool/proof_render.js
2068712945de8579e08f74a355a838c63c9c6b364d2f6ef3c552678a93e7e815  hint-tool/scan_proof_audit.js
e706a2575057d3a3c7dab0ea1b2adfc2c80b73edce9e7e3799d0196dd3d8abcc  hint-tool/pattern_cases/b5-9345-r0.js
866aca8f5ad9b7a98334df727ad77ef967c806f3b26a64c7e7118886d5a372aa  hint-tool/pattern_cases/b5-9345-r0-promoted.js
07970c3d7c1fabd2dba4e366885bfc587cc8871b059e562d905186473fc2bdd8  hint-tool/pattern_cases/b5-9345-r0-support.js
0ced1847896280ffcd841dd0fabd8ccf45b63dc424a8df4fa67f19e7224a1067  hint-tool/pattern_cases/b5-9345-r0-view-support.js
```

## 结论

- **数学成立，未发现不健全接受。** `[B]` 要求全部行和全部列的雷数同为某个
  整数 `k`。若已发表的计数事实给出格组 `D` 至少有 `b≥1` 颗雷，且 `D` 被
  `m≥2` 条同向、互不重复的整行或整列完全盖住，那么这 `m` 条整线两两不交，
  合计恰有 `m·k` 颗雷，因而 `m·k≥b`，即 `k≥ceil(b/m)`。结论再减去输出
  整线中已经插旗的雷数，得到未定格的下界，方向正确。
- **原子与 recipe 的最小证据边界成立。** 原子只读取已发表的计数前提、当前
  格状态和 `[B]`，不读取总雷数或盘面其他数字。recipe 的数字来源只来自
  `ctx.clues`，也就是该轮授权 evidence；组合、差集和填充都经过公共检查器。
- **真实默认入口与公共回放通过。** 两例均不传 `options` 调用
  `Prover.proveHint`，分别得到原盘 6 步、推广 7 步的直接证书，
  `total:null`，公共 `Prover.verifyProof` 通过，根步骤序列与实际使用的新原子
  均符合预期。原盘盘面还显示格 7 的 4 和格 9 的 2，但二者不在 evidence，
  证书中也没有使用它们。
- **独立模型支持最小证据的唯一结论。** 独立枚举不使用生产 SAT helper：
  原盘固定授权证据与 `[B]` 后有 28 个模型，公共行列雷数全部为 2，目标 2
  在 28 个模型中全部为雷；推广有 77430 个模型，公共雷数全部为 3，目标 0
  在全部模型中为雷。去掉 `[B]` 或删去任一条授权线索，都能找到目标为空的
  模型；推广的 `b=9` 降为 8 后也能找到 390 个目标为空的模型。
- **默认公共图卡为三张连贯卡片，人读主链成立。** 原盘依次为“这组格恰有
  4 颗雷”→“每条线至少 2 颗雷”→“A是雷”；推广依次为“这组格恰有 9
  颗雷”→“每条线至少 3 颗雷”→“A是雷”。三卡的结论、量图、覆盖线和
  末卡区域均能对着图核对，未发现把长算式改写成文字、分类讨论、反证或
  隐藏前提。
- **阻断项：本项目无。** 对指定的两例默认三卡、原子数学和当前严格视图的
  已接受路径，没有阻断。下面另列严格视图的明确覆盖限制；它们会保守拒绝，
  不会产生错误卡片。

## 原子的数学范围

设 `L₁,…,L_m` 是所选覆盖整线，`D` 是已发表计数事实的格组。检查器要求：

1. `[B]` 开启，且没有混入 `multi/liar/wall/cancellation/cross/p/e/snake/`
   `domino/quad/triple/conn/outside`。
2. `D` 的计数方向为 `min` 或 `exact`，且 `b≥1`。
3. 覆盖线至少两条、全部同向且索引不重复；每条都实际含至少一个 `D` 格；
   所有 `D` 格都落在这些线的并集中。
4. 输出整线是当前盘面上的任一整行或整列；设其中已有 `f` 颗已知雷，当前
   未定格为 `U`，则结论是 `U` 至少有 `ceil(b/m)-f` 颗雷，且检查器要求该
   下界在 `1…|U|` 之间。

同向且索引不重复的整行（或整列）两两不交，所以

```text
b ≤ D 中的雷数 ≤ 覆盖整线中的雷数 = m·k。
```

于是 `k≥ceil(b/m)`。输出整线总共有 `k` 颗雷，其中 `f` 颗已知为雷，剩余的
`k-f` 颗只能落在 `U` 中，减去 `f` 的方向正确。证明没有使用全盘总雷数，
也没有从盘面其他数字取值。

这里的“每条覆盖线都含 `D` 格”比数学上“完全覆盖”更强，是为了让图中的
每条覆盖线确有可见作用；它只缩小接受范围，不会引入错误结论。原子允许可变
盘面大小、覆盖条数、格组形状和下界，不在原子中设置人图上限；上限只出现在
严格三卡视图中。

## 真实默认入口与 recipe

两例都通过 `Prover.proveHint(publicInput(...))` 的默认入口，不传任何
`options`。结果如下：

- 原盘：6 步，
  `count.source → b.equal-line-floor → count.source → count.remainder →
  count.remainder → count.fill`。覆盖线为 `row[2,3,4]`，前提下界 `b=4`，
  `m=3`，共同下界 `ceil(4/3)=2`；输出线为 `column[2]`，目标为格 2。
- 推广：7 步，
  `count.source → count.source → count.sum → b.equal-line-floor →
  count.source → count.remainder → count.fill`。两条授权线索各自看到不相交
  的格组，合并后得到 `D` 的 13 个格和下界 `b=9`；覆盖线为
  `column[1,2,3,4]`，`m=4`，共同下界 `ceil(9/4)=3`；输出线为
  `row[0]`，目标为格 0。

默认入口实际使用的算子序列与 fixture 声明一致，公共回放后的每个步骤都参与
目标依赖链。recipe 以目标所在整行为/整列为发现方向，但不改变原子检查器
对其他整线的接受范围；这属于搜索排序，不是数学限制。

## 独立模型枚举

为避免只引用生产 SAT helper，使用了独立的逐行枚举：固定盘面已翻开数字格
和问号格为安全、`F` 为雷；数字格中不在授权 evidence 的读数不当作约束；只对
授权线索和 `[B]` 的公共行列雷数施加约束，再枚举所有二进制盘面。

原盘 `normal:B:5x5/[B]5x5-10-9345@r0`：

```text
授权 evidence：线索 18=4、19=3、balance
全部 [B] 模型：28 个；k 只取 2；目标 2 为雷 28/28
目标为空的 [B] 模型：0 个
去掉 [B] 后目标为空的首个见证雷集：[13,22,23,24]
删线索 18：目标为空模型 16 个（k=2:12，k=3:4）
删线索 19：目标为空模型 68 个（k=2:68）
```

推广 `promotion:B:8x8/equal-line-floor-four-columns`：

```text
授权 evidence：线索 18=4、43=5、14=2、balance
全部 [B] 模型：77430 个；k 只取 3；目标 0 为雷 77430/77430
目标为空的 [B] 模型：0 个
去掉 [B] 后目标为空的首个见证雷集：
  [5,6,9,17,19,26,34,42,44,50,51]
把线索 18 的 4 降为 3（等效于 b 从 9 降到 8）：
  目标为空模型 390 个（k=2:390）
删线索 18：目标为空模型 1266 个（k=2:1266）
删线索 43：目标为空模型 120123 个（k=2:120123）
删线索 14：目标为空模型 62059 个（k=3:62059）
```

这些模型只用于审计数学，不作为卡片正文。结果说明两例的目标唯一性确实来自
授权线索加 `[B]`，而不是漏读盘面其他数字、总雷数或扫描全盘。

## 严格视图的接受与拒绝边界

`proof_balance_equal_line_floor_view.js` 读取公共回放后的完整 trace，并重新
核对：

- 证书为 v2、`mode:"direct"`、`balance:true`、`total:null`，没有混入其他
  规则；`coloring:"checker"` 可被结构接受，但视图不使用它。
- trace 必须是完整的 `proved` 流程；步骤与 `root.steps` 一一对应，前后状态
  连续，`target` 一致。
- 只接受 `count.source/count.sum/count.remainder/b.equal-line-floor/count.fill`
  构成且恰有一次目标整线依赖的链；所有记录和 entry 都必须属于目标依赖链，
  不允许把未使用的步骤塞进证书。
- floor 步骤必须恰有一个前提和一个 min 结论；前提格组、覆盖线、覆盖完整性、
  整线方向、重复索引、输出整线、已有旗数和结论格组都从回放状态重新计算。
- 前提树只允许授权线索直接给出的 `source` 或互不交组组的 `sum`；末段只允许
  一个把目标单独剩下的 remainder/直接来源链，且 `floor - part = 1`，任何
  不在输出整线中的格、错格组、错方向、错下界和多出的步骤都返回 `null`。

实际拒绝测试中，删除覆盖线、添加不含 `D` 的覆盖线、混用行列、重复覆盖线、
抬高结论、删除结论格、改前提 id、添加目标依赖外的额外 `count.source` 步骤、
把 trace 改成 `open`、改输出整线等，视图均返回 `null`。带
`total:0`、`p:true`、`reach:true` 的证书也被视图拒绝；公共审计对删去授权
线索、增加未授权线索、去掉 `balance` 或加入 `total` 均给出
`invalid-proof` 和 `evidence-boundary-failed`。

严格视图自身不替代外部 evidence 授权层：若只在原盘证明对象里加入盘面本来就
存在但未授权的线索 7=4，视图不会使用它，且仍可渲染；把这份证书交给原输入
的 `Audit.auditProof` 时会因 `evidence-boundary-failed` 拒绝。生产展示必须
经过公共审计，不能把自报 `proof.clues` 当作授权证据。

### 视图的明确覆盖限制

1. **输出整线带已知旗时保守拒绝。** 原子的 `analyzeCover` 正确计算
   `claim.value=floor-flags`，但视图在 `analyze` 中检查的是
   `floor.floor - partTree.value === 1`，而不是
   `floor.claim.value - partTree.value === 1`。因此只要输出整线含一枚已知
   旗，即使证书在公共检查器中成立，三卡视图也会返回 `null`。该支路不产生
   错误结论，但若要求所有带旗的 equal-line-floor 证书都能出三卡，需后续把
   这一处比较改成以 `floor.claim.value` 为准，并在末卡文字中明确“先扣掉旗
   后的未定格余量”。当前两例的输出整线均无旗，不受影响。
2. **人读图的预算。** 严格视图限制覆盖线不超过 4 条、`base=floor-1` 不超过
   3、前提下界不超过 16，并要求 `extra=b-m·base` 在 `1…m` 内；超出时返回
   `null`。原子和 recipe 不受这个展示预算限制，超出预算的证书会保留形式
   回放，但不会冒充已有人读卡。
3. **只展示目标为雷的链。** 视图要求最终 bool 结论为 `MINE`，并要求目标
   最终由 `count.fill` 的单格 min 结论定格；目标为空或更长的多条下界链不在
   此三卡视图范围内。

## 公共三卡逐句人读

### 原盘

实际卡片标题和正文：

1. **这组格恰有 4 颗雷。** 线索 ①周围未翻开的蓝区恰有 4 颗雷。
2. **每条线至少 2 颗雷。** 蓝区恰有 4 颗雷，全部落在这 3 条横行里。按
   `[B]`，每条横行与每条竖列的雷数相同。图中每条横行先画出 1 颗，另画出
   多出的 1 颗。圆点只比较雷数，不指定雷的位置。这些横行必须一样多，所以
   每条线至少 2 颗雷。
3. **A是雷。** 线索 ②看到的橙区恰有 3 颗雷，并且橙区包含在前面那组格中。
   前面那组格恰有 4 颗雷，因此余下的紫区恰有 1 颗雷。前一步说明含 A 的
   竖列至少 2 颗雷；这条竖列的其余未知格只有紫区，而紫区恰有 1 颗雷，
   因此 A 是雷。

核对结果：

- 第一卡蓝区是线索 18 的 7 个未翻开邻格，图上只标该线索为 ①；没有把线索
  19 的区混入。
- 第二卡把 7 个蓝格放在 3 条完整横行上，三条横行和输出竖列均在实际盘面
  上画出；圆点图是 3 条各 1 个橙点，加 1 个独立红点，共 4 点。这里没有
  列加法算式，图上能直接看到“每条先有 1 颗，仍多出 1 颗”，而三线必须
  同数，故不能有一条单独升到 2 颗。
- 第三卡橙区是线索 19 的 4 个未翻开邻格，紫区是两者余下的 3 个；图上
  橙、紫、目标 A 的区域互不混淆。目标 A 在最后一卡才由绿框标出并得出结论，
  前两卡尚为未知。

### 推广

实际卡片标题和正文：

1. **这组格恰有 9 颗雷。** 线索 ①和线索 ②各自看到的格组互不重叠，合起来
   是蓝区，共有 9 颗雷。
2. **每条线至少 3 颗雷。** 蓝区恰有 9 颗雷，全部落在这 4 条竖列里。按
   `[B]`，每条竖列与每条横行的雷数相同。图中每条竖列先画出 2 颗，另画出
   多出的 1 颗。圆点只比较雷数，不指定雷的位置。这些竖列必须一样多，所以
   每条线至少 3 颗雷。
3. **A是雷。** 线索 ③看到的紫区恰有 2 颗雷。前一步说明含 A 的横行至少
   3 颗雷；这条横行的其余未知格只有紫区，而紫区恰有 2 颗雷，因此 A 是雷。

核对结果：

- 第一卡确实同时展示线索 ①（格 18，值 4）和线索 ②（格 43，值 5）的
  相邻未翻开格，两个邻域的格不重叠，合起来是 13 个蓝格；图中数字与
  邻域足以核对 4+5=9，而卡片没有用算式语言。若进一步降低读者的数字追踪
  负担，可给两个邻域加不同的内部边线或图例，但当前图已包含可核对的条件，
  不是数学缺口。
- 第二卡画出 4 条完整竖列和含目标的完整横行，蓝区确落在这 4 列中；圆点图
  是 4 条各 2 个橙点，加 1 个独立红点，共 9 点。四列必须同数，因此每列
  只能从共同 2 颗升至共同 3 颗；这不是把一串算式改写为文字，而是把共同
  档位和多出的一颗直接画出。
- 第三卡紫区是线索 14 的 3 个未翻开邻格，恰有 2 颗雷；目标的其余未定格
  只有这 3 格，整行至少 3 颗，因此目标必须补足余下 1 颗。目标字母 A 只
  出现在末卡，未提前泄露结论。

两例卡片文本均未出现 `ceil`、平均、算式、若、矛盾、容量、名额、联立、
反证、分类、假设等禁用措辞；标题都是结论而不是问句。严格视图还验证前两卡
的 `after` 状态仍保留目标为未知。

## 公共渲染、审计与浏览器结果

- 两例均通过 `node hint-tool/pattern_cases/b5-9345-r0-support.js` 和
  `node hint-tool/pattern_cases/b5-9345-r0-view-support.js`；前者实际调用
  无 `options` 的默认 `Prover.proveHint` 并公共回放，后者走同一个生产
  入口、公共 writer 和三卡视图。
- 公共审计两例均为 `classification:"verified-simple-candidate"`、
  `verified:true`，包含 `formal-verified`、
  `evidence-boundary-verified`、各算子的
  `checked-readable-relation:*` 和 `simple-direct-candidate`，同时保留
  `human-review-required` 与 `needsHumanReview:true`。实际渲染卡数是 3，
  `longProof:false`；两例的 `BalanceDifferenceFillView.render` 都返回
  `null`，不是由别的平衡视图误接。
- 把当前公共 `renderProofHtml` 输出放入原页面证明样式，用无头 Chrome 在
  1100×900 视口查看：两例均 3 张卡，`scrollWidth===clientWidth===1100`，
  无横向溢出；原盘图卡为 5×5、3 条覆盖横行+1 条目标竖列，推广为 8×8、
  4 条覆盖竖列+1 条目标横行。实际 DOM 圆点图分别有
  `data-cover-lines=3,data-base-dots=1,data-extra-dots=1` 与
  `data-cover-lines=4,data-base-dots=2,data-extra-dots=1`，对应
  `3×1+1=4` 和 `4×2+1=9`；第二卡正文明确说明“圆点只比较雷数，不指定
  雷的位置”。
- 浏览器计算样式显示原盘三条覆盖线的橙/蓝/紫边框、目标竖列的绿色边框及
  推广四条覆盖竖列与目标横行都覆盖了正确的整行/整列；推广第一卡实际有
  13 个蓝格、原盘第一/二卡各 7 个蓝格，末卡原盘 4 橙+3 紫、推广 3 紫，
  与证明区域一致。两例都没有给未参与该卡推导的格滥用区域色。

## 未改内容与复核命令

本次只新增本审核记录；未改 `proof_balance_equal_line_floor*.js`、
`proof_composition.js`、`proof_operators.js`、`proof_algebra_view.js`、
`scan_proof_audit.js`、共享 Wiki、fixtures、外部产物或扫描配置，也未启动
任何扫描。

复核时直接运行：

```bash
node hint-tool/pattern_cases/b5-9345-r0-support.js
node hint-tool/pattern_cases/b5-9345-r0-view-support.js
```

独立人读结论仍是候选级审核，不能替代父层最终人工验收；本文记录的阻断项为
零，但视图对输出整线带旗情形和超大人图预算的保守拒绝应作为已知范围保留。
