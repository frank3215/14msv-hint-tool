# B 均衡等雷整线下界：B9345 r0

通用命题：在 `[B]` 中，若已发表的格组计数事实说明 `D ≥ b`，且 `D` 被 `m` 条互不相交、雷数相同的整行（或整列）完整覆盖，则每条整行和每条整列都至少有 `ceil(b / m)` 颗雷。

## 原盘与精确证据

- exact hint id：`normal:B:5x5/[B]5x5-10-9345@r0`
- 冻结来源：`/home/cgf/文档/GitHub/14msv-proof-scan-data/b-scan-e57ed28/B-5/hints.jsonl` 第 `22` 行
- 盘面：`['.....','..4.2','.....','...43','.....']`
- 目标：格 `2` 为雷
- 精确 `evidence`：线索 `18=4`、线索 `19=3`、`balance`
- 没有总雷数证据，没有读取其他数字线索，没有传 options

把格 `7` 当作已知空格。两条授权线索只看它们的未知邻格：

- `H = {12,13,14,17,22,23,24}`，线索 `18=4` 给出 `H` 恰有 4 雷。
- `G = {13,14,23,24}`，线索 `19=3` 给出 `G` 恰有 3 雷。
- `R = H \ G = {12,17,22}`，由已发表计数作差得到 `R` 恰有 1 雷。

`H` 的七格分布在 `0-based` 的第 `2、3、4` 行。`[B]` 让每一行与每一列都有同一个雷数 `k`，所以这三行一共容纳 `3k` 颗雷，且至少包含 `H` 中的 4 颗：

`3k ≥ 4`，故 `k ≥ ceil(4 / 3) = 2`。

第二列除目标格 `2` 外的未知格正是 `R`，且格 `7` 已知为空。第二列至少 2 雷，而 `R` 恰有 1 雷，所以剩下的目标格 `2` 必为雷。

## 新原子与公开检查

新增独立原子 `proof_balance_equal_line_floor.js`，算子名 `b.equal-line-floor`。

它只接受一条实际存在于当前快照中的已发表 `count` 事实，前提可以是线索推出的计数，也可以是 `count.sum`、`count.remainder` 等已经推导并发表的计数。检查器从快照按 `(kind, scope, id)` 找回事实并核对内容，不信任调用方自报的前提。

参数为覆盖线和输出整线：

```js
args: {
  cover: [{ kind: 'row', index: 2 }, { kind: 'row', index: 3 }, { kind: 'row', index: 4 }],
  line: { kind: 'column', index: 2 }
}
```

公共检查重算并拒绝以下情况：

- 没有 `[B]`，或混用 `multi / liar / wall / cancellation / cross / p / e / snake / domino / quad / triple / conn / outside`；
- 前提不是当前已发表的 `count` `min`/`exact` 下界；
- 覆盖线少于两条、不是同向整行或整列、重复、混用方向；
- 下限格组没有全部落在覆盖线中，或某条所选覆盖线根本没有下限格组中的格；
- 输出结论的格组、下界方向、数值与当前盘面重算不一致。

设覆盖线数为 `m`，下界格组实际雷数为 `d`，每条整线共同雷数为 `k`。同向整线互不相交，因此：

`m·k = 所选整线中的总雷数 ≥ d ≥ b`，

所以 `k ≥ ceil(b / m)`。推出任意一行或一列时，再减去该线上当前的已知旗数，只对仍未知的格发表 `min` 下界。检查器不读取总雷数，也不把未知的共同雷数 `k` 伪装成已发表计数。

行数、线长、覆盖线数 `m`、格组长度和 `b` 均无数学上限；只有搜索预算 `states=640`、`steps=12`、`work=65536`、`candidates=2`。

## 原盘自动证明

样例没有手填任何步骤。父已把 `b.equal-line-floor` 登记进 `Composition.registry`，并通过 `Operators` 的 leaf proposals 调用 `FloorRecipes.generate`。`b5-9345-r0.js`、`b5-9345-r0-promoted.js` 与 support 均直接进入不带 options 的生产 `Prover.proveHint`；返回证书再由公共 `Prover.verifyProof` 重放。recipe 内每个候选步骤仍由公共 inspector 与 `State.commitChecked` 检查，不手填组合。

实际生成链路：

1. `count.source`：线索 `18=4` → `H={12,13,14,17,22,23,24}` 恰有 4 雷。
2. `b.equal-line-floor`：以 `H` 为下限前提，对应参数是覆盖第 `2、3、4` 行，推出第二列未知格 `{2,12,17,22}` 至少 2 雷。
3. `count.source`：线索 `19=3` → `G={13,14,23,24}` 恰有 3 雷。
4. `count.remainder`：`H − G` → `R={12,17,22}` 恰有 1 雷。
5. `count.remainder`：第二列至少 2 雷减去 `R` 的 1 雷 → `{2}` 至少 1 雷。
6. `count.fill`：格 `2` 是雷。

真实 trace 中唯一的 `b.equal-line-floor` 使用 `b=4, m=3, ceil=2`，覆盖线恰好是 `row[2], row[3], row[4]`，全部三线与 `H` 相交。六步全部位于 `directGoalSteps` 的目标依赖链上，没有冗余步骤。

## 真正四线推广

推广盘是全新的 `8×8` `[B]` 盘，不是原盘旋转：

```js
rows = [
  '.????...',
  '.....?2?',
  '..4..???',
  '.?.?....',
  '........',
  '...5....',
  '....?...',
  '........'
]
```

授权线索为 `18=4`、`43=5`、`14=2`，目标格 `0` 为雷，没有总雷数。

关键条件相对原盘全部改变：

| 条件 | 原盘 | 四线推广 |
| --- | --- | --- |
| 覆盖线数 | 3 条整行 | 4 条整列 |
| 下限 | 4 | 9 |
| 每条整线下界 | `ceil(4/3)=2` | `ceil(9/4)=3` |
| 前提来源 | 单个授权线索 `count.source` | 两条线索经 `count.sum` 推导的已发表计数 |
| 目标线已占子组 | `R` 三格恰 1 雷 | `R` 三格恰 2 雷 |
| 目标线总未知格 | 4 格 | 4 格 |

说明：

- 线索 `18=4` 的六个未知邻格为 `A={9,10,11,17,19,26}`；线索 `43=5` 的七个未知邻格为 `B={34,35,36,42,44,50,51}`。两组互不相交。
- `count.sum` 把它们合为已发表事实 `D=A∪B` 恰有 9 雷，`D` 共 13 格。
- `D` 横跨第 `1、2、3、4` 列，四列全部与 `D` 相交。新原子从已推导的 `D=9` 推出每条整线至少 `ceil(9/4)=3` 雷。
- 目标所在第 `0` 行只有四格未知：目标格 `0` 与 `R={5,6,7}`。线索 `14=2` 的未知邻格正好是 `R`，给出 `R` 恰有 2 雷。第 `0` 行至少 3 雷减去 `R` 的 2 雷，得到目标格 `0` 至少 1 雷，再由 `count.fill` 定格。

实际自动生成七步：

`count.source → count.source → count.sum → b.equal-line-floor → count.source → count.remainder → count.fill`。

其中 `b.equal-line-floor` 的真实参数覆盖 `column[1], column[2], column[3], column[4]`，前提是 `count.sum` 发表的 13 格、9 雷事实，输出第 `0` 行四格至少 3 雷。七步全部在目标依赖链上。生产搜索得到这组四线参数后，由真实默认入口输出完整直接证书；support 同时确认独立 recipe 仍会在最终依赖切片后逐原子提交公共 inspector。

## 直观 writer 与图卡

新增独立 `hint-tool/proof_balance_equal_line_floor_view.js`。它只读取完整的公共 replay，按真实 `(kind, scope, id)` 核对 `count.source / count.sum / count.remainder / b.equal-line-floor / count.fill` 的发布链，再通过公共 `View.createProofWriter` 写成三张卡：

1. 下界格组及其线索来源；
2. “每条线至少 2/3 颗雷”的圆点图；
3. 目标格定格。

圆点图的含义是：每条覆盖线先画同样多的圆点，再另画多出的雷。原盘三条横行各画 1 颗，旁边另画 1 颗，读者直接看到三行各 1 颗只对应 3 颗、还需放入第 4 颗，所以每条线至少 2 颗雷。推广四条竖列各画 2 颗，旁边另画 1 颗，读者直接看到八颗之外还有第九颗，所以每条线至少 3 颗雷。图只用圆点、整线框、区域颜色、线索编号和目标字母，不写坐标、`ceil`、平均、算式、反证、分类或“若……则矛盾”。

公共 writer 实际生成的结论标题：

- 原盘：`这组格恰有 4 颗雷` → `每条线至少 2 颗雷` → `A是雷`
- 推广：`这组格恰有 9 颗雷` → `每条线至少 3 颗雷` → `A是雷`

原盘第二张正文：

> 蓝区恰有 4 颗雷，全部落在这 3 条横行里。按 [B]，每条横行与每条竖列的雷数相同。
> 图中每条横行先画出 1 颗，另画出多出的 1 颗。
> 这些横行必须一样多，所以每条线至少 2 颗雷。

推广第二张正文：

> 蓝区恰有 9 颗雷，全部落在这 4 条竖列里。按 [B]，每条竖列与每条横行的雷数相同。
> 图中每条竖列先画出 2 颗，另画出多出的 1 颗。
> 这些竖列必须一样多，所以每条线至少 3 颗雷。

两张图的实际圆点分别是 `3×1+1=4` 与 `4×2+1=9` 个；卡片链接文字为“同雷数的整线不能单独多放雷”，指向待父合并的 Wiki 锚点 `b-equal-line-floor`。卡片在目标定格前不提前显示雷；目标只在第三张卡由 `count.fill` 变为雷。第三张卡分别说明：

- 原盘：线索 ② 的四格有 3 颗雷，它包含在前一组七格中；前一组恰有 4 颗雷，因此余下三格恰有 1 颗雷。含 A 的竖列至少 2 颗雷，其余未知格只有这三格，故 A 是雷。
- 推广：线索 ③ 看到的三格恰有 2 颗雷；含 A 的横行至少 3 颗雷，其余未知格只有这三格，故 A 是雷。

大量线或大量雷会令圆点图拥挤。独立 view 只在 `m ≤ 4`、每线基础圆点 `≤ 3`、原下界 `b ≤ 16` 时出图，其余情况返回 `null`，留给后续审核专用展示。该门槛只属于图卡，不进入数学检查器。recipe 同步对超过该展示预算的证书保留 `readerPending=true`，仍可生成证书；原盘和推广均为 `false`。

独立 view 严格拒绝不完整 trace、被删改的覆盖线、目标依赖之外的多余步骤、无法解释的来源或规则，并在这些情况下返回 `null`，不会绕过审计。

## recipe 与统一引擎的边界

`proof_balance_equal_line_floor_recipes.js` 不是统一引擎重构，也没有替代或修改共享 Composition/CountSource。它是独立 B 配方：在当前快照上列举既有 `count.source / count.sum / count.remainder` 输入、调用新原子、再交给既有 `count.fill`，每个候选都经公共 inspector 与 `State.commitChecked`。队列、预算和依赖切片都封装在本文件内，与现有独立 B difference/parity recipe 的分工一致。

现有共享生成器输出的是整段候选；父现已在 `Operators` 的 leaf proposals 中直接调用本 recipe，未改 `CountSource`，也没有让 `FloorRecipes` 反向依赖 `Composition` 聚合器。因此依赖方向保持单向，避免循环依赖和重复遍历。当前默认入口已经走通；父以后若统一候选调度，可以直接让默认生成器调用 `Floor.generate`，校验器与证书格式无须改变。

## 必要性、推广与拒绝验收

`node hint-tool/pattern_cases/b5-9345-r0-support.js` 与 `node hint-tool/pattern_cases/b5-9345-r0-view-support.js` 实际运行结果：

```text
PASS normal:B:5x5/[B]5x5-10-9345@r0: 6 steps / no-options Prover.proveHint + public verify / floor cover row[2],row[3],row[4] / b=4, m=3, ceil=2
PASS promotion:B:8x8/equal-line-floor-four-columns: 7 steps / no-options Prover.proveHint + public verify / floor cover column[1],column[2],column[3],column[4] / b=9, m=4, ceil=3
PASS counters: full [B] uniqueness, every-clue necessity, lower-bound change, missing balance, mixed-rule guard, cover tampering, 64 negative checks
PASS default production entry: Composition atom + Operators leaf recipe; shared registry and public replay verified
PASS normal:B:5x5/[B]5x5-10-9345@r0: production P.proveHint / cards=3 / diagram=3×1+1=4 / titles="这组格恰有 4 颗雷" → "每条线至少 2 颗雷" → "A是雷"
PASS promotion:B:8x8/equal-line-floor-four-columns: production P.proveHint / cards=3 / diagram=4×2+1=9 / titles="这组格恰有 9 颗雷" → "每条线至少 3 颗雷" → "A是雷"
PASS strict complete-replay view: source/sum/remainder/floor/fill all explained; incomplete, tampered-cover, and unused-step traces return null
PASS common proof writer: group colors, clue badges, target letter, line boxes, and dot diagrams verified
```

实测覆盖：

- **原盘与推广真值**：SAT 检查两例完整授权证据均存在 `[B]` 解，且目标另一取值无 `[B]` 解。
- **移除任一授权线索**：两例删除任一线索后，目标另一取值都有 `[B]` 模型；独立 recipe 均不生成定格证明，旧证书公共重放也被拒绝。
- **原盘关键计数变化**：线索 `19` 从 3 改为 2 后，目标为空有 `[B]` 模型，独立 recipe 与无 options 默认入口都不再生成定格证明。线索 `18` 从 4 改为 3 时，旧原子声称“每条整线至少 2 雷”被公共 inspector 拒绝，改成重算后的“至少 1 雷”才接受；修改后的整盘在 `[B]` 下也不可满足。
- **推广降低下界**：把线索 `18` 从 4 降到 3，使 `count.sum` 的已发表下界从 9 降到 8。公共 inspector 接受 `A=3、B=5 → 8` 的推导，但拒绝仍声称每条整线至少 3 雷的旧结论，只接受重算后的至少 2 雷；此时目标为空存在 `[B]` 模型，无 options 默认入口也不再生成定格证明。
- **改变等雷数关系**：关闭 `[B]` 后，两例目标另一取值都有模型，完整证书公共重放被拒绝；`p / e / snake / domino / multi / liar / wall / cancellation / cross / quad / triple / conn / outside` 任一混用都被原子 guard 拒绝。
- **覆盖线全部实际参与**：原盘真实参数三条行线全部与 `H` 相交，推广真实参数四条列线全部与 `D` 相交。少一条线、添加不含下限格组的凑数线、混用行列、重复线、篡改结论格组或数值、引用不存在的计数前提，均被公共 inspector 拒绝。
- **已推导前提**：推广的下限前提确实由 `count.sum` 发表，且其两个来源分别来自两条互不相交的授权线索；不是直接读取线索数字。

## 修订边界与父接线

本轮独立写集：

- `hint-tool/proof_balance_equal_line_floor.js`
- `hint-tool/proof_balance_equal_line_floor_recipes.js`
- `hint-tool/proof_balance_equal_line_floor_view.js`
- `hint-tool/pattern_cases/b5-9345-r0.js`
- `hint-tool/pattern_cases/b5-9345-r0-promoted.js`
- `hint-tool/pattern_cases/b5-9345-r0-support.js`
- `hint-tool/pattern_cases/b5-9345-r0-view-support.js`
- `docs/b-equal-line-floor-wiki-fragment.html`
- `docs/b-equal-line-floor-wiki-review.md`
- `docs/research-b5-9345-r0.md`

本轮没有修改共享 Algebra、Source、GroupParity、Operators、Composition、CountSource、audit、UI、Wiki，没有修改现有 B 文件，没有重扫，也没有提交。父已经完成：

1. 把 `b.equal-line-floor` 登记到共享 Composition；
2. 通过 Operators 的 leaf proposals 调用 `FloorRecipes`；
3. 在两页 UI 中加载数学依赖；
4. 让独立 support 的默认原盘与推广通过不带 options 的 `P.proveHint` 与公共 replay。

父后续还需要把独立 view 接到默认渲染分发，合并 `docs/b-equal-line-floor-wiki-fragment.html` 与锚点 `b-equal-line-floor`，再跑父自己的默认入口测试。
