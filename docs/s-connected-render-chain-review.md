# S5 连通小片完整链渲染修复报告

基准：`5fd42c8`

## 三个实际失败

公共入口的 `renderProofText` / `renderProofHtml` 都因同一个原因失败：
`尚未支持的计数图卡：count.connected-small-region-empty`。

旧 `proof_connected_small_region_view.js` 只接受一条单卡链：
`source/sum* → count.connected-small-region-empty → count-fill`，
并且要求目标格为空。三个真实 trace 都不符合这条单卡假设：

| 关卡 | 目标 | 实际完整链 | 旧 View 的第一个拒绝点 |
| --- | --- | --- | --- |
| `normal:S:5x5/[S]5x5-10-10650@r9` | `(0,2)` 是雷 | `source → bool.domino-partner-cover-safe → count.connected-small-region-empty → bool.unique-intersection` | `proof.target.value !== 0`；放宽后又因小片区结论不含目标、末尾不是 `count-fill` 拒绝 |
| `normal:S:5x5/[S]5x5-10-7869@r14` | `(3,4)` 为空 | `source → bool.domino-partner-cover-safe → count.connected-small-region-empty → count-fill` | 第 2 步搭档覆盖不是 `source/sum` |
| `normal:S:5x5/[S]5x5-10-11633@r10` | `(0,0)` 为空 | `source → bool.domino-partner-cover-safe → count.connected-small-region-empty → count-fill` | 第 2 步搭档覆盖不是 `source/sum` |

三例的 `count.connected-small-region-empty` 都只发布计数事实，
重放前后盘面不变；盘面的安全格变化分别来自前置搭档覆盖和末尾步骤。
10650 例的小片区只推出中间格 `(0,4)` 没有雷，随后与线索 ① 的剩余
未知格做唯一交集，才推出目标 `(0,2)` 是雷。

## 修改后的完整链

`proof_connected_small_region_view.js` 保留旧的简单链单卡路径：
`source/sum* → connected-small-region → count-fill` 仍合成一张卡，
因此旧原盘 `s5-12508-r3-next` 和两线索推广例 `s5-12508-r3-next-promoted`
继续保持 1 张卡。

只有 trace 含前置搭档覆盖、末尾唯一交集，或目标为雷时才进入完整链路径。
完整链没有跳步：

- View 通过 UMD 直接依赖 `proof_certificate.js`。`render`、`analyze`、
  `inspectTrace`、`html`、`text` 都先由 View 自己调用
  `Certificate.verifyProof(proof)`；未通过或没有返回完整 trace 时直接拒绝。
  随后逐字段深比较传入的 `trace` 与公共重放返回的真实完整 trace，覆盖根
  `imports` / `assumptions`、`step.scope` / `index`、每步 `before` / `after`、
  `facts`、`reads` 和已解析前提等全部字段，不信任调用方传入的 trace。
  旧单卡路径也走同一自校验；在真实末步之后补填安全格或雷格，以及篡改任意
  步骤字段，都会因不再完全相等而被拒绝。原有的 `traceContext` 结构检查
  保留为附加约束。
- 每个前置 `source` / `sum` 继续由原有独立检查器核验，并各自用公共
  `View.createProofWriter` 成卡。
- `bool.domino-partner-cover-safe` 直接复用现有
  `proof_domino_partner_cover_view.js` 成卡，卡内跳转引用来源结论。
- 小片区步骤继续由 `proof_connected_small_region.js` 的
  `check` / `inspect` 重算。它只发布计数结论，不把格子提前记成安全。
- 小片区后紧接同结论的 `count-fill` 时，两步合并成一张卡：
  `before` 取小片区步骤前，`after` 取填格步骤后，正文同时保留零上界
  原因和填格结论，`recordIndices` 记下两步归属。多格结论标题为
  「蓝区全为空」；单格结论标题写「C为空」。
- 10650 的小片区是中间单格空结论，后面是唯一交集，因此保留单独的
  中间卡，标题为「C为空」；其盘面仍是该步重放后的原状态，不提前把
  C 标成安全。末尾 `bool.unique-intersection` 再由公共
  `proof_composition.js` 的 `uniqueIntersection` 重算唯一交集，并核对
  声明、已发表事实与最终盘面。
- 每张完整链图卡都带 `recordIndices`。检查每张卡的归属非空、连续且
  有效，卡面 `before` 必须等于首个归属步骤的 `before`，`after` 必须等于
  最后归属步骤的 `after`；返回前再把所有卡的 `recordIndices` 拼接排序，
  要求恰好覆盖 `0..trace.steps.length-1` 每步一次。图卡数不强行等于
  trace 步骤数。旧的简单链单卡也带完整 `recordIndices`，分别覆盖原盘的
  `[0,1,2]` 和两线索推广例的 `[0,1,2,3,4]`。
- 事实依赖遍历仍拒绝未进入目标推导的计数来源；任何不支持的前置或末尾
  步骤、缺失收尾、多个小片区、分支、导入、假设或多余步骤都会使 View
  拒绝。公共 `Certificate.verifyProof` 与公共 trace 回放没有放宽。

## 实际卡数

三个渲染失败在真实无选项 `Prover.proveHint` 后，经公共
`renderProofText` / `renderProofHtml` 实际呈现：

| 关卡 | 实际卡数 | 卡序列 | `recordIndices` |
| --- | --- | --- | --- |
| 10650@r9 | **4** | 蓝区恰有 1 颗雷 → B为空 → C为空 → A 是雷 | `[0]`、`[1]`、`[2]`、`[3]` |
| 7869@r14 | **3** | 蓝区恰有 1 颗雷 → B为空 → 蓝区全为空（合并第 3、4 步） | `[0]`、`[1]`、`[2,3]` |
| 11633@r10 | **3** | 蓝区恰有 1 颗雷 → B为空 → 蓝区全为空（合并第 3、4 步） | `[0]`、`[1]`、`[2,3]` |

公共文本和公共 HTML 的卡数、标题顺序都与上表一致；公共 HTML 每张卡的
整盘状态对齐该卡 `recordIndices` 最后一个步骤的 `after`：

- 10650 第 3 张卡（`C为空`）盘面仍把 C 和目标格保持为未知，第 4 张卡
  才完成唯一交集，把目标标成雷、C 标成空。
- 7869 / 11633 第 2 张卡只把搭档覆盖得到的安全格画出，蓝区仍为未知；
  第 3 张合并卡才在填格完成后把蓝区标成安全。

旧原盘与两线索推广例仍各呈现 1 张「蓝区全为空」，分别带
`recordIndices=[0,1,2]` 与 `[0,1,2,3,4]`；原有保证保持不变。

## 适用范围

新的完整链路径适用于满足下列条件的已校验 v2 根作用域直接证明：

1. 普通计数读数且只启用 `[S]` 或 `[C]` 连通规则。
2. trace 恰有一个 `count.connected-small-region-empty`。
3. 它前面的步骤可由已校验的 `source` / `sum`（不改变盘面）和
   `bool.domino-partner-cover-safe` 组成；每个来源事实都仍须进入
   可见依赖链。
4. 它后面恰有一个收尾：
   - `count-fill`，且小片区结论包含目标格，目标为空；此情形下小片区与
     填格合并为一张卡；或
   - `bool.unique-intersection`，目标为雷，收尾先引一条已授权线索的
     剩余未知格，再引刚得到的小片区零上界，且小片区结论是一个可被
     唯一交集消去的单格空结论；此情形下小片区保留为独立的中间卡。

分支、导入、假设、多个小片区、其他前置/末尾算子、非普通读数，
以及目标为空时的上述唯一交集收尾，仍由 View 明确拒绝。

## 专项与核对

新增三份真实回归样例：

- `hint-tool/pattern_cases/s5-render-chain-10650-r9.js`
- `hint-tool/pattern_cases/s5-render-chain-7869-r14.js`
- `hint-tool/pattern_cases/s5-render-chain-11633-r10.js`

每份样例都从真实无选项 `Prover.proveHint(input)` 出发，核对最小
`evidence` 未被扩张和输入未被修改；随后直接调用完整链 View，核对：

- 实际卡数（10650 为 4 张，7869 / 11633 各 3 张）；
- 全部步骤的 `recordIndices` 映射，覆盖 `0..3` 每步恰一次，合并卡归属
  `[2,3]`；
- 每张卡 `after` 对齐其最后归属步骤的 `after`，合并卡 `before` 对齐
  小片区步骤之前；
- 篡改 trace 的 `index` / `scope`、在末步后补填安全格或雷格均被拒绝，
  篡改证明被 View 自身的 `Certificate.verifyProof` 拒绝。

样例再调用无选项公共 `renderProofText` / `renderProofHtml`，解析公共
文本的卡标题顺序和公共 HTML 中每张卡的整盘状态，逐张对照该卡最后覆盖
步骤的 `after`，并核对搭档覆盖、零上界中间卡与填格后的严格盘面时序。

验收命令：

```bash
node hint-tool/check_pattern.js \
  s5-render-chain-10650-r9 \
  s5-render-chain-7869-r14 \
  s5-render-chain-11633-r10 \
  s5-12508-r3-next \
  s5-12508-r3-next-promoted
```

本轮按要求只运行该命令；未运行浏览器，未提交。
