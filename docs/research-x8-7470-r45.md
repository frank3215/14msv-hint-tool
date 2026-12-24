# X8-7470 r45：可变长来源并集紧界

当前状态：独立生产候选与图卡视图已经完成，原盘、三来源推广、空线外组、
多雷锚点和六来源分页盘都由同一个生产 `Source.propose` 入口找到证书，
再由 `check_pattern.js` 经公共 `Cert.verifyProof` 重放通过。
`defaultWired=false`：共享 `proof_operators.js`、`proof_search.js`、
`proof_composition.js`、`proof_render.js`、Wiki 和页面均未修改，默认接线留给父层。

本轮未提交。

## 精确写集

- `hint-tool/proof_x_overlap_tight_source.js`
- `hint-tool/proof_x_overlap_tight_view.js`
- `hint-tool/pattern_cases/x8-7470-r45.js`
- `hint-tool/pattern_cases/x8-7470-r45-promoted.js`
- `hint-tool/pattern_cases/x8-7470-r45-support.js`
- `hint-tool/pattern_cases/x8-7470-r45-outside-zero.js`
- `hint-tool/pattern_cases/x8-7470-r45-anchor-two.js`
- `hint-tool/pattern_cases/x8-7470-r45-many.js`
- `docs/research-x8-7470-r45.md`

## 研究对象与最小证据

原盘来自
`/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/22e56322e6e1d6c5.json`，
id 为 `normal:X:8x8/[X]8x8-26-7470@r45`。盘面为 8×8、`[X]` 规则、`reach=2`、
总雷数 26，默认目标格是 `cell=7`，结论为空。

```text
r0  1F?F.3..
r1  ?F34FF..
r2  24F3F4?1
r3  23213F?.
r4  FFF44FF.
r5  FF4225FF
r6  ?.FF343F
r7  1?23FF3?
```

该轮最小证据只有以下三项：

- 线索 5 读数 3，`cross=true`，`reach=2`；
- 线索 23 读数 1，`cross=true`，`reach=2`；
- 总雷数 26。

盘面已有 22 面旗，所以全部未定格还要放 4 颗雷。其他数字只提供已经翻开的安全格，
不作为线索使用。支持脚本把原盘上除两条证据线索以外的数字全部擦成 `?` 后，
重新调用生产候选，所得步骤与原盘候选逐项相同，且公共重放继续通过。

## 通用命题

在任意尺寸的 `[X]` 盘面中，任取 `k≥2` 个当前可用的 exact count 来源
`S₁,…,Sₖ`。来源可以是：

- 当前授权证据中的 `[X]` 线索经 `x.count-source` 得到的未定格组；
- 快照里已经发表的 exact count 事实或 bound；若其中部分格后来已经确定，
  先用公共 `reduce-known` 投影到当前未定格。

同一数学来源会先去重，并优先保留已经发表的事实。候选只读取
`snapshot.facts` 和 `ctx.clues`，不读取盘面上未授权的数字。

记第 `i` 个来源在当前未定格中的格组为 `Sᵢ`，其中还要放的雷数为 `rᵢ`，
读数和为 `R=Σrᵢ`，全部来源并集为 `U=∪Sᵢ`。全盘未定格为 `A`，
并集外未知格为 `O=A\U`，全盘未定格还要放的雷数为 `T`。

现有 `source-cover` 对全体来源给出的普通上界至多为 `R`：每颗落在 `U` 中的雷
至少被一个来源数到，重叠格在相加时只会被重复计算，不会让同一颗雷变成两颗。
候选要求最终并集紧界确实达到 `R`，不使用加权多重覆盖收紧出来的更小上界。

通用紧界条件是：

1. 全部来源合并后的上界等于 `R`；
2. `T = R + |O|`。

由此直接得到：

- `U` 至多有 `R` 颗雷；
- `O` 每格至多一颗雷，全放雷也只有 `|O|` 颗；
- 两处合起来正好等于全盘剩余的 `T` 颗雷，所以 `U` 恰有 `R` 颗，`O` 全为雷。

`O=∅` 是上述命题的合法情形，不是额外前提。此时 `U` 就是全部未定格 `A`，
已有的 total 来源直接给出 `U` 恰有 `T=R` 颗雷。因此不生成空格组的 capacity
来源，也不生成空的线外上界和 `partition-tight`。

再任选一个包含目标格、且至少还有一个其他来源也包含目标格的来源 `S₁` 作锚点。
记其余来源的并集为 `V=∪ᵢ≥₂Sᵢ`，它们的读数和为 `C=Σᵢ≥₂rᵢ`。

- 只有一个其他来源时，它自身的 exact count 已经是 `V` 的确切上界，
  直接复用该 exact，不再对同一组发 `source-cover`；
- 有多个其他来源时，才用 `source-cover` 得到 `V` 至多有 `C` 颗雷。

因为 `U` 恰有 `R` 颗而 `V` 至多有 `C` 颗，落在 `U\V=S₁\V`（即 `S₁` 独有部分）
的雷至少有 `R-C=r₁` 颗。`S₁` 本身又恰有 `r₁` 颗雷，所以它的雷已经全部落在独有部分，
它与其余全部来源的重叠部分 `S₁∩V` 至多有零颗雷。目标在这片重叠组中，因此目标为空。

收束直接复用已有公共原子：

- 锚点读数恰为 1 时，锚点 exact 1 与独有部分至少 1 颗直接满足
  `bool.unique-intersection(val=1)`，一次推出重叠组为空，不再另发
  “重叠组至多零雷”和 `count.fill`；
- 锚点读数不是 1 时，继续用已有 `remainder` 从锚点 exact 减去独有组下界，
  得到重叠组至多零雷，再由 `count.fill` 把重叠组定空。

整条推导只使用上界占满、子组剩余和直接推论，没有反证、分类讨论或枚举。
生产候选没有注册新算子，也没有新增 checker。

## 生产候选与诊断边界

`proof_x_overlap_tight_source.js` 只保留来源读取、子集发现和公共算子的证书组合：

- `collectSources` 读取已发表 exact 事实与授权 `[X]` 线索并去重；
- `searchSelections` 按子集大小递增枚举，默认 `subsetWork=8192`、
  `maxCandidates=32`，预算独立，不按盘面尺寸、坐标或样例形状设上限；
- `analyzeSubset` 校验并集达到读数和、总额达到紧界、目标至少被两个来源包含，
  并为每个可用锚点记录独有组和重叠组；
- `buildChain` 按上述通用关系发出已有公共步骤；
- `sourceFixesTarget` 与 `hasDirectGoalSource` 在零/满来源已经一步定格目标时
  停止生成，避免多卡链抢占原有一步证。

`ATTEMPTS`、`properSolvedCount`、`analyzeAttempts` 已全部迁到
`pattern_cases/x8-7470-r45-support.js` 作为研究诊断。生产 source 不再导出它们，
也不导出 operator 表或 Cases 包装器；source 不 `require` `proof_state.js` 或
`proof_operators.js`。研究诊断中的条件反设记录只用于分析，
不会成为证明卡或生产候选。

## 五个样例与实测算子链

### 原盘：两个来源，单其他来源直接复用 exact

- 来源 1（线索 5）：`{4,6,7}` 恰有 1 颗雷；
- 来源 2（线索 23）：`{7,15,31,39}` 恰有 1 颗雷；
- 并集 `U=[4,6,7,15,31,39]`，6 格，至多有 2 颗雷；
- 线外 `O=[14,49]`，只有 2 格；全盘还要 4 颗雷，所以并集恰有 2 颗，
  线外两格全为雷；
- 除锚点来源 1 外只有一个来源 2，直接复用来源 2 的 exact 1 作为其他并集上界，
  不再发第二次 `source-cover`；
- 独有组 `{4,6}` 用 `remainder` 得 exact 1；
- 锚点 exact 1 与独有组 exact 1 直接走 `bool.unique-intersection`，
  推出重叠组 `{7}`（目标）为空。

公共目标依赖链共 8 步：

```text
x.count-source → x.count-source → source-cover → source → source
→ partition-tight → remainder → bool.unique-intersection
```

实际呈现 4 张卡，逐卡着色原子区均不超过 8。

### 三来源推广：多其他来源必须用 source-cover

盘面为 9×9、`reach=2`、总雷数 5，三条授权线索 `22、38、42` 均为 1：

- 来源 1：`{4,13,40}` 恰有 1 颗雷；
- 来源 2：`{36,37,40}` 恰有 1 颗雷；
- 来源 3：`{40,43,44}` 恰有 1 颗雷；
- 并集 `U=[4,13,36,37,40,43,44]`，7 格，至多有 3 颗雷；
- 线外 `O=[79,80]`，只有 2 格；全盘还要 5 颗雷，所以并集恰有 3 颗；
- 除锚点外还有其他 2 个来源，需要 `source-cover` 得到其他并集至多有 2 颗；
- 锚点独有组 `{4,13}` 至少 1 颗，锚点本身恰有 1 颗，
  由 `bool.unique-intersection` 推出重叠组 `{40}`（目标）为空。

公共目标依赖链共 10 步：

```text
x.count-source ×3 → source-cover → source → source → partition-tight
→ source-cover → remainder → bool.unique-intersection
```

支持脚本逐一穷举验证：任取三条来源中的两条再加总额约束，目标既可能是雷也可能是空；
必须三条线索一起参与才能得到证书。实际呈现 4 张卡。

### outside=0 推广：total 直接作为并集 exact

盘面为 5×5、`reach=1`、总雷数 2，两条线索 `12、22` 均为 1：

```text
?????
??.??
?.1.?
??.??
?.1.?
```

- 来源组为 `{7,11,13,17}` 和 `{17,21,23}`，并集 6 格就是全部未定格；
- 线外 `O=[]`，并集读数之和为 2，全盘还要 2 颗，total 直接给出并集恰有 2 颗；
- 不产生 `capacity` 空格组、线外 `source`、`partition-tight` 或全来源 `source-cover`；
- 单其他来源直接复用 exact 1，独有组 `{7,11,13}` 得 exact 1，
  `bool.unique-intersection` 推出目标 `17` 为空。

公共目标依赖链共 5 步：

```text
x.count-source → x.count-source → source → remainder → bool.unique-intersection
```

拒绝检查：

- 把总雷数从 2 改成 3，生产候选不再生成；`check_pattern` 移除总额前提后拒绝 `source`；
- 只保留一个来源时不生成候选；
- 枚举确认在给定来源与总额下，目标只能是空，不能是雷。

实际呈现 4 张卡；第二张卡直接说明“并集就是全盘未定格，total 给出 exact”，
不再出现空的“线外全放雷”步骤。

### anchor=2 推广：回退到两次 remainder 与 count.fill

盘面为 5×5、`reach=1`、总雷数 3，线索 `12` 读数为 2、线索 `22` 读数为 1。
并集 `6` 格覆盖全部未定格，线外为空，并集恰有 3 颗：

- 其他来源 exact 1 直接作上界；
- 锚点独有组 `{7,11,13}` 至少 2 颗；
- 锚点 `{7,11,13,17}` 恰有 2 颗，减去独有组至少 2 颗，重叠组 `{17}` 至多 0 颗；
- 因锚点不是恰 1 颗，不走 `bool.unique-intersection`，而由 `count.fill` 定空目标。

公共目标依赖链共 6 步：

```text
x.count-source → x.count-source → source → remainder → remainder → count.fill
```

把总雷数改为 4 后生产候选停止生成；`check_pattern` 此时拒绝 `source`。
实际呈现 4 张卡。

### 六来源推广：分页按实际卡片计算

盘面为 9×9、`reach=2`、总雷数 6，六条线索 `38、39、41、42、22、58` 均为 1。
六个来源都包含目标 `40`，并集 27 格覆盖全部未定格，线外为空：

- 并集读数和为 6，total 直接给出并集恰有 6 颗；
- 其他 5 个来源由 `source-cover` 得上界 5；
- 锚点独有组 `{29,36,47}` 至少 1 颗；
- 锚点恰有 1 颗，`bool.unique-intersection` 推出重叠组
  `{20,37,40,56}` 全为空，目标 `40` 在其中。

公共目标依赖链共 10 步：

```text
x.count-source ×6 → source → source-cover → remainder → bool.unique-intersection
```

视图按每张来源卡 2 个来源分页，实际生成 3 张来源卡加 3 张收束卡，共 6 张卡；
每张来源卡列出的线索不超过 2 条，逐卡计算的着色原子区均不超过 8。

## 任意 k 来源的图卡分页

`proof_x_overlap_tight_view.js` 从公共重放 trace 逆向读取来源、并集、线外组、
独有组、重叠组和最终收束算子，没有固定读取两条或三条 `x.count-source`。
它也接受已发表 exact 事实作为来源。

实际卡片数由来源数现场计算：

- `k≤3`：来源合并在一张来源卡中，加三张收束卡，共 4 张。
  三个来源组加并集最多产生 7 种非空成员组合，仍在 8 色上限内。
- `k>3`：来源按每页 2 个分页，来源卡数为 `ceil(k/2)`，
  最后一页再合并推出全部来源并集上界；总卡数为 `ceil(k/2)+3`。
  单页最多只有两个来源组和一个页并集；最后一页再加整体并集，着色原子区不超过 4，
  后续三张收束卡也不超过 2。这样不会把所有来源塞进一页，也不会被固定四卡限制卡住。

视图的 `assertCards` 按实际来源数和实际写出卡片数断言，不依赖样例写死卡数；
它逐卡用实际引用格组计算 `coloredAtomCount`，超过 8 个着色原子区即失败。
当前六来源样例实测为 6 张卡（3 张来源页加 3 张收束卡）。

若来源数达到 15 个，公式给出的实际卡片数为 11 张，超过项目规定的 10 张长证明
检查线；算法并不把任意大 `k` 截断，但那时应按实际卡片另做长证审计。

## 一步短证保护与公共边界

原 `[X]` 零线索、满线索已经可以由 `Cross.solveGoal` 用
`x-clue-fill` 一步定格。生产 `Source.propose` 在入口检查是否存在包含目标且读数
恰为 0 或恰等于组大小的来源；一旦存在就直接返回，不生成多卡紧界链。

支持脚本实测：

- 5×5 `reach=1` 零线索盘：原有入口得到 1 步 `x-clue-fill`，生产候选 0 条；
- 5×5 `reach=1` 满线索盘：原有入口以雷为目标得到 1 步 `x-clue-fill`；
  即使改以同一格为空的目标探针调用生产候选，也因存在满读数来源而返回 0 条。

边界检查还确认：

- 普通八邻 `count.source` 在 cross 模式下继续被公共检查器拒绝；
- 改变 `reach` 或授权读数后，旧 `x.count-source` 被公共重放拒绝；
- `N/X` 原始读数不一致继续由 `clueEvidenceError` 拒绝；
- 候选搜索与重放前后，`ctx.adj` 与 `Core.buildAdj(N)` 完全一致；
- 生产模块不注册新算子、不修改公共 checker、不依赖 `proof_state` 或
  `proof_operators`。

## 公共验收

公共样例入口与原盘、三来源推广使用同一个生产候选：
`pattern_cases/x8-7470-r45*.js` 的 `find` 直接调用
`Source.propose(ctx, snapshot, objective)`，不传搜索 options，也不经私有 Cases
服务；`check_pattern.js` 随后调用公共 `Cert.verifyProof` 重放并做前提移除拒绝测试。

本轮已通过的命令：

```bash
node --check hint-tool/proof_x_overlap_tight_source.js
node --check hint-tool/proof_x_overlap_tight_view.js
node hint-tool/check_pattern.js \
  x8-7470-r45 \
  x8-7470-r45-promoted \
  x8-7470-r45-outside-zero \
  x8-7470-r45-anchor-two \
  x8-7470-r45-many
node hint-tool/pattern_cases/x8-7470-r45-support.js
```

公共重放结果：

```text
PASS x8-7470-r45 · x.count-source → x.count-source → source-cover → source → source → partition-tight → remainder → bool.unique-intersection；关键前提移除后拒绝 x.count-source
PASS x8-7470-r45-promoted · x.count-source → x.count-source → x.count-source → source-cover → source → source → partition-tight → source-cover → remainder → bool.unique-intersection；关键前提移除后拒绝 x.count-source
PASS x8-7470-r45-outside-zero · x.count-source → x.count-source → source → remainder → bool.unique-intersection；关键前提移除后拒绝 source
PASS x8-7470-r45-anchor-two · x.count-source → x.count-source → source → remainder → remainder → count.fill；关键前提移除后拒绝 source
PASS x8-7470-r45-many · x.count-source → x.count-source → x.count-source → x.count-source → x.count-source → x.count-source → source → source-cover → remainder → bool.unique-intersection；关键前提移除后拒绝 source
```

支持脚本全部通过，覆盖：

- 五个盘面都由生产 `Source.propose` 找到直接证书并公共重放通过；
- 目标依赖链精确包含预期数量的 `x.count-source`、`source-cover`、`source`、
  `partition-tight`、`remainder`、`bool.unique-intersection` 与 `count.fill`；
- 已发表 exact 事实可作来源，纯事实无 clue 时也不回查 clue；
- `outside=0` 不生成空 capacity 或 `partition-tight`，并验证总数不紧和单来源拒绝；
- 多雷锚点使用两次 `remainder` 与 `count.fill`，不使用 `bool.unique-intersection`；
- 六来源分页实际为 6 张卡、3 张来源卡，每卡着色原子区不超过 8；
- 各种子集预算、evidence-only、`ctx.adj`、原始读数和零/满一步保护均保持通过；
- `Source` 不再导出 `ATTEMPTS`、`analyzeAttempts`、`properSolvedCount`。

## 默认接线状态与剩余

`defaultWired=false`。本轮没有修改任何共享搜索、渲染、Wiki 或页面文件。
支持脚本只把共享默认 `P.proveHint` 作为基线探针，不把它的输出当作本轮候选已经接入：

- 原盘共享默认当前也能给出同算子序列的 8 步证明并重放通过，但该路径不调用
  `proof_x_overlap_tight_source.js`；
- 三来源推广盘共享默认仍退回单张 `x-network`；
- 六来源盘共享默认同样退回 `x-network`；
- 共享 `proof_render.js` 不会自动分发到 `proof_x_overlap_tight_view.js`。

剩余工作只在父层接线：

1. 在共享搜索/算子生成入口登记并调用生产 `Source.propose(ctx, snapshot, objective)`，
   不再另造算子或 checker；
2. 在公共渲染分发中识别 `x-source-union-tight` 重放链并调用独立视图；
3. 视接入结果补齐公共 audit/Wiki/页面和父层默认验收；
4. 若要在任意超大 `k` 上宣传长证可读性，按实际卡片数对超过 10 张的情况另做审计。

在这些接线完成前，只能说独立生产候选、公共重放和独立图卡视图已经完成，
不能说默认搜索或网页已经使用本轮实现。
