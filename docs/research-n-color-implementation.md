# N5-12273 r15：可组合颜色差原子第一阶段实现

## 范围与当前状态

本阶段把 `[N]` checker 相消中的零读数颜色差拆成两个独立、可复用的原子关系，并把它们接入现有统一组合队列。生产代码不增加 `[N]` 专用 BFS，也不构造私有线索列表。

已完成的部分：

- `hint-tool/proof_color_difference.js` 是只依赖 `engine.js` 的纯模块，包含理论规范化、两个独立算子的校验与生成，以及语义展示描述符。
- `hint-tool/proof_search.js` 在 N 入口完成 SAT 预检后，先调用现有统一队列；找到并回放通过后才返回，否则才回退旧的 N 求解器。
- `hint-tool/proof_rules.js` 隔离了 N/X 下直接重读普通线索数值的旧 derive 规则，保留总雷数与已证 `count` 界的使用。
- `hint-tool/pattern_cases/n-color-difference.js` 与 `n-color-difference-general.js` 作为原盘和推广盘标准样例；开发辅助逻辑只在 `n-color-difference-support.js`。
- 共享的默认注册、浏览器脚本顺序和启动就绪检查已由父代理/D 完成；本阶段未修改 `count_bounds_core.js`、`proof_composition.js`、`proof_operators.js` 或网页脚本。

## 两个独立原子

### 1. 零读数颜色差：`n.color-balance`

适用前提是一条证据中的 `[N]` checker 零线索。把线索周围当前未翻开的偶色邻格记为浅色组，奇色邻格记为深色组；周围已经确定的雷按颜色计入两侧旗数。因为零表示浅色雷数与深色雷数相同，所以：

> 浅色未知格中的雷数 − 深色未知格中的雷数
> = 深色已知雷数 − 浅色已知雷数。

例如线索旁已有一面浅色旗、两面深色旗，那么浅色未知格中的雷就比深色未知格恰好多一颗。

校验器从 `N` 和棋盘状态重新计算八邻格与颜色，检查零读数和证据中的该线索，再核对两块未知格和两侧已知雷。它不枚举雷位，也不读取总雷数。已知空白邻格不进入两个未知组。

### 2. 可复用雷数上界：`n.difference-upper-bound`

适用前提只有一条已经成立的零读数颜色差命题，以及当前盘面上已经确定的雷。若浅色未知组比深色未知组多 `d` 颗雷，浅色组一共只有 `p` 格，那么深色组不可能超过 `p-d` 颗雷；再与深色组自身的格数取较小者，就得到深色组的普通 `count` 上界。反过来，若已知的是深色组比浅色组多，或关系给出的是下界，也可按同一差额推出浅色组的雷数上界。

这一步只把一条颜色差关系转成一条普通 `count max` 命题，不读取总雷数，不补做剩余格填充，也不输出目标格结论。后续由现有 `count` 组合规则消费该上界。

两个算子的职责因此保持分开：

| 算子 | 输入 | 输出 |
|---|---|---|
| `n.color-balance` | 棋盘、零线索、当前已知雷 | 有向颜色差关系 |
| `n.difference-upper-bound` | 一条已证颜色差关系、当前已知雷 | 某一颜色未知组的雷数上界 |

## 纯模块接口

`proof_color_difference.js` 的 UMD 包装只依赖 `engine.js`。Node 端挂载为模块导出，浏览器端挂载为 `HintProofColorDifference`。主要导出如下：

| 导出 | 作用 |
|---|---|
| `THEORY = 'color-difference'` | 新关系理论名 |
| `OP_BALANCE = 'n.color-balance'` | 零读数颜色差算子名 |
| `OP_UPPER_BOUND = 'n.difference-upper-bound'` | 关系转普通上界算子名 |
| `theory` | `normalize / negate / split / holds` |
| `operators` | 两个算子的 `check / generate`，可合并进统一注册表 |
| `extension` | `{ theories, operators }`，与 `Composition.createRegistry` 的扩展形状一致 |
| `normalizeColorDifference` | 独立规范化有向颜色差命题 |
| `derivedUpperBounds` | 从有效关系与当前盘面计算可推出的普通上界 |
| `displayDescriptor` | 供后续图卡适配器使用的语义描述，不含最终文案和布局 |

理论支持 `exact`、`min`、`max` 三种关系方向。`exact` 的否定拆成两个互斥方向；`split` 枚举从 `-|深色组|` 到 `|浅色组|` 的全部整数差，至多九种；`holds` 只按当前已定格和剩余未知格的上下范围判断，不调用搜索。

共享注册由 `proof_composition.js` 完成：Node 端在 `createRegistry` 中合并 `ColorDifference.extension`，浏览器端在 `proof_composition.js` 前加载 `proof_color_difference.js`。`proof_search.js` 不直接依赖新模块，只使用默认注册表和原有统一队列，因此不会产生循环依赖。

## 两卡展示模块

`proof_color_difference_view.js` 是独立 UMD 模块，Node 依赖 `engine.js`、`proof_core.js`、`proof_view.js` 和 `proof_color_difference.js`，浏览器挂载为 `HintProofColorDifferenceView`。它不依赖共享的 `proof_algebra_view.js`、`proof_render.js` 或页面脚本，供父代理后续接入。

接口为 `handles(op)`、`inspect(proof, entry)`、`card(proof, entry, options)`、`renderStep(proof, entry, options)` 与 `renderTrace(proof, trace, options)`；`render` 对单个重放条目返回单卡结果，对 trace 或条目数组返回 `{ writer, items, cards, analyses, html, text }`。每项同时带 `op`、`number`、`analysis`、`card`、`html` 与 `text`，便于页面按步骤使用，也便于直接检查图卡数据。

展示前会严格核对重放数据：

- 只接受已校验 v2 `[N]` checker 证明中的 `n.color-balance` 或 `n.difference-upper-bound` 重放条目；
- 读取该条目的 `before`、`step.claims` 与解析后的 `premises`，要求 `before` 与盘面已知事实一致、`premises` 与步骤引用一致、`facts` 与当前 claim 一致，且该原子不改变格状态；
- 调用 `proof_color_difference.js` 的算子 `check` 在 `before` 上重新计算，再用 `displayDescriptor` 核对有向色组和上界；上界卡还会用 `derivedUpperBounds` 从当前前提和 `before` 重算候选并匹配；
- 删除前提、改动 claim、改动已知旗或改动上界值都会被拒绝，不会退回使用旧状态或步骤外线索。

两张卡都通过 `View.createProofWriter` 生成，不写死证书或最终目标：

- `n.color-balance` 标题直接写出有向颜色组的雷数差，例如「蓝区比橙区多 1 颗雷」；正文只引用零线索编号、当前已知旗和未定两色组。
- `n.difference-upper-bound` 标题用空格分布表达上界，例如「橙区至少有 1 个空格」；正文先重述当前已证颜色差，再说明即使另一色未知格全是雷，被约束颜色组也至多有几颗雷。
- 未知同色组按固定蓝/橙着色，单格颜色组改用字母，线索用 `①` 等编号；渲染后会检查正文出现的每个色区名称都在图上实际着色，且每个被引用的多样格色组逐格有阴影。
- 两张卡的结论都只是颜色差或组上界，`conclusions` 为空，`after` 与 `before` 相同，目标格保持未定。

## 生产搜索接入

`proof_search.js` 新增一个局部函数 `unifiedCancellation`，统一调用已有的 `Cases.generateProof`：

- 选项强制 `avoidRefutation: true`、`maxDepth: 0`，只接收正向直接证明；
- 使用默认 `Composition.registry` 和公共 `Certificate.replayNode / createReplayHandle`；
- 只有返回状态为 `proved`、节点为直接证明，并且公共证书回放通过时才采用；
- 没有找到或回放失败时才回退旧的 `Cancellation.solveGoal`。

两个生产 N 入口均已分流：

- `searchProof` 在 N 的 SAT 强制性与一致性预检之后先试统一队列，再把节点交给原有 `certify` 路径生成并回放 v2 证书。
- `proveUnifiedHint` 在相同的 SAT 预检之后先试统一队列，再用公共 `verifyProof` 回放；失败才执行旧的单步 N 证明。

这条接入不向统一搜索注入全盘隐藏线索，也不为 `[N]` 新增专用搜索遍历。总雷数仍只在已有 `count`/`total` 组合规则需要时进入推导。

## 普通 derive 的 N/X 隔离

`[N]` 的显示值是有符号差，`[X]` 的显示值是十字线和，两者都不能解释成普通八邻雷数。`proof_rules.js` 的 `verifyDerive` 因此在处理完 `n-*`、`x-*` 专用规则后，对 N/X 模式只放行两类不重读物理线索的旧 derive：

- `total-unit`：只使用证据中的总雷数和当前已定格；
- `count-fill`：只使用已经建立的普通 `count` 界；若 `from` 指向物理线索，`physicalClue` 本身会拒绝 N/X。

普通 `clue-unit`、`total-partition`、`clue-diff`、`path-quota` 等规则在 N/X 下直接返回模式错误。已有 N 专用规则和旧 N 证书不受影响。

## 原盘与推广盘验收

样例辅助文件不使用临时重复注册，也不自行调用私有搜索或遍历。样例发现与验收统一走默认生产入口 `Prover.proveHint`，由它在 SAT 预检后进入既有 `Cases` 统一队列、使用默认公共注册表，成功后再由公共 `verifyProof` 重放。样例没有写死证书；每一步都由统一队列自行提出，再由公共回放重算。

### 原盘

```text
012F.
??F0.
01F..
00F1.
012F.
```

证据只有零线索 `cell=8, value=0`、checker 相消和总雷数 10；目标为格 4 是雷。默认统一队列自行找到：

```text
n.color-balance
  → 浅色未知组 [4,14] 比深色未知组 [9,13] 恰好多 1 颗雷

n.difference-upper-bound
  → [9,13] 至多有 1 颗雷

bool.unique-intersection
  → 与全盘剩余 5 颗雷合用，推出 [4,14,19,24] 都是雷
```

第三条是已有的普通组合规则，不是颜色差模块的一部分。它直接消费第二条产生的普通 `count` 上界和总雷数，证明中没有出现 `n-total-quota`。

### 6×6 推广盘

```text
??????
?.F.??
?F0.??
?..???
??????
??????
```

证据只有零线索 `cell=14, value=0`、checker 相消和总雷数 6；目标为格 7 是雷。统一队列找到同一组算子：

```text
n.color-balance
  → 浅色未知组 [7,9,19] 比深色未知组 [15,20] 恰好多 2 颗雷

n.difference-upper-bound
  → [15,20] 至多有 1 颗雷

bool.unique-intersection
  → 与全盘剩余 4 颗雷合用，推出 [7,9,19] 都是雷
```

推广盘改变了多个真正参与推导的条件：方盘边长由 5 变为 6，总雷数由 10 变为 6，零线索位置改变，颜色差由 1 变为 2，两色未知格大小由 `2/2` 变为 `3/2`，已有旗数也由 5 变为 2。它不是旋转、加无关线索或只改目标格。

### 拒绝测试

`n-color-difference-support.js` 中的拒绝测试全部从已通过证书取真实步骤，只改动一个关键条件：

- 把零线索改成显示值 1：`n.color-balance` 拒绝；
- 把线索旁一面参与颜色差的旗改成已开安全格：原颜色差关系不再成立，`n.color-balance` 拒绝；
- 删除上界步骤引用的颜色差前提：`n.difference-upper-bound` 拒绝；
- 只把上界值从 1 改成 0：`n.difference-upper-bound` 拒绝；
- 去掉总雷数后，前两条原子步骤仍独立通过，说明颜色差与上界都不依赖总额。

标准命令的验证结果：

```text
node hint-tool/pattern_cases/n-color-difference.js
PASS n-color-difference · n.color-balance → n.difference-upper-bound → bool.unique-intersection
PASS n-color-difference-general · n.color-balance → n.difference-upper-bound → bool.unique-intersection
PASS ordinary N/X boundary
PASS color-difference view

node hint-tool/check_pattern.js n-color-difference n-color-difference-general
PASS n-color-difference
PASS n-color-difference-general
```

样例独立运行还会分别调用默认生产 `Prover.proveHint` 的普通入口和 `atomicOnly` 入口，确认两条入口都从默认组合队列返回同样三步直接证书并通过公共 `Prover.verifyProof` 重放，然后把重放 trace 交给 `proof_color_difference_view.js`：

- 原盘两卡标题为「蓝区比橙区多 1 颗雷」「橙区至少有 1 个空格」；
- 6×6 推广盘两卡标题为「蓝区比橙区多 2 颗雷」「橙区至少有 1 个空格」；
- 两盘的两张卡都检查了文本、HTML、`opts.regionColors`、`opts.letters`、`opts.clueBadges`、`references` 和目标格仍为未定；
- 另用 4×4 边角零线索构造单格字母布局检查，确认一格组显示为 `A`，另一组两格着橙色，线索保留 `①` 编号。

## 普通线索误读 N/X 显示值：最小复现

最小盘面为 3×3：

```text
0..
...
???
```

`[N]` checker 下，线索在格 0 显示 0。一个合法盘面是只在格 1 和格 4 放雷：

```text
010
010
???
```

格 1 是深色，格 4 是浅色，两侧各一颗雷，所以线索 0 的带符号和确实为 0；目标格 1 实际是雷。若把显示值 0 当作普通邻雷数，则会得到格 1、3、4 的普通雷数为 0，进而推出三格全空，直接与这个合法盘面矛盾。

`[X]` 的同类最小反例使用 5×5 盘面，中心格 12 是十字零线索：

```text
.....
.....
..0..
.....
.....
```

只在格 6 放雷的模型满足 `[X]` 零读数，因为格 6 只是中心的斜邻格，不在中心十字线上；但把 0 当作普通八邻雷数会错误地把格 6 推成空。

修复前，普通线索读取链可从 N 零线索建立普通 `count exact 0`，再由 `count.fill` 推出三格全空；X 十字线读数也会被同样的普通读取链误读，公共证书校验错误地接受。父代理已在两个语义入口补上边界：

- `proof_operators.clueInfo` 拒绝 `cancellation` 与 `cross`；
- `count_bounds_core.physicalClue` 拒绝 `cancellation` 与 `cross`；
- `ordinary(ctx)` 本身保留，因此依赖总雷数以及已证普通 `count` 的规则仍可使用。

本阶段在 `n-color-difference-support.js` 中重新核对了修复后的公开行为：

- 上述两颗雷的模型满足 `[N]` 零约束，只在斜邻格 6 放雷的模型满足 `[X]` 十字零约束；
- `Core.clueInfo` 仍能复现旧的普通读取结果（已知雷 0、未知邻格 `[1,3,4]`）；
- `Count.physicalClue` 与普通 `Count.read` 对这条 `[N]` 线索返回空；
- 手工注入的“普通 `count.source` 读取 N/X 零线索 → `count.fill` 推出全空”两张 v2 证明均被公共 `Certificate.verifyProof` 在 `count.source` 处拒绝；
- 分别从 N/X 证据中的总雷数建立普通 `count` 界、再由 `count.fill` 消费的两张公开证明继续通过；
- N 与 X 下，`clue-unit`、`total-partition`、`clue-diff`、`path-quota` 均被 `verifyDerive` 拒绝，`total-unit` 与消费已证界的 `count-fill` 仍通过。

建议后续新增普通计数规则时继续把边界放在物理线索读取函数，而不是整体关闭 `ordinary(ctx)`：这样可以阻止 N/X 数值被误当普通邻雷数，同时保留总雷数和已证 `count` 命题的正常组合。任何直接调用 `Core.clueInfo` 的新入口都需要同样的 N/X 模式隔离和最小拒绝样例。

## 后续 Wiki 方案

本次不修改 `proof-wiki.html`。将来为这两个关系增加条目时，按新增要求执行：

- 每条先讲清适用的游戏规则与盘面现象，再给具体小棋盘和一个明确问题，不写操作建议。
- 棋盘配图使用游戏原生的雷、空、旗/问号符号，用高亮区分已知格、未定格和推出的格，尽量不使用字母标签。
- 颜色差条目同时画出浅色组比深色组多雷以及反向的雷空对称情形，让读者能直接数旗、数邻格并检查结论。
- 上界条目画出一条已证颜色差和一组格数限制，读者可数出“另一组最多有几颗雷”；总雷数的组合留给后续普通计数条目。

## 尚未接入与验收边界

当前已经具备：纯理论/原子校验与生成、默认注册表加载、两个生产 N 搜索入口、普通 derive 隔离、两卡展示纯模块，以及原盘和推广盘的默认生产入口、公共回放与图卡数据验收。

尚未完成或不在本阶段范围内：

- 共享 `proof_algebra_view.js`、`proof_render.js`、页面脚本和样式尚未接入 `proof_color_difference_view.js`；这些共享文件由父代理接入，本阶段未修改。
- 审计分类和全量扫描尚未纳入这两个新算子；页面默认展示与视觉截图也尚未验收。
- 推理 Wiki 尚未新增条目、目录和示意图。
- 旧 `n-total-quota`、`n-network-cancel` 等通用 N 路径仍然保留，供新原子链不能覆盖的复杂局面使用；没有把它们整体删除或降级。
- 没有进行全量关卡扫描或浏览器视觉验收，因此不能把本阶段表述为全部生产验收完成。
