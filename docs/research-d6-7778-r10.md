# D6-7778 round 10 目标格 0 安全：派生计数与多米诺搭档覆盖

**状态：独立纯模块、独立图卡视图和两个自动搜索样例已实现；父代理已把 `PartnerCover.operators` 接入默认 registry。** 生产 `Cases.generateProof` 对原盘和 4×4 推广盘都能自行找到 `bool.domino-partner-cover-safe` 证书，默认证书回放与两个标准 `check_pattern` 样例均已通过。新视图 `hint-tool/proof_domino_partner_cover_view.js` 独立核对真实重放 entry 并用公共 `View.createProofWriter` 出卡；父代理尚需把该视图接到统一图卡描述器的默认分支。本项工作未修改共享文件。

## 一句通用命题

在 `[D]` 多米诺规则中，每颗雷恰好有一颗上下左右相邻的雷搭档。对任一未定格 `T`，若 `T` 没有已知雷正交邻，且 `T` 的每一个未知正交邻格 `p` 都落在某个当前生效的计数事实 `F_p` 中，同时满足：

1. `F_p` 也包含 `T`；
2. `F_p` 扣除其中已知雷后，至多还允许一颗雷；
3. `F_p` 允许的上下界形式为“恰有”或“至多有”；

那么 `T` 必为空。

可变的量包括盘面大小、`T` 的位置、`T` 的未知正交邻格数、计数事实的条数、格数和来源、已知旗数与已知空格数。计数事实可以来自普通线索，也可以来自此前已经校验并写入证明状态的派生计数。这个关系只读取正交邻接、已知雷/空格状态和上述计数事实，不读取总雷数或其他数字线索。

这条命题没有引入新的几何形状。现有 v1 规则 `domino-partner-cover-cap` 已表达同一数学关系，但它的前提只接受一条能直接覆盖 `T、p` 的普通线索，且没有登记成可消费派生计数事实的 v2 原子。本轮的最小推广就是把覆盖来源从“单条普通线索”放宽到“当前可用的计数事实”。

直接说明如下：按 `[D]`，每颗雷都必须有一颗上下左右相邻的雷搭档。`T` 的已知邻格中没有雷，可能的搭档只能来自未知正交邻格 `p`；每个 `p` 都与 `T` 一起落在一个至多一雷的计数事实里，所以都不能和 `T` 同时为雷。`T` 没有可以和它紧挨着的雷，所以 `T` 为空。

## 原盘与精确证据

研究对象是 `/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/c5988ac3d1599978.json`，ID 为 `normal:D:6x6/[D]6x6-10-7778@r10`。

```text
......      r0
.3....      r1
......      r2
?2?2..      r3
222...      r4
FF2..1      r5
```

0-based 行优先编号下，目标为 `cell 0`（左上角），结论是安全。本例只允许使用下面的精确证据和盘面已知状态：

```json
[
  { "kind": "clue", "cell": 7, "value": 3 },
  { "kind": "clue", "cell": 19, "value": 2 },
  { "kind": "domino" }
]
```

`total=10` 仅存在于扫描记录元数据中，证明与样例均不读取。盘面其余数字格只作为已经翻开的安全格；它们周围的读数不参与任何一步。

- 线索 `cell 7 = 3` 的当前未知邻格是 `[0,1,2,6,8,12,13,14]`，且没有已知旗，所以这八格中恰有三颗雷。
- 线索 `cell 19 = 2` 的当前未知邻格恰为 `[12,13,14]`，没有已知旗，所以这三格中恰有两颗雷。
- 两条线索共同看到橙区 `S=[12,13,14]`；线索 `19` 的两颗雷全在 `S` 中。
- 线索 `7` 比线索 `19` 多看到蓝区 `B=[0,1,2,6,8]`，且读数多一，所以 `B` 恰有一颗雷。
- 目标 `0` 的正交邻格只有 `1` 与 `6`。它们都属于蓝区 `B`，目标 `0` 自己也属于 `B`。
- 按 `[D]`，`0` 若是雷，搭档只能是 `1` 或 `6`；无论选哪一格，都会与 `0` 一起在 `B` 占两颗雷，而 `B` 只有一颗雷。因此 `0` 必为空。

`[D]` 确实是必要证据：去掉 `domino` 后，只保留两条线索与盘面已知状态时，让 `0、12、13` 为雷即可满足两条线索。加入 `[D]` 后，`0` 与 `1` 或 `6` 成对会直接违反 `B` 恰有一颗雷。

## 两步直证卡面

第一张卡先写出两条授权线索合用的结论。线索编号按证据顺序：`cell 7` 为 ①，`cell 19` 为 ②。蓝区与橙区分别着色，不把尚未推出的格子写成雷或空。

**蓝区恰有一颗雷**

> 线索 ②看到的两颗雷都在橙区。线索 ①也看到橙区，并且比线索 ②多要一颗雷；线索 ①独有的蓝区因此恰有一颗雷。

第二张卡使用刚推出的蓝区结论与 `[D]`。目标 `cell 0` 标为绿框 `A`，它的两个正交邻格 `1、6` 分别标为 `B、C`，蓝区保留蓝色。

**A为空**

> [D] 每颗雷必须有一个上下左右相邻的雷搭档。由前置计数结论，蓝区的未定格中至多有一颗雷。A上下左右仍未定的邻格只有B、C。这些就是全部可能与A配成雷对的格：每一格都与A同处一个至多一颗雷的组，所以它们不能和A同时有雷。每颗雷必须有搭档，这些格都不能与A配成雷对，所以A为空。

独立视图使用普通 `api.letter` 给目标与上下左右仍未定的邻格写单格字母 `A、B、C`，用 `api.group` 给当前前提的未定格组着色，蓝区保留蓝色。若目标还有已知为空的其他邻格，正文只在此时补一句“其他邻格已知为空”，因此列出的字母就是全部可能搭档。HTML 与文本共享同一份 `View.createProofWriter` 卡数据：第二张卡不引用原始数字线索，`reference(ref)` 回调实际收到前置结论引用 `{kind:"bound",scope:"root",id:3}`，视图自身不硬编码“结论 1”。正文只写雷、空和上下左右关系，直接列出全部可能雷邻并推出 `A` 为空，不出现坐标或算式。

父代理把本视图接入统一图卡描述器后，默认 HTML/文本渲染会直接调用这条卡面；当前标准样例已通过视图入口检查标题、单格字母、组色、前置结论回调和上面的直证文案。

## 默认生产入口：接入算子前的基线与当前结果

在默认 registry 尚未登记 `bool.domino-partner-cover-safe` 时，只传入上述精确证据调用默认生产 API，得到下面的基线：

| 调用 | 实际结果 |
|---|---|
| `P.proveHint(input)` | `ok:false`，`证明搜索超出限制（局面过大或规则不足）`，约 2.1 秒；没有返回证书，因此无可交给公共 `verifyProof` 或 writer 渲染的对象 |
| `P.proveHint(input,{atomicOnly:true})` | `ok:false`，`统一算子搜索在本次预算内未找到完整证明` |
| 统一搜索放大到 `ms:20000, work:1000000, checks:40000` | 仍为 `ok:false`；记录以 `depth-limit`、`total-budget` 终止，未穷尽搜索 |
| `P.hasOneStepProof(input)` | `false` |
| 启用 `avoidRefutation`、`avoidCases`、`alternatives` 的现有入口 | 均未给出目标 `0` 的直接证明 |

当时默认 `proveHint` 没有产出可回放证书。已修复的 `[D]` 蕴含与计数组合能推出条件关系或派生计数，但仍不能把“目标的所有未知正交搭档候选都被封住”收束成目标为空，因而定位到下面这一条通用搭档覆盖原子。父代理接入默认 registry 后，同一精确输入调用 `P.proveHint(input)` 已返回包含 `source → source → remainder → bool.domino-partner-cover-safe` 的四步直接证明，默认 `verifyProof` 返回 `ok:true, errors:[]`。

## 已尝试的五个本质不同方向

1. **默认与统一搜索直接找现成组合。** 默认 `proveHint` 超预算；`atomicOnly` 和放大预算的统一队列都找不到目标结论。统一层确实能生成 `source(线索7) → source(线索19) → remainder(蓝区恰一雷)`，但之后没有算子把派生计数事实和 `[D]` 连接起来，队列只能继续在假设分支或无关分支耗尽预算。

2. **调用现有 v1 多米诺规则和目标定向入口。** 根状态下 `capacityCandidates`、`clueCapCandidates`、`partnerCapCandidates` 全为 0；`localRules.next(facts,false)` 为 `null`。`proveDominoQuotaOverflowGoal`、`proveDominoSharedPartnerGoal`、`proveDominoPathShieldGoal`、`proveDominoRunTwoSealGoal`、`proveDominoPartnerCapChainGoal` 全返回 `null`。根状态没有可作起点的未配对已知雷，旧 `domino-partner-cover-cap` 也只能从普通线索直接找覆盖，看不到派生计数事实。

3. **只用已有计数算子与蕴含算子。** 从蓝区恰一雷，使用 `bool.count-implication` 或 `bool.anchored-cover` 可以得到“蓝区任意两格不能同时为雷”，以及 `0` 为雷时 `1、6` 分别为空的蕴含。可是这些结论只约束“`0` 为雷时会怎样”，现有蕴含收束器没有一条规则能把“`0` 的每个搭档候选都随它为雷而清空”直接提升为“`0` 为空”。根状态的 `bool.domino-partner-implication` 候选数为 0，因为它只从已知雷的块外阻挡关系寻找唯一搭档，不读取计数事实。

4. **复用旧唯一搭档、共享搭档、路径护盾或局部块算子。** 这些算子分别要求已知源雷、未配对固定雷覆盖、封闭路径或特定几何入口；它们都不消费“蓝区恰一雷”这个由两条线索合成的中间事实。把 `0` 强行送入旧的固定块或路径生成器，要么要求不存在的外部格，要么根本无法从派生 `bound` 构造前提。

5. **只加生成器，不统一注册表与检查服务。** 在临时注册表中添加通用生成器后，搜索能看到多个候选并产出正确的 `bool.domino-partner-cover-safe` 步骤；若 `Cases.generateProof` 的提交检查仍使用默认 inspector，候选会在提交时被拒绝，最终状态仍是 `open`。把同一个自定义 registry 同时交给 `registry`、`inspectOperator`、`generateOperators`、`createConflictHandle` 和回放句柄后，搜索才真正返回 `proved`。这定位到缺口由“新原子及其一致接线”共同构成，而非排序或预算。

## 已实现的独立纯模块

新模块为 `hint-tool/proof_domino_partner_cover.js`，只导入 `engine.js`，使用引擎的正交邻接几何；不读 `ctx.clues`、盘面数字、总雷数或其他数字线索。模块导出 `bool.domino-partner-cover-safe` 的 `check` 与 `generate`，不包含样例坐标、关卡号或固定格数分支。

### 数学接受条件

- `ctx.domino === true`；目标是未知格；目标的四邻中没有已知雷，且至少有一个未知正交邻格（没有未知邻格的孤立目标由既有无搭档规则处理）；
- 步骤无子节点，只推出一个 `bool` 结论 `{ cell: T, val: 0 }`；
- 每个被引用的前提回查当前 scope 中真实存在且已校验的 `bound` 或 `prop(count)` 事实，计数形式为 `exact` 或 `max`；
- 扣除该事实内状态为雷的格后，剩余雷数在 `0..1`；
- 对目标的每个未知正交邻格 `p`，至少有一条被引用的计数事实同时包含 `T` 与 `p`；
- 检查器从当前状态独立重算四邻、已知雷、余量、实际事实引用和覆盖关系，不信任调用方自报的解析副本；
- 单项前提的格数、前提条数、目标数和未知邻格数都无固定上限；
- `reads` 只汇报邻格与前提中已经已知的空格或雷格，不把未知格写成已知事实。

### 生成与检查

生成器只扫描当前 `snap.facts` 中同 scope 的有效计数事实。它依次检查当前所有未知目标，对每个未知正交邻格 `p` 选一条同时含 `T、p` 且余量至多为一的真实来源，再按事实引用去重；搜索目标排序只把当前目标提前，其他未定目标仍会遍历。检查器独立按步骤中的引用找到当前状态里的真实事实，重算同一覆盖条件，不调用生成结果充当证明。

## 独立图卡视图与父代理接口

新文件 `hint-tool/proof_domino_partner_cover_view.js` 只依赖引擎正交几何、`proof_core`、公共 `proof_view` 与独立原子检查器，不读取共享代数视图，也不直接读取原始数字线索。

`inspect(proof, entry)` 对真实重放入口独立复核：

- 证明是已校验的 v2 `[D]` 证明，`entry.before`、`entry.after` 与盘面初始已知格一致；
- 步骤无参数、无子节点，恰推出一个 `bool` 结论 `{cell, val: 0}`；
- `step.premises`、`entry.refs`、`entry.premises[i].ref` 一致，且每条 `fact`/`prop` 是当前 scope 的 `exact` 或 `max` 计数；
- 扣除 `before` 中已知雷后余量为 `0..1`，目标的每个未知正交邻格都与目标同处至少一条前提；
- `entry.facts` 与当前 claim 一致，`entry.reads` 与独立重算一致，目标在 `after` 中恰变为空；
- 最后用同一真实 `entry.step`、已解析前提与重建事实再做一次 `PartnerCover.check`，覆盖关系或任一解析副本不符都会抛错。

核心可用接口为：

- `handles(op)` 与 `OP`：识别 `bool.domino-partner-cover-safe`；
- `inspect(proof, entry)`：返回独立核验后的分析对象，含 `target`、`orth`、`partners`、`sources`、`reads`、`before`、`after`；
- `card(proof, entry, {number, writer, reference})`：通过公共 `View.createProofWriter` 生成单张卡；
- `render(proof, traceOrEntry, options)`、`renderStep`、`renderTrace`、`html`、`text`：按统一 trace 形状批量或单步渲染。

`options.reference(ref)` 由父代理传入，用于把实际前提引用映射到此前已生成的结论按钮或文字；未传时只写“前面的结论”，不会把任何编号写死在视图中。父代理接入 `proof_algebra_view.js` 时，可在构造 descriptor 卡片处先判断 `PartnerCoverView.handles(colorEntry.step.op)`，再调用 `PartnerCoverView.card(proof, colorEntry, {number: descriptor.number, writer, reference: ref => reference(ref, descriptor)})`，并沿用其 `card` 作为最终卡面。

## 原盘与推广盘自动验收

两个样例都把生产 `Cases.generateProof` 与同一 runtime 连在一起，不手填步骤，也不替搜索器挑选前提；默认 registry 已含新算子时直接使用默认 registry。公共 `verifyProof` 均返回 `ok:true, errors:[]`，无目标假设、无分支，并通过新视图与公共 writer 检查卡面。

原盘样例 `hint-tool/pattern_cases/d6-7778-r10.js` 自动得到四步：

```text
source   {0,1,2,6,8,12,13,14} 恰有 3 雷   由线索 7
source   {12,13,14}            恰有 2 雷   由线索 19
remainder {0,1,2,6,8}          恰有 1 雷
bool.domino-partner-cover-safe  0 为空      唯一前提为 {0,1,2,6,8} 恰有 1 雷
```

新原子实际只收到当前状态中的一个前提引用 `{kind:"bound",scope:"root",id:3}`，结论为 `{cell:0,val:0}`。移除 `[D]` 或删除该前提后，同一检查器均拒绝。视图的 `reference` 回调实际只收到这一条前置引用；卡面字母为 `A=0、B=1、C=6`，蓝区 `{0,1,2,6,8}` 着色，正文直接以“每颗雷必须有搭档，这些格都不能与A配成雷对，所以A为空”收束。

推广样例为 `hint-tool/pattern_cases/d-domino-partner-cover-promoted.js`，只使用以下盘面、两条授权线索与 `[D]`，不提供总雷数：

```text
1..?
...?
..1?
????
```

目标为 `cell 5`，结论为空；授权线索是 `cell 0 = 1` 与 `cell 10 = 1`。搜索自动得到三步：

```text
source  {1,4,5} 恰有 1 雷   由线索 0
source  {5,6,9} 恰有 1 雷   由线索 10
bool.domino-partner-cover-safe  5 为空
```

新原子恰好引用两条来源，四个未知正交邻格 `1、4、6、9` 分别由这两条事实覆盖；删除 `[D]`、删除任一条前提，检查器都会拒绝。视图卡中目标与四邻依次使用 `A、B、C、D、E` 单格字母，两条来源组分别着色，`reference` 回调收到实际引用 `id:1` 与 `id:2`。删除任一线索也确实不再足以证明：

- 只保留线索 `0 = 1` 时，雷位 `{5,6}` 是满足 `[D]` 且令目标 `5` 为雷的有效模型；
- 只保留线索 `10 = 1` 时，雷位 `{1,5}` 是满足 `[D]` 且令目标 `5` 为雷的有效模型；
- 两条线索同时保留时，枚举其余 7 个未知格的 `2^7` 种取值，没有任何令 `5` 为雷且满足 `[D]` 的模型。

推广盘把角上两邻格改成内部四邻格，把单条覆盖来源改成必须合用两条来源；搜索与校验都按当前盘面动态处理，没有固定原盘的邻格数、格组大小或来源条数。

## 标准验收结果与剩余父代理接线

父代理已把 `PartnerCover.operators` 接入默认 registry。当前公开数学入口与标准样例结果如下：

```text
$ node hint-tool/check_pattern.js d6-7778-r10 d-domino-partner-cover-promoted
PASS d6-7778-r10 · source → source → remainder → bool.domino-partner-cover-safe；关键前提移除后拒绝 bool.domino-partner-cover-safe
PASS d-domino-partner-cover-promoted · source → source → bool.domino-partner-cover-safe；关键前提移除后拒绝 bool.domino-partner-cover-safe
```

原盘 `P.proveHint(input)` 也已返回四步直接证明，默认 `verifyProof` 通过。两个样例另已核对：移除 `[D]` 和逐条删除关键计数前提均被拒绝；不读总雷数或其他数字线索；单格字母、组色、前置结论 `reference` 回调、结论式标题和朴实直证正文均符合要求。

本项仍未修改共享文件。父代理剩余要做的只是把 `hint-tool/proof_domino_partner_cover_view.js` 接入默认 `proof_algebra_view.js` 的图卡描述器，并把 `reference: ref => reference(ref, descriptor)` 传入，使默认全流程 HTML/文本渲染调用本视图；算子数学、默认 registry、取证、回放和标准样例都已可验收。

**父代理验收更新：** 父代理已完成默认图卡接入，传入真实前置结论引用；原盘默认四个证书步骤合成两张卡，公共重放、原例/推广例和实际浏览器视觉均通过。
