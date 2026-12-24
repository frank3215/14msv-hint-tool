# M5-11976 round0：单格权重容量与展示缺口

## 已实现与验收

已在当前 worktree 完成展示和审计适配。当前实际写范围为
`hint-tool/proof_render.js`、`hint-tool/proof_algebra_view.js`、
`hint-tool/scan_proof_audit.js`、`hint-tool/pattern_cases/m5-weighted-capacity-readable.js`
及本报告，尚未提交。下面的基线研究记录描述的是实施前的输出。

共用只读识别函数 `inspectWeightedCapacity` 放在已被浏览器加载的
`proof_algebra_view.js` 中，渲染器与审计直接复用，不新增文件或浏览器脚本依赖。
它只接收 `weighted-count / weighted-balance` 的单线索、无 `minus`、空 `subtract`
步骤，以及既有 `weighted-clue-unit` 的单格步骤。对每个声明结论，都从同一份当前
`before` 重算线索邻格、已知雷的点数、未知格总容量及该格以外的容量。不会先应用同一步
的其他结论。一个声明结论未满足容量比较时，整张卡恢复原展示，审计恢复原拒绝。
`weighted-count` 的格组还必须与声明结论完全一致，且计数值与各结论的点数一致。

本次没有修改数学 checker。形式证明仍由 `P.proveHint` 搜索、`P.verifyProof` 重放。
展示识别只接受两种已经逐格核实的情况，即目标格权重超过未知邻格余量，或其余未知格
即使全是雷仍不足以满足余量。只读识别在展示前重新检查局部计数可满足；使用奇偶性
作为结论理由、非空 `subtract`、两线索作差和没有定格声明的中间计数都不会命中。

`weightedCapacityCard` 用公共 `createProofWriter` 生成图卡，标题逐格写出明确结论。
HTML 与纯文本共用标题、正文、引用线索、盘面时序及结论，容量卡不再展示逐格等式。
原盘实际输出为以下内容，A 是目标格，B 是另一染色邻格。

```text
第 1 步：绿框 A为空，B为空。
线索 ①（读数 1）的未知邻格合计只能计 1 点。
染色格绿框 A、B的雷每颗计 2 点，剩余额度最多 1 点，不能承载一颗染色雷。
因此蓝区全为空。
```

带旗样例的第一句改为以下内容，其余仍是染色格容量与剩余额度的直接比较。

```text
线索 ①（读数 2）看到的已知雷C已占 1 点，未知邻格还需 1 点。
```

雷方向样例逐格比较其余邻格容量，实际正文包括以下内容。

```text
第 1 步：绿框 A有雷，B有雷。
线索 ①（读数 4）的未知邻格合计只能计 4 点。
除绿框 A外，其余未知邻格C、B即使全是雷，也至多计 3 点，
仍不够线索所需的 4 点。因此绿框 A有雷。
除B外，其余未知邻格C、绿框 A即使全是雷，也至多计 3 点，
仍不够线索所需的 4 点。因此B有雷。
```

审计只有在公共重放和最小证据边界通过、实际目标依赖链上的步骤命中共用容量识别、
正文也无算式或反设时，才允许该步作为简单候选。三个样例都得到
`classification:'verified-simple-candidate'`、`needsHumanReview:true`，
并保留 `formal-verified`、`evidence-boundary-verified`、`weighted-capacity-direct` 和
`human-review-required`。这表示仍待人工审核，不是最终人工通过。

专项验收用一条命令完成。

```bash
node hint-tool/check_pattern.js m5-weighted-capacity-readable
```

实际结果为 `PASS m5-weighted-capacity-readable · weighted-balance · 80 ms`。
同一个样例命令中，原盘、带旗改变余量的盘和雷方向盘都由同一个生产 `P.proveHint`
入口自行找到证书，再独立调用 `P.verifyProof`。去掉带旗例中的旗，目标不再可证，
确认旗子参与了条件。每个命中证书的 HTML 与文本均捕获到同一公共 writer 图卡，
标题、正文、引用对象和 after 盘面一致。既有 `weighted-clue-unit` 的原盘备选也复用了
同一容量卡。

同一命令还验证了未命中结构的审计边界。两线索作差、读取先前计数的非空 `subtract`
以及仅靠奇偶性定格的单线索证书，都保留原展示和 `arithmetic` 拒绝、
`definite-reject`、`selection-unmet-mismatch`，没有增加
`weighted-capacity-direct`。所有 `weighted-*` 算子的原分类表保持原样。
尚未进行浏览器人工审核，也没有提交。

## 基线研究记录

研究对象是
`/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/01b340594de2e37c.json`。
盘面为 5×5、`[M]` 多雷规则，证据只有线索 `cell=5` 读数为 `1`，默认目标为
`cell=1` 安全。以下记录只研究该提示，结论不外推到全量关卡。

结论是**文案与审计分类缺口**。现有权重证书已经完成形式证明，盘面不需要新的数学算子；
真正缺的是把“单格容量已经超过线索读数”直接写成正向容量比较，并让审计按这一步实际
使用的容量关系判断，而不是按 `weighted-*` 算子名一律拒绝。案例 JSON 中的
`mathematicalGap: true` 来自扫描器的兜底标签，不是本盘的数学事实。

## 盘面事实

`[M]` 中，行列坐标和 `(r+c)` 为奇数的格是染色格，有雷时在线索中计 2 点，其余格计
1 点，见 `hint-tool/engine.js:402`。坐标为 0-based，括号内给出网页证明使用的 1-based
坐标。

```text
.....
1....
.....
.....
.....
```

线索 `cell=5`（`(2,1)`）的五个未知邻格如下：

| cell | 0-based | 1-based | 权重 |
|---:|:---:|:---:|---:|
| 0 | `(0,0)` | `(1,1)` | 1 |
| 1（目标） | `(0,1)` | `(1,2)` | 2 |
| 6 | `(1,1)` | `(2,2)` | 1 |
| 10 | `(2,0)` | `(3,1)` | 1 |
| 11 | `(2,1)` | `(3,2)` | 2 |

证据只允许这条线索的读数 `1`。染色邻格 `cell=1`、`cell=11` 中任意一格若有雷，就会单独
占用 2 点计数，已经超过线索允许的 1 点。因此两格都必为空，目标 `cell=1` 安全。
这是单格容量与线索余量的直接比较，不需要列等式。

可复用的通用性质是：

> 对可满足的 `[M]` 线索，扣除已知旗的贡献后，设剩余未知邻格还需承担 `d` 点，目标格
> 权重为 `w`，其余未知邻格的总容量为 `C`。若 `d < w`，目标格不能有雷，故安全；
> 若 `d > C`，其他未知邻格即使全有雷也不够，目标格必为雷。

这里的格数和旗数都可变。`d` 由盘面当前旗子重新计算，因此插旗可以改变结论。权重只有
1 和 2，`weightedInfo` 已经把“剩余读数、普通未知格数、染色未知格数、是否可行”放在同一
结构中，见 `hint-tool/proof_core.js:1378`。奇偶性仍由现有 `weighted-parity` 处理；上面的
性质只承担容量比较，不成为新算子。

## 实际备选、现有算子与渲染路径

按扫描器实际调用方式运行
`scan_worker.runRound({N:5, rows, total:10, options:{multi:true}})`，结果为：

- 列表 `#1` 是 `target={cell:1, value:0}`，证据为 `[{kind:'clue', cell:5, value:1}]`；
- 候选证明总数 1，形式回放通过数 1，方法是“加权计数”；
- 唯一候选的一步证书是
  `weighted-count / weighted-balance`，`count={cells:[1,11], value:0}`，
  结论为 `cell=1,11` 都安全；
- 带 `alternatives:true` 和扫描出厂偏好调用 `P.proveHint` 时，仍只有这一个候选，
  `alternatives=[]`。

在同样输入上去掉“避免反证”偏好后，才额外出现一个“反证”备选；它假设目标有雷并触发
`weighted-clue-conflict`，审计归类为 `structural-refutation/cases`。这不是可采用的备选。

现有相关算子如下：

| 入口 | 结果 | 说明 |
|---|---|---|
| `Weighted.prove`（`weighted-count / weighted-balance`） | 找到并回放通过 | 当前生产默认；一步推出 `cell=1,11` 全空 |
| `proof_rules.js` 的 `weighted-clue-unit` | 原盘一步命中并回放通过 | 本地规则；其校验器在 `proof_rules.js:4347`，代码上支持安全与雷两个方向 |
| `Weighted.proveParity` | 返回 `null` | 现有奇偶证明只接受权重 1 的目标，本盘目标权重为 2 |
| `Linear.proveWeightedQuota` | 返回 `null` | 单条线索不存在所需的跨组配额关系 |
| `Linear.proveClueCombination(..., 2)` | 返回 `null` | 没有第二条线索可组合 |
| 统一 v2 原子搜索 `atomicOnly:true` | 本次预算内返回 open | 现有本地 `weighted-clue-unit` 未由这条 v2 入口生成 |

渲染方面，当前 HTML 主卡已经出现一句接近目标的正向解释：

> 线索①（1）：蓝区与紫区合计 1。
> 紫区至多计 1，有雷就计 2，所以紫区必全为空。

但同一个证明的纯文本 `P.renderProofText` 和折叠详情仍会展开为
`(1,1) + (2,2) + (3,1) + 2 × ((1,2) + (3,2)) = 1`，审计读到的正是这份长式。
现有 `weighted-count` 渲染器只对原盘这种 `limitIsOne` 安全特例给出正向容量句，
见 `hint-tool/proof_algebra_view.js:1713`、`:1868`；目标为雷的容量方向仍只展示“合计等于
读数”，没有说清“其余格全放满也不够”。

另一条现成的 `weighted-clue-unit` 路径也不算可用的直接证法：它在
`hint-tool/proof_render.js:1964`、`:2768` 渲染成“若 A 为雷，已有权重 2，还需 -1……”，
是反设语气，而且把容量比较写成了负数余量。目标为雷时还会出现
“若 (1,1) 为雷……剩余未知邻格均为染色格，只能凑出偶数”，同样不是正向容量结论。

## 数学与验收为何被分开

原盘的正式检查全部通过：

- `P.verifyProof` 返回 `ok:true`；
- 审计给出 `formal-verified`、`evidence-boundary-verified`、`certificate-v1`、
  `mode-direct`；
- 证书只引用证据线索 `cell=5=1` 和盘面事实，没有使用总雷数或其他数字线索。

自动审计随后仍拒绝，原因有三层：

1. `hint-tool/scan_proof_audit.js:67` 把 `weighted-count` 等全部列入
   `ARITHMETIC_OPERATORS`，`:715` 再按 `weighted-` 前缀一律归为算术，不检查这一步是否
   只是单格容量比较。
2. `P.renderProofText` 输出逐格加权等式，触发 `arithmetic-text`。
3. `proof_search.js` 的 `argumentCost` 没有把 v1 的 `weighted-count` 标成算术，证书里的
   `selection.unmet` 是空数组；审计却追加 `avoidArithmetic`，产生
   `selection-unmet-mismatch`。

扫描器只有在审计显式给出 `gapCategory:'presentation'` 时才把问题记为展示缺口，
见 `hint-tool/scan_simple_direct.js:1714`。当前算术分支没有这个字段，因此主问题为
`audit`，最终写成了 `mathematicalGap:true`。

在基线副本的 `/tmp` 实验中，只把 `P.renderProofText` 临时替换为正向容量说明，结果
`arithmetic-text` 消失了，但仍有 `arithmetic-operator:weighted-balance`、
`selection-unmet-mismatch` 和 `definite-reject`，分类仍是 `arithmetic`。所以仅改卡面
文字还不足以让现有自动入口接受；还必须让审计按实际关系判断容量步骤。

## 最小通用展示适配与现有生产入口

不需要新增算子。最小适配应放在现有加权步骤的展示层，并让审计复用同一个关系判断：

1. 输入沿用现有 `weightedInfo` / `Weighted.inspect` 已经算出的剩余读数和未知格颜色。
   已知旗从当前盘面扣除；不额外引入全盘约束。
2. 对“一条线索、没有作差或组合、直接确定一格”的情况，先检查两个容量分支：

   - `d < w`：标题直接写结论，例如“染色邻格全为空”；正文写
     “线索只允许这点计数，而染色格有雷就要计 2 点，已经容不下，所以这些染色邻格都为空”。
   - `d > C`：标题直接写“目标格是雷”；正文写
     “除目标格外，其余未知邻格即使都按有雷计算也不够线索所报的余量，所以这一格必有雷”。
   - 只有确实由奇偶性决定时，才引用现有 `weighted-parity`。不能像当前某条捷径那样，
     在还需要容量上限时只写“由奇偶性”。

3. 这两种说明比较的是眼前的线索余量、染色格容量和其余未知邻格的最大贡献，没有先列
   一串等式再把等式翻译成中文。带旗例子也沿用同一句法，只说明旗已经占去一部分读数，
   不写 `2 - 1 = 1`。
4. 主卡和 `P.renderProofText` 都应采用这段正向说明；详细等式不能再被纯文本审计当作
   人类主证明。
5. 审计只在证明体确实属于上述单线索容量比较时，把该步视为简单直接；多线索加权等式、
   作差和多步传播仍应保留算术拒绝。这样不会借本案例放宽整个 `weighted-*` 家族。

现有生产入口可以直接复用：

- 公开入口是 `hint-tool/prover.js` 的 `proveHint`；
- 当前默认路径是 `hint-tool/proof_search.js:337` 的 `weighted` 战术进入
  `hint-tool/weighted_counts.js:308` 的 `Weighted.prove`，返回上述一步
  `weighted-count / weighted-balance`；
- 现有原子规则是 `hint-tool/proof_rules.js:2741` 的 `weighted-clue-unit`，公共校验在
  `:4347`。若后续选择这条本地规则，只需把它的反设文案换成同样两个正向容量分支，
  无需新增数学算子或按坐标匹配。

## 原盘与推广样例：同一入口的实际检验

下列三盘都由同一个 `P.proveHint(input, {alternatives:true, preferences:{...扫描出厂偏好}})`
自行搜索，并由 `P.verifyProof` 独立回放。三盘都只把线索 `cell=5` 放进 `evidence`。

### 1. 原盘：单格容量超过读数，目标安全

```text
.....
1....
.....
.....
.....
```

- 输入：`target={cell:1,value:0}`，`evidence=[{kind:'clue',cell:5,value:1}]`。
- 形式结果：`ok:true`，方法“加权计数”，一步
  `weighted-count / weighted-balance`，`count={cells:[1,11],value:0}`，结论为两格安全；
  `P.verifyProof` 通过，证据边界通过，无其他备选。
- 人类说明：线索只报 1 点，染色邻格有雷就要占 2 点，容不下染色雷；目标格和另一个
  染色邻格都安全。
- 当前验收：审计仍因 `weighted-balance` 和逐格长式归为 `arithmetic`。

### 2. 容量反方向：其余未知邻格不够凑数，目标为雷

```text
.....
4?...
?....
.....
.....
```

- 输入：`target={cell:1,value:1}`，`evidence=[{kind:'clue',cell:5,value:4}]`。
- 线索的未知邻格是普通格 `cell=0`、染色目标 `cell=1`、染色格 `cell=11`；
  `cell=6,10` 是已知安全格。除目标格外，其余未知邻格即使全部有雷也不够线索读数，
  所以目标必为雷。
- 形式结果：`ok:true`，一步 `weighted-count / weighted-balance`，
  `count={cells:[1,11],value:4}`，结论为 `cell=1,11` 都为雷；`P.verifyProof` 和证据
  边界均通过，`alternatives=[]`。
- 当前验收：该步没有长式，仍因 `weighted-count` 的算子名被审计归为 `arithmetic`；
  主卡只写“线索①（4）：蓝区 与 紫区 合计 4，由奇偶性，紫区必全为雷”，把主要理由
  说成奇偶性，没有说明其余格容量不足。

### 3. 带旗改变条件：普通旗占去一部分读数，目标变为安全

```text
F....
2....
.....
.....
.....
```

- 输入：`target={cell:1,value:0}`，`evidence=[{kind:'clue',cell:5,value:2}]`。
- `cell=0` 是权重 1 的已知旗，已经占去线索的一部分；未知邻格只剩 1 点额度，仍容不下
  任一权重 2 的染色雷，所以目标 `cell=1` 和 `cell=11` 都安全。
- 形式结果：`ok:true`，一步 `weighted-count / weighted-balance`，
  `count={cells:[1,11],value:0}`，`P.verifyProof` 和证据边界均通过。
- 实际对照：把同一盘面的旗去掉，只保留线索 `cell=5=2` 时，`P.proveHint` 返回
  “证据无法推出该结论：存在反例盘面”。这确认旗子确实改变了条件，不是摆设。

## 已检验但不可行的方向

1. **只用奇偶性**：`Weighted.proveParity` 返回 `null`。现有奇偶证明要求目标权重为 1，
   本盘目标权重为 2。
2. **加权配额链**：`Linear.proveWeightedQuota` 返回 `null`。原盘只有一条线索，没有可供
   配额投影的另一组关系。
3. **多条线索组合**：`Linear.proveClueCombination(...,2)` 返回 `null`。只允许一条证据
   时不能生造第二条线索。
4. **统一 v2 原子搜索**：`proveHint(...,{atomicOnly:true})` 返回
   “统一算子搜索在本次预算内未找到完整证明”。现有本地一步规则没有接到这条 v2 入口。
5. **反证入口**：强制反证能找到证书，但它是 `assume cell=1=1` 后触发
   `weighted-clue-conflict`，审计为 `structural-refutation/cases`、`mode-refutation`，
   不符合直接证明要求。
6. **忽略 `[M]` 权重**：去掉 `multi` 后同一盘面没有证明，返回“存在反例盘面”。黑白权重
   正是原盘结论成立的条件。
7. **直接启用现有 `weighted-clue-unit` 文案**：该规则的形式校验能通过，但现有渲染把结论
   写成“若目标为雷……还需 -1”，仍是反设和负数余量；审计也仍按算术拒绝，不能直接上线。
8. **只改证明文字**：在基线副本中临时替换 `P.renderProofText` 为正向容量说明后，
   `arithmetic-text` 消失，但 `arithmetic-operator:weighted-balance` 和
   `selection-unmet-mismatch` 仍在，仍为 `definite-reject`。因此必须同时调整容量关系的
   审计判断，才能让现有自动入口接受。
9. **新增按棋盘颜色或固定邻域形状命名的算子**：现有 `weightedInfo`、`weighted-clue-unit`
   和 `weighted-balance` 已能校验这条关系；新增形状算子既无数学必要，也会重复现有能力。

## 最终判断

原盘的最小性质是 `[M]` 下的单格容量与线索余量比较：权重 2 的单格容量已经超过读数 1，
所以该格安全；对偶的“其余未知格总容量不足，所以目标必为雷”和“旗子减少剩余读数后，
染色格容量超过余量”也已由同一生产入口找到并回放通过。

现有数学与证书足够，无需新增算子。要解决该案例，只需在现有加权渲染与审计中识别这一
族单线索容量步骤：正向写出容量比较，保留多线索加权联立与作差的原有限制。
