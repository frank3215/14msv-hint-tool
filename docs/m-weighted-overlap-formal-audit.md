# M5 `weighted-overlap` 17 条形式失败审计

审查基准为提交 `5fd42c88b28f0bc3e710a14c783306db49e7efe3`。输入记录位于
`/home/cgf/文档/GitHub/14msv-proof-scan-data/m5-formal-errors-5fd42c8.json`，
其中共有 17 条 `input / proof / errors`。本次没有重跑全量扫描，没有改共享生产代码，
没有提交，也没有使用浏览器。

审查期间工作树的 `HEAD` 被外部推进到 `2a00182295069055e61577feaa33ea98ddbb1ad4`。
本文所有源码行号和失败行为都固定按前述 `5fd42c8` 基准记录，本次未创建该提交。

审查使用一个只读探针：

```bash
node hint-tool/pattern_cases/m5-weighted-overlap-audit.js
```

探针直接读原始 JSON，按盘面字符、八邻和 `[M]` 权重独立枚举两条线索的局部可行赋值，
不调用 `weighted_counts.js` 的 `overlapInfo / overlapDeduction / project` 来推出数学结论。
它另外调用生产 `Weighted.inspectOverlap` 和 `Weighted.prove` 对照重算结果。
探针退出码为 0，结果如下：

- 17 条全部声明了正确的结论。
- 17 条都满足：只使用 `input.evidence` 的两条线索和盘面已知事实，目标已被唯一确定。
- 17 条都满足：单独删除两条证据中的任一条后，剩下的线索都不能在局部定出目标。
- 11 条为 `domain-intersection`，6 条为 `bound-transfer`。
- 17 条都能由当前 `Weighted.prove` 从最小证据重新找到，且得到的 `root` 与记录逐项相等。
- 原始 `Weighted.inspectOverlap` 对 17 条都能重算出原结论，但它本身不检查声明的结论，
  也不检查 `[M]` 读法开关。必须经过下面的接线和结论比对，不能只允许一个 `kind`。

## 结论摘要

这 17 条不是伪造结论，也不是利用了未授权数字。它们的数学推导成立，现有 reader 的
每句事实也都与盘面一致。17 条失败的唯一直接原因是形式校验入口没有 v1
`weighted-overlap` effect 分支。

目前不能把整个 `weighted-overlap` 或 `domain-intersection` 直接判为“简单直接证法”。
现有卡面仍写出加权等式、减法和允许值集合。11 条 `domain-intersection` 在本批 M5
盘面上恰好都很小，共有区只有两格，每侧允许值至多两个，因此可以为这些实例另写普通语言
的直接卡。但通用 `domain-intersection` 只是对两条线索的加权取值域求交，算子本身不保证
取值域足够小，也不保证卡面已经解释每个允许值为什么出现。不能按算子名把该一般范式加入
简单白名单。

建议把两件事分开处理：

1. 若目标是消除形式误报，增加一个显式 v1 `weighted-overlap` 校验分支，检查 `[M]` 读法、
   重新计算 effect，并逐格比对声明结论。
2. 若目标是“简单直接”审核，继续保留该算子的算术或未审状态。只有另加一个检查局部结构
   是否足够小、是否能直接讲清的展示识别器，才可考虑把这 11 条转为人工审阅候选。

## 真实公开证书入口与根因

公开入口是 `hint-tool/prover.js` 导出的 `HintProver.verifyProof`，它直接引用
`proof_certificate.js` 的 `verifyProof`。浏览器和 Node 走同一条路：

```text
HintProver.verifyProof
→ proof_certificate.verifyProof
→ replayNodeAt / verifySteps
→ createRuntime 中的 inspectOperator
→ proof_operators.inspectOperator
→ createInspector 返回的检查器
→ proof_operators.inspectMath
```

搜索入口同样是公开的 `HintProver.proveHint`：

```text
proveHint
→ searchProof
→ tryTactic('weighted')
→ Weighted.prove
→ Weighted.proveOverlap
→ searchProof.certify
→ HintProver.verifyProof
```

具体函数位置如下：

- `proof_search.js:389` 在 `[M]` 且非 `[L]` 时调用 `Weighted.prove`。
- `weighted_counts.js:369-371` 在 `Weighted.prove` 第一轮没有普通计数证书时调用
  `proveOverlap`。
- `weighted_counts.js:252-278` 的 `proveOverlap` 生成单步
  `{ kind: 'weighted-overlap', rule: { type, source, clue, method, region }, conclusions }`。
  它优先返回 `bound-transfer`，否则返回第一个 `domain-intersection`。
- `proof_search.js:1369-1384` 的 `certify` 根据节点是否有 `finish` 选择版本。
  `Weighted.proveOverlap` 只返回 `{ assume: null, direct: true, steps }`，没有 `finish`，
  所以生成的是 v1 证书。
- `proof_certificate.js:537-589` 的 `verifyProof` 调用 `replayNodeAt`，后者在
  `proof_certificate.js:752` 调用 `inspectOperator`。
- `proof_operators.js:438-440` 的 `createInspector` 对非 `kind: 'operator'` 的 step
  直接调用 `inspectMath`。
- `proof_operators.js:306-315` 的 `families` 只有 `weighted-count`、`weighted-parity`、
  `linear-bound`、`mine-fact`，没有 `weighted-overlap`。
- `proof_operators.js:343-399` 的 `inspectMath` 最终只接受 `families`、`bound` 或
  `derive`。`weighted-overlap` 走到 `proof_operators.js:390-392` 的版本与 `derive`
  检查时返回 `null`。
- `proof_certificate.js:753-759` 收到空 effect，因 `factTypes` 也没有该 kind，
  报出通用错误“推导、结论或引用不成立”。

这也解释了为什么自定义 `Certificate.createRuntime(registry)` 不能解决它。
`proof_operators.js:438-440` 的 registry 路由只处理 `step.kind === 'operator'`，
而旧加权证书是 v1 `weighted-overlap`，始终进入 `inspectMath`。

不能只把 `'weighted-overlap'` 塞进 `families`。`inspectLegacyFamily` 要求一个可持久化的
`family.field`、递增的 `step.id`，并要求把 `step[family.field]` 写成新 fact。真实的
`weighted-overlap` step 只有 `rule` 和 `conclusions`，没有 `id` 或事实字段，其结论是
一次性的格子赋值，不应该伪造为新的持久 fact。

## 独立数学验证

### 权重与局部约束

在 `[M]` 中，格子在奇色位 `(r+c)%2===1` 时每颗雷贡献 2 点，其余格贡献 1 点。
对一条合法证据线索，先扣除邻格中已知旗的点数，余下的未知格变量为 0 或 1。
两条线索各自的未知邻格分成：

- `shared`：两条线索都看到的未知格。
- `from`：只有来源线索看到的未知格。
- `rest`：只有另一条线索看到的未知格。

由于未知格只有 0、1 两种状态，一个格组能取到的带权总和只有两类：

- 若组内至少有一个权重 1 的格，则可取 `0..cap` 的全部整数。
- 若组内全是权重 2 的格，则只能取 `0..cap` 的偶数。

因此 `project` 求出的单个共享和取值域在数学上是精确的。两条线索相加时，
`from` 和 `rest` 互不共享变量，所以 `shared` 的联合可行值就是两个取值域的交集。

### 一个代表例

取第 0 条：

```text
记录：normal:M:5x5/[M][@c]5x5-10-12885@r10
盘面：
  .1?..
  2.443
  F3...
  35...
  2F...
目标：cell 6 = (1,1)，结论为雷
证据：cell 7 = (1,2)，读数 4；cell 9 = (1,4)，读数 3
证书：domain-intersection，source=9，clue=7，region=rest
结论：cell 6、12 全为雷
```

只用这两条证据和盘面事实。两条线索的未知格为：

```text
共享格 shared = [3, 13]
来源独有 from = [4, 14]
另一条独有 rest = [6, 12]
```

格 3、13 的 `(r+c)` 为奇数，权重都是 2。格 4、14、6、12 的权重都是 1。
两条线索都没有相邻已知旗，所以所需点数就是读数。

对线索 9，读数 3。来源独有格 4、14 最多贡献 2 点。共享格 3、13 只能贡献
偶数点。共享格若为 0 点，独有格至多 2 点，凑不出 3。共享格若为 4 点，已经超过 3。
所以共享格只能贡献 2 点。

对线索 7，读数 4。共享格能贡献 0、2 或 4 点。共享格为 0 时，独有格 6、12
至多贡献 2 点，凑不出 4，所以共享格只可能是 2 或 4 点。

两条线索共同允许的共享区点数只有 2。线索 7 还需要 `4 - 2 = 2` 点，而它的独有格
正好是权重都为 1 的格 6、12。因此两格都必须是雷。目标格 6 为雷，结论正确。
探针按实际未知格逐一枚举，也得到同样结果。

### 17 条逐项结果

表中“共享域”是探针独立枚举的小组取值。`bound-transfer` 的结论同时按下面的下界链独立
核对：`lower = source.need - capacity(from)`，再按 `rest` 的权重奇偶求 `restMax`，
最后验证 `sharedMin = clue.need - restMax = capacity(shared)`。

| # | 记录尾段 | 目标 | 证据 | 方式/区域 | 独立核对 | 声明结论 |
|---:|---|---|---|---|---|---|
| 0 | `12885@r10` | `6=1` | `7=4,9=3` | domain/rest | `S={2}`，`C={2,4}`，交 `{2}`，唯一区需 2 | `6=1,12=1` |
| 1 | `7610@r8` | `16=0` | `12=3,17=4` | domain/shared | `S={0,2}`，`C={0,1}`，交 `{0}` | `16=0,18=0` |
| 2 | `8994@r8` | `6=0` | `10=2,12=3` | domain/shared | `S={0,1}`，`C={0,2}`，交 `{0}` | `6=0,16=0` |
| 3 | `8637@r10` | `16=1` | `12=5,17=4` | bound/shared | `lower=1`，`restMax=0`，`sharedMin=2=cap` | `16=1,18=1` |
| 4 | `7143@r6` | `0=1` | `1=4,5=2` | bound/shared | `lower=1`，`restMax=0`，`sharedMin=2=cap` | `0=1,6=1` |
| 5 | `10378@r4` | `16=1` | `12=7,17=6` | bound/shared | `lower=1`，`restMax=2`，`sharedMin=2=cap` | `16=1,18=1` |
| 6 | `7243@r9` | `10=0` | `15=2,17=7` | domain/rest | `S={2}`，`C={0,2}`，交 `{2}`，独有区需 0 | `10=0,20=0` |
| 7 | `7294@r10` | `2=0` | `3=2,13=4` | domain/rest | `S={2}`，`C={0,2}`，交 `{2}`，独有区需 0 | `2=0,4=0` |
| 8 | `7532@r5` | `16=1` | `2=3,12=5` | domain/rest | `S={1}`，`C={1,2}`，交 `{1}`，独有区需 2 | `16=1,18=1` |
| 9 | `8101@r4` | `16=0` | `12=1,17=2` | domain/shared | `S={0,2}`，`C={0,1}`，交 `{0}` | `16=0,18=0` |
| 10 | `9101@r8` | `6=1` | `10=2,12=9` | bound/shared | `lower=1`，`restMax=0`，`sharedMin=2=cap` | `6=1,16=1` |
| 11 | `11022@r9` | `8=0` | `12=3,13=4` | domain/shared | `S={0,2}`，`C={0,1}`，交 `{0}` | `8=0,18=0` |
| 12 | `12112@r7` | `8=0` | `12=3,13=4` | domain/shared | `S={0,2}`，`C={0,1}`，交 `{0}` | `8=0,18=0` |
| 13 | `8404@r6` | `6=0` | `10=2,12=1` | domain/shared | `S={0,1}`，`C={0,2}`，交 `{0}` | `6=0,16=0` |
| 14 | `9835@r8` | `6=1` | `10=2,12=5` | bound/shared | `lower=1`，`restMax=0`，`sharedMin=2=cap` | `6=1,16=1` |
| 15 | `12910@r7` | `8=0` | `7=3,13=1` | domain/shared | `S={0,1}`，`C={0,2}`，交 `{0}` | `8=0,12=0` |
| 16 | `7595@r10` | `8=1` | `7=3,13=6` | bound/shared | `lower=1`，`restMax=0`，`sharedMin=2=cap` | `8=1,12=1` |

表中所有记录都属于 `normal:M:5x5/[M][@c]`，`N=5`，`multi=true`。

### 最小证据与 reader

探针检查了以下事实：

- `proof.N / rows / facts / target / multi / clues` 与 `input` 和盘面逐项一致。
- 两个证据格都在盘面中是数字格，读数与盘面字符一致。
- 所有结论格在步骤开始前都是未知格，没有把已知安全格或旗重复写入。
- 证明只读取这两条证据线索。盘面上其他数字没有进入约束。
- 对每条记录分别只保留其中一条证据，局部可行赋值都不能把目标固定为声明的值。
  有些来源线索根本不看目标格，有些单独看时目标 0、1 都可行。
- 现有 `renderProofText` 和 `renderProofHtml` 的输出，与独立枚举出的区域、共享取值、
  结论方向一致。`bound-transfer` 卡中的独有区上限、灰色区只能取偶数、共享区达到上限
  均与盘面一致。`domain-intersection` 卡中的两个允许值集合、唯一公共值和独有区结论也都
  与盘面一致。

因此这 17 条的声明结论、证据集合和现有正文事实都没有数学错误。

## `Weighted.inspectOverlap` 的重算是否充分

`weighted_counts.js:241-250` 的 `inspectOverlap` 会从当前 `ctx` 和 `st` 重新构造两条
线索的 `clueFact`，再调用 `overlapInfo` 和 `overlapDeduction`。它不读取
`step.conclusions`，因此不是把搜索器缓存的结论直接交回状态。

但它的“独立”有两层限制。

第一，它和生成器共用同一套 `clueFact / overlapInfo / overlapDeduction` 实现，
不是另一份独立算法。若这些共享函数本身有错，生成器和检查器可能一起接受。
本次探针另外用原始盘面做了独立枚举，所以能确认这 17 条没有触发共享错误，但不能据此
证明任意输入下共享实现永远无误。

第二，原始 `inspectOverlap` 自身不是完整的证明 effect 校验器：

- 它不检查 `ctx.multi && !ctx.liar`。探针把 `multi` 改为 `false` 后，它仍返回原结果。
- 它不检查 `step.conclusions`。探针把结论全部取反后，它仍返回原来的重算 effect。
- 它只检查 `rule.type / source / clue / method / region` 和局部重算能否得到一次填充
  推导。两个线索必须在当前 `ctx.clues` 中存在，删掉任一条时它返回 `null`。
- 它返回的是含 `conclusions` 的推导信息，不会检查这些格子当前是否未知，也不会替调用者
  生成状态提交用的 `assignments`。最终仍要由 `State.commitChecked` 检查格子是否未知、
  是否重复赋值。

所以在“当前局部状态上重新计算”这个意义上，它已经重算，且对 `[M]` 精确线索的闭式数学
本来就成立。若直接把它当作“kind 合法”入口，则不够。合格接线必须自己加上读法限制、
声明结论逐格相等检查和标准 effect 结构。

## 搜索是否会自行得到这些证书

探针不向 `Weighted.prove` 注入记录里的 `rule` 或 `conclusions`，而是只传最小证据构造的
`ctx`、盘面 `facts` 和 `target`。17 次调用都在第 0 轮生成单步 `weighted-overlap`，
且 `root` 与记录完全相等。

`proof_search.js:1067-1070` 对 `[M]` 把 `weighted` 排在默认搜索的首位。
`Weighted.prove` 会在第一轮没有普通 `weighted-count` 结果时调用 `proveOverlap`。
把两条证据中的任一条删去后，17 条的 `Weighted.prove` 都返回 `null`，与独立局部枚举
一致。这说明记录不是由搜索器读到证书后再复现，最小证据也确实参与了两条线索的合用。

一旦形式校验入口开始接受该类 effect，这些记录会自动从 `invalid-proof` 变为形式通过。
这只表示证书重放成功，不表示卡面已经通过“简单直接”人工标准。

## `domain-intersection` 是否能简单直接展示

需要区分数学实现、通用范式和这 11 个具体盘面。

数学上，`project` 不是后台暴力枚举，而是利用权重 1、2 的取值域公式做投影，再对两个
取值域求交。它在这 17 条上和独立逐格枚举一致，因此数学成立。

通用展示上，`domain-intersection` 当前表达的是“第一条线索允许共享区取这些值，第二条
线索允许这些值，交集只剩一个值”。现有卡面还把公式与减法一起放在主卡里。若共享区有
更多格或混合权重，允许值集合会变长，卡面会逐渐变成后台枚举结果的列表，读者仍需自己
重建每个集合。按仓库标准，这不能仅凭 `method === 'domain-intersection'` 归为简单直接。

就这 11 条 M5 实例而言，确实都有改写空间。它们的共享区都只有两格：

- 7 条的共享区是两个权重 1 的格，两个允许域分别是 `{0,2}` 与 `{0,1}` 一类的小集合。
- 1 条的共享区是两个权重 1 的格，一侧只能取 1，另一侧取 1 或 2。
- 3 条的共享区是两个权重 2 的格，允许域极小，并由另一侧的独有格把范围压成单点。

这些具体结构可以用“共享两格只能贡献偶数点”“另一条线索的独有染色格只能贡献 0 或 2
点”“共享两格总共只有 1 点”等普通语言直接讲清。比如第 1 条可以写：共享两格是普通格，
其中一条线索的独有格都是普通格且总读数低，另一条线索只多看到一颗染色格，所以共享两格
只能是 0 点，随后两格全空。

但这一段可读性来自“共享区只有两格且取值域很小”的额外事实，不是 `domain-intersection`
本身自动提供的。若要让这 11 条进入简单候选，应当另加一个只接受这些可见小结构的展示
识别器，让它重新读取当前状态和两条线索，拒绝较长取值域，并交给公共 `createProofWriter`
生成正文。不能只在 `SIMPLE_OPERATORS` 里加 `weighted-overlap` 或
`domain-intersection`。

现有 `scan_proof_audit.js:98-101` 已把 `weighted-overlap` 放在
`ARITHMETIC_OPERATORS`，并在 `1263-1279` 和 `1358-1379` 将其拒绝为
`arithmetic`，`needsHumanReview: false`。从本次审核看，这一保守结论比“形式通过即简单”
正确。如果希望语义更贴近“卡面依赖小范围取值域，但仍需人工判断”，可单列为
`unreviewed`，同样不能记为 `verified-simple-candidate`。

`bound-transfer` 的 6 条虽然因果链比取值域求交更直观，当前正文仍含多条减法和加权上限。
按当前仓库“不用列算式做加减”的标准，它们也不应直接升级为简单算子。

## 建议的最小接线

如果本轮目标是消除 17 条形式误报，最小改动位置在
`proof_operators.js` 的 `inspectMath`，而不是把 kind 简单加入 `families`。

在 `ruleOf(step)` 已校验、进入通用 `refs / bound / derive` 分支之前，为旧 v1 加一个
显式分支，语义应等价于：

```js
if (snap.version === 1 && step.kind === 'weighted-overlap') {
  if (!ctx.multi || ctx.liar) return null;
  const info = Weighted.inspectOverlap(step, ctx, snap.st);
  if (!info) return null;
  const out = declaredAssignments(step, r, info.conclusions);
  if (!out) return null;
  return {
    facts: [],
    assignments: out,
    refs: [],
    reads: snap.st.map((val, cell) => ({ cell, val })),
    resolved: info,
    trust: 'legacy',
    variant: r.type,
    provider: 'weighted-overlap'
  };
}
```

要点如下：

- 必须只接受 v1，不改变 v2 的 `operator` 组合路线。
- 必须限制 `[M]` 且非 `[L]`，与 `weighted-count` 的 allowed 规则一致。
- `facts` 应为空，不伪造持久事实，也不要求不存在的 `step.id`。
- 必须用 `declaredAssignments` 或等价检查逐格比较 `info.conclusions`，不能直接提交
  `step.conclusions`。
- `reads` 至少覆盖两条线索的全部邻格，沿用旧 family 记录整份当前状态也可。
- `trust` 可按旧 v1 家族写 `legacy`，`variant` 保留具体 rule type，`provider` 标明来源，
  方便 trace 和审计定位。
- `factTypes` 只是错误文案表，不是接受入口。是否增加更具体的诊断不影响正确性。

这个接线不会改变搜索、不会把证明归为简单，也不会绕过 `State.commitChecked` 的未知格和
重复赋值检查。

## 关键前提移除测试

按仓库约定，放宽校验器时应证明删去关键前提后该步会被拒绝。探针已对 17 条执行以下检查：

1. **删去任一条证据线索。** 只保留另一条线索时，没有前序步骤受影响，但
   `Weighted.inspectOverlap` 和候选 effect 检查都必须返回失败，且 `Weighted.prove`
   不能再得到该目标。17 条全部通过这一拒绝检查。
2. **翻转任一声明结论。** 原始 `inspectOverlap` 仍会重算出原 effect，候选接线必须用
   `declaredAssignments` 将其拒绝。17 条全部拒绝。
3. **移除 `[M]` 读法。** 原始 `inspectOverlap` 仍返回非空，因此该测试专门防止只按
   `kind` 放行。候选接线在 `multi=false` 时必须拒绝。17 条全部拒绝。
4. **换到错误的区域。** 保持盘面和结论不变，只把 `region` 改成另两个合法值之一。
   独立重算不再支持原结论，候选接线必须拒绝。17 条全部拒绝。
5. **把 `domain-intersection` 误标为 `bound-transfer`。** 对这 11 条，
   `bound-transfer` 的单调下界条件并未成立，调度器只是回退到 `domain-intersection`。
   将 method 改为 `bound-transfer` 后必须拒绝。探针对 11 条全部通过。
   反向把某些 `bound-transfer` 改成 `domain-intersection` 可能仍是另一条数学上成立的
   推导，因此不能把“无条件交换两种 method”当作拒绝测试，应选择另一种方法确实不成立的
   代表记录。
6. **盘面事实变化。** 若增加或删除一条旗，会改变线索的剩余点数。正式接线应让
   `clueFact` 从新的 `snap.st` 重算，旧证书不能继续被接受。这个检查无需引入其他盘面
   数字，只需改同一目标附近的已知旗状态。

如果后续决定只做“简单展示”识别器，还应额外测试：共享区格数超过小结构、任一允许域有
三个以上值、或盘面去掉共享格中的普通权重格时，该识别器必须退回普通算术正文，不能继续
宣称简单直接。

## 最终建议

1. **形式层**：这 17 条数学、证据和正文事实均正确。若要停止把它们报成
   `invalid-proof`，采用上述 v1 `weighted-overlap` 显式 effect 分支，并做结论逐格比对。
   不要只加一个 kind 白名单。
2. **校验独立性**：现有 `inspectOverlap` 是重新计算，但与搜索共享核心公式。当前 17 条
   已经过独立枚举确认。上线接线至少应保留读法限制和声明结论比对，并加入删线索、删读法、
   改 region 的拒绝测试。
3. **可读性**：当前 17 张卡的事实正确，但含加权等式、减法和取值域列表，不符合“简单
   无需列算式”的标准。`bound-transfer` 和通用 `domain-intersection` 都继续留在算术或
   未审层。
4. **`domain-intersection`**：本批 11 条因为结构极小，可以另写普通语言的直接卡，但通用
   算子不能按名字直接归为简单。若需要该收益，应另设有严格局部前提检查的展示识别器，
   通过后再交人工审核。
5. **防后台假成功**：形式校验通过只写 `verified`，不要写成人工已审或简单候选。当前
   `scan_proof_audit.js` 对该算子已有算术拒绝，应保留这一边界。若产品要求默认展示只含
   已审简单证法，还需在默认选择或展示入口过滤，不能靠形式校验器维持错误失败状态。
