# M5-12885 r10：一条线索夹定一组同计次数的格

状态：数学模块已由父接进工作的默认 `registry`，真实无 options 的 `Prover.proveHint` 在原盘、两个 `k=1` 推广盘和 `k=2` 推广盘上都自行找到并采用了 `weighted.group-bounds`。独立严格 View 已通过原盘、默认 `k=2` 链和“四格恰两雷”的强 `k=2` 链，共分别输出 2、3、4 张卡。独立快照 `/tmp/14msv-m-public-YHDMDf` 已把该 View 接入 `proof_algebra_view.js`、`scan_proof_audit.js` 和两个页面，并以无 options 公共入口走通原盘与 `k=2` 的 HTML、文本和 Audit；主树共享接线仍由父层保留后续提交后手工集成。没有对 `weighted.group-bounds` 做 blanket audit 豁免。

## 通用命题

在任意 `[M]` 盘上，只看一条当前证据授权的线索。先扣除线索周围已知旗贡献的计次数。

在这条线索的未知邻格中任选一个非空组 `G`，要求 `G` 中每颗雷在这条线索里都计同样的次数。完整 `[M]` 计次范围只有一或二；`G` 取同一个计次，线索其余未知格可以同时含计一次和计两次的格。其余格若已在当前作用域内校验出若干互不重叠的普通雷数上下界，就据此得到其余格雷数的最低和最高值；再把其中每格按一次或两次计，就能数出它们在线索中至少、至多会占去多少读数。

把线索剩下的读数与这两端比较，就能得到 `G` 中雷数的普通下界和上界；两端相等时，`G` 的雷数完全确定。结论始终写成现有 `count.min/max/exact` 事实，不直接写某格是雷或空，因此现有 `count.remainder`、`count.fill` 等算子可以直接消费。每条 `exact`、`min`、`max` 结论都分别复核：退化区间才接受对应 `exact`，非退化区间分别核对各自的上下界；同一步中一条合法结论不能掩盖另一条非法结论。

命题不限制盘面大小、线索位置、组 `G` 的格数，也不固定 `k`。当前实现只合并互不重叠的普通计数前提，未覆盖的格按零到一颗雷计；它不处理重叠前提的连算，也不推广到任意未知权重。

## 原盘：默认链 3 步，可读卡 2 张

原盘授权证据只有线索 7 读数 4、线索 9 读数 3，没有总雷数。真实默认搜索现在给出：

```text
weighted.group-bounds(9 → [3,13] 恰 1 雷)
weighted.group-bounds(7 → [6,12] 恰 2 雷)，引用上一条
count-fill([6,12] → 全是雷)
```

前两条线索格都已是数字，生成、组合、采用均发生在默认入口；原盘 `atomicOnly` 也能找到同一链。

View 的正文只比较眼前相邻的雷数：

1. 线索 9 读到 3。`3、13` 里的雷都计两次，`4、14` 里的雷都计一次。`4、14` 只有两格，最多数到 2，所以读数 3 里还须有 `3、13` 的雷；`3、13` 每颗雷计两次，读数 3 最多只够一颗。因此 `3、13` 恰有一颗雷。
2. 线索 7 读到 4。上一步已知 `3、13` 恰有一颗雷，贡献两次。`6、12` 中每颗雷只计一次，线索还差两次，这两格都必须是雷。最后把 `count.fill` 并入本卡，直接推出 `6、12` 全是雷，目标格 6 是雷。

这里没有长算式、取值域或枚举；第一张卡把一或两种计次都写在眼前，用“最多数到 2”和“最多只够一颗”两个正向数量界夹定；第二张卡看已计足的两次后剩下的位置必须全占满。

## 默认 `k=2` 推广：4 步 trace，3 张卡

推广盘为 7×7 `[M]`，没有总雷数，授权证据只有三条读数：

```text
???????
?2..???
?.5..??
??.2???
??.????
???????
???????
```

线索 `8=2`、`16=5`、`24=2` 都是当前最小证据。线索 16 看到四颗都计两次的格 `9、15、17、23`，另有一格 `10` 只计一次。真实无 options 默认搜索得到：

```text
weighted.group-bounds(8 → [9,15] 恰 1 雷)
weighted.group-bounds(16 → [17,23] 至少 1 雷)，引用 [9,15]=1
weighted.group-bounds(24 → [18,30] 恰 0 雷)，引用 [17,23]≥1
count-fill([18,30] → 全为空)
```

它的卡面依次是：

1. 线索 8 只看到 `9、15`，两格里的雷都计两次。读数 2 使这两格恰有一颗雷。
2. 线索 16 读到 5。上一步 `9、15` 恰有一颗雷，计两次；单格 `10` 是雷时只计一次。`10` 和 `9、15` 合起来最多只计到 3，读数 5 还差 2 次；这 2 次只能由 `17、23` 的雷补上，每颗计两次，所以 `17、23` 至少有一颗雷。
3. 线索 24 读到 2。上一步已知 `17、23` 至少有一颗雷，单这些就至少计到 2，正好用完全部读数；`18、30` 里的雷都只计一次，所以这两格全为空，目标格 18 为空。`count.fill` 与上一张计数卡合并呈现。

默认搜索采用这条 4 步 trace；`atomicOnly` 在当前预算下仍未找到 `k=2` 盘的完整证明，但允许统一队列后默认入口已经采用，因此本轮不扩大预算或改排序。四颗共同计两次的格 `9、15、17、23` 在最终盘面里仍全部未定，证明没有把它们逐格定值。

这条强于原盘的条件确实参与了推导，而不是只换了目标值。最后三步的公开读取格依次是：

```text
线索 8 ：[0,1,2,7,9,14,15,16]     推出 [9,15] 恰 1 雷
线索 16：[8,9,10,15,17,22,23,24]  消费 [9,15] 恰 1 雷，推出 [17,23] 至少 1 雷
线索 24：[16,17,18,23,25,30,31,32] 消费 [17,23] 至少 1 雷，推出 [18,30] 全空
填格   ：[18,30]
```

`Certificate.directGoalSteps` 的索引恰为 `[0,1,2,3]`。独立拒绝用例分别改动线索 8、16、24 的读数，或撤掉 `[9,15]`、`[17,23]` 这两条已经发布的计数前提，对应的数学校验器都拒绝；四颗共同计两次的格在结束时仍为未定格。

## 更强的 `k=2` 定理核对：5 步 trace，4 张卡

研究脚本另外独立回放了“先整组夹出恰两雷”的链，用来直接检验 `k=2` 定理本身：

```text
weighted.group-bounds(16 → [9,15,17,23] 恰 2 雷)
weighted.group-bounds(8 → [9,15] 恰 1 雷)
count.remainder([9,15,17,23] - [9,15] → [17,23] 恰 1 雷)
weighted.group-bounds(24 → [18,30] 恰 0 雷)
count-fill([18,30] → 全为空)
```

第一张卡正对 `k=2`：线索 16 读到 5，四格 `9、15、17、23` 每颗雷都计两次，旁边 `10` 每颗雷只计一次。四格只有一颗时，即使 `10` 是雷，最多计到 3；四格有三颗时，单这些就计到 6。所以四格恰有两颗，而每格仍各自未定。随后线索 8 给出一对恰一雷，`count.remainder` 让余下的一对也恰一雷，线索 24 的读数 2 被这对重格正好用完，最后两格全为空。

这条链由真实生成器和独立注册表回放，View 输出 4 张卡；默认搜索选择上面更短的 3 卡链。两条链都由公共 `Certificate.verifyProof` 重放。

## 严格可读 View 的范围

[proof_weighted_group_bounds_view.js](../hint-tool/proof_weighted_group_bounds_view.js) 只解释可以直接用眼前雷、空和计两次/一次数出的简单族：

- 无前提时，只接受“计两次的一组 + 其余计一次的格”的相邻夹定；
- 有前提时，每步只消费一条当前作用域已发布的普通计数事实；
- 可选一步“重格组至少一颗”，或一步 `count.remainder` 去掉已发布子组；
- 最后一步由一条已发布事实收束一个计一次的整组，紧接 `count.fill`，两张卡合并。

数学模块能生成更宽的上下界；其中需要多条前提连算、区间仍未退化、或收束时仍有未覆盖重格的证书，View 一律拒绝。独立脚本里特意构造了一份公共校验通过、但最后一步还剩未覆盖重格的宽证书，确认 View 拒绝它。

`inspect` 和 `render` 两个公开入口各自调用 `Certificate.verifyProof`，并要求传入的完整 `trace` 与重放结果逐原型、逐自有键顺序、逐属性描述符、逐值完全相等；`imports`、`assumptions`、子证明、未被目标引用的步骤、线索目录中的额外来源、少一步或多字段的 `trace` 都被拒绝。`indices` 必须恰覆盖完整链的全部步骤。

严格比较还单独拒绝以下 `trace` 形状，而不把它们压成普通 JSON 后放行：顶层或嵌套数组的额外字段、空洞与显式 `undefined`，根对象与嵌套对象的额外键或符号键，值为 `undefined`、符号、`BigInt`、函数、`-0`、`NaN`，已有字段改为不可枚举、不可写或访问器，冻结对象，循环引用，非空原型、类实例、`Date`、`Map`、`Set`、`RegExp`、类型化数组、`ArrayBuffer` 与 `DataView`，以及键顺序不同的等价对象。每个恶意 `trace` 都直接送入两个公开入口，分别验证拒绝。

## 独立校验与拒绝

[m5-12885-r10-research.js](../hint-tool/pattern_cases/m5-12885-r10-research.js) 检查：

- 原盘 512 个合法模型、两个旧 `k=1` 推广盘各 2 个、`k=2` 盘 4 个；只施加授权线索和已知旗，不加总雷数或其他数字。
- 可变组大小、两种计次、不同普通计数前提的背景检查共 13183 个可满足配置，其中 7204 个得到非退化区间，并包含 `k=2`。
- 误写共同雷数、改动线索读数、撤掉最终计数前提、混用计一次和计两次的格、读取证据外线索、塞入不属于余格的计数事实都被拒绝。
- 重复导入模块前后默认注册表键集合不变；自定义 `createRegistry(GroupBounds.extension)` 仍可独立回放。

[m-weighted-group-bounds-support.js](../hint-tool/pattern_cases/m-weighted-group-bounds-support.js) 还检查：

- 原盘默认 3 步 → 2 卡，默认 `k=2` 4 步 → 3 卡，强 `k=2` 5 步 → 4 卡；
- 两个公开 View 入口都拒绝 partial/extra trace、键换序、额外字段、数组空洞、非枚举与访问器字段、符号键、import、assumption、前置但未被目标使用的合法 group-bound、以及未使用的授权线索；
- 两个公开入口都拒绝上面列出的 `undefined`、`Date`、`Map`、`Set`、`RegExp`、类型化数组和其他非普通对象形状；
- 改动 `k=2` 默认链三条线索中的任一条读数，或撤掉 `[9,15]` 与 `[17,23]` 两条已发布前提，对应数学校验器都拒绝；
- 公共数学校验器接受、但超出简单可读族的宽证书，被 View 拒绝。

## 当前固定 guard 与混合前提的影响

独立模块的 `guard(ctx)` 现在要求 `multi:true` 并拒绝下列任一标志：`liar`、`wall`、`cancellation`、`cross`、`p`、`e`、`snake`、`domino`、`quad`、`triple`、`conn`、`outside`、`balance`。

其中 `snake`、`conn`、`domino` 等全局约束并不改变 `[M]` 数字线索的计次公式，也不会推翻这条命题；它们只会进一步缩小合法盘面。因此“一律拒绝这些全局规则”是当前接入期的保守 guard，并非数学上的必要前提。以后若在同一作用域里继续使用已经校验过的普通 `count` 事实，即使那些事实来自这些全局规则，消费它们也仍然成立；来自 `[L]`、`[W]`、`[N]`、`[X]`、`[P]`、`[E]` 等会改变数字含义或线索语义的来源则需要逐条隔离，不能直接混入。本轮按要求先不放宽 guard。

## 默认入口与独立快照公共接线

父已完成的入口：

- `hint-tool/proof_composition.js` 的 Node require、UMD 参数和默认 `registry` 已登记 `weighted.group-bounds`；
- `hint-tool/proof_operators.js` 的统一生成队列会自动遍历该登记；
- `hint-tool/index.html` 与 `hint-tool/index-friendly.html` 已在组合脚本前加载模块。

独立快照已完成的共享接线：

1. `hint-tool/proof_algebra_view.js`：加载 `proof_weighted_group_bounds_view.js`，只在严格 `render(proof, trace)` 完整成功时采用新卡；失败时回退，不按算子名放行。
2. `hint-tool/scan_proof_audit.js`：严格 View 成功后，还要求返回卡的 `recordIndices` 恰覆盖全部 trace 步，才把对应记录加入可读审计；没有 blanket 豁免。
3. 两个 `index*.html`：在代数 View 之前加载新 View 脚本，并加入启动就绪检查和默认 registry 断言。
4. `hint-tool/proof-wiki.html`：如需公开通用命题，可另加对应条目；当前卡面没有引用尚不存在的 Wiki 锚点。

上述五项共享改动只在独立快照及其补丁中；主树由父层保留 L、X、P2 后手工集成。数学大验（13183 个可满足配置）已在前一轮通过，本轮不重复。

## 一条验收命令

在仓库根目录运行：

```bash
node hint-tool/pattern_cases/m-weighted-group-bounds-check.js
```

该命令同时运行研究脚本、两个 `check_pattern` 默认入口和 View/拒绝用例。当前输出包含：

```text
PASS original ... default=weighted.group-bounds,weighted.group-bounds,count-fill · atomicOnly=true
PASS promotion-mine ... atomicOnly=true
PASS promotion-safe ... atomicOnly=true
PASS promotion-k2 ... default=weighted.group-bounds,weighted.group-bounds,weighted.group-bounds,count-fill · atomicOnly=false
PASS uniform-group bounds · 13183 feasible configurations · 7204 non-singleton intervals
PASS default/view · original 3 trace steps -> 2 cards · k2 4 trace steps -> 3 cards · stronger manual k2 -> 4 cards
PASS strict view rejection · partial/extra trace, import, assumption, extra source, unsupported wider bounds, key order, holes, extra array fields, undefined, symbol, nonenumerable/accessor/sealed, Date/Map/Set/RegExp/typed-array
PASS k2 read dependency · all three clue readings and both published premises are necessary; four heavy cells remain individually unknown
```

父已说明数学大验通过，本轮不重复 13183 配置枚举。独立快照的轻量公共验收命令为：

```bash
cd /tmp/14msv-m-public-YHDMDf
node --check hint-tool/proof_weighted_group_bounds.js && \
node --check hint-tool/proof_weighted_group_bounds_view.js && \
node --check hint-tool/pattern_cases/m-weighted-group-bounds-support.js && \
node --check hint-tool/pattern_cases/m-weighted-group-bounds-public.js && \
node hint-tool/pattern_cases/m-weighted-group-bounds-public.js
```

它复用缓存的无 options 默认原盘与 `k=2` 结果，检查公共 HTML/text/Audit、强 `k=2`
手动回放、`exact/min/max` 各自校验、宽证书与额外来源拒绝、页面脚本顺序和 CSS。

本轮稳定写集只有独立模块、独立 View、研究脚本、`m-weighted-group-bounds-*` 样例和本文件；主树共享 `Composition`、`Operators`、代数页、审计或页面没有修改。共享接线只在独立快照和各补丁中供父层审阅。
