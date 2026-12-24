# M5-11976 r5：两条线索的共同格与独有格

状态：独立检查器和可读卡已完成，原盘与改变独有格长度、染色权重的推广盘都由生产
`P.proveHint` 入口自行找到，并通过 `P.verifyProof` 公共回放。共享
`proof_render.js`、`proof_algebra_view.js`、`proof_view.js` 和
`scan_proof_audit.js` 均未改动，因此网页生产显示与审计分类仍待父任务按本文末尾的
最小 hook 接入。

## 原盘与通用关系

原盘为

```text
.4...
1.F..
.3...
3.5..
.....
```

目标格 2 为雷。严格证据只有线索 1=4、线索 5=1，另加 `[M]` 的读数语义；没有总雷数，
其他数字格只作为已知安全格。

线索 1 旁的旗 7 位于染色格，在线索中计 2，因此未知邻格还要计 2。它的未知邻格是
0、2、6；线索 5 的未知邻格是 0、6、10，还要计 1。四格在原盘都未染色，每颗雷计 1。
两条线索共同看到 0、6，共区逐格在两边计法相同，共同的雷数可以略去。高侧独有的
2 全放雷时最多计 1；高侧剩余的 2 正好比低侧剩余的 1 多要 1。于是高侧独有的 2 必为
雷，低侧独有的 10 必为空。

通用命题：在 `[M]` 盘中，两条不同线索扣清眼前已知雷且不读取此前计数时，若共同
未知格逐格在两边计法相同，且高侧剩余读数较低侧多出的数正好等于高侧独有未知格全部
放雷时的最大计数，则高侧独有格全是雷、低侧独有格全为空；两组格数、所在位置、各格
权重、共同格权重和两条线索的读数都可以随盘面改变。

一般地，两条已校验的 `weighted-balance` 线索满足以下前提：

1. 一加一减，两条线索不同，`minus` 存在，`subtract` 为空；
2. 共同未知格逐格在两条线索中的权重相同；
3. 高侧独有格、低侧独有格和共同格都非空；
4. 两条线索各自扣清眼前已知雷后仍有可行的本线索读数，且共同格能提供结论迫使它承担
   的那部分读数；
5. 高侧剩余读数严格大于低侧剩余读数，且二者之差正好等于高侧独有组全部放雷时的最大
   计数。

此时共同格的贡献相同，可以两边同时略去。设高侧独有组实际贡献 H、低侧独有组实际
贡献 L，则 `H - L` 必须达到高侧独有组能计到的最大值。因此 H 必须取最大值，L 必须
为零。也就是高侧独有组全雷、低侧独有组全空。组内格数和染色权重都可以改变。

## 独立模块

新增 [proof_weighted_difference_view.js](../hint-tool/proof_weighted_difference_view.js)，
只依赖 `engine.js`、`proof_core.js`、`proof_view.js`，导出三个入口：

- `inspect(ctx, before, step)`：纯结构检查，不修改 `before`，不搜索、不调用全盘约束。
- `card(ctx, before, step, { number, writer })`：用公共 `createProofWriter` 生成一张
  `pweighted pweighted-difference` 图卡，返回 `{ analysis, card, writer }`。
- `render(ctx, before, step, options)`：从同一张卡返回
  `{ analysis, card, html, text }`，HTML 和文本共用标题、正文、盘面时序与引用对象。

### 严格检查边界

`inspect` 只接收：

- `[M]` 多雷盘，排除 `[L]`、`[W]`、`[X]`、`[N]` 等其他规则组合；
- `weighted-count / weighted-balance`；
- 恰好一条 `clue` 和一条存在的 `minus`；不接受单线索、缺 `minus` 或同一条线索相减；
- `subtract` 必须存在且长度为 0；读取此前计数的步骤继续走原展示；
- `count.cells` 与声明的 `conclusions` 一一对应，计数值等于声明格的权重和；声明格同值，
  符合一个饱和组计数；
- 两条线索都必须能在当前 `before` 中满足本线索读数，且满足上述“差值等于高侧独有组
  最大计数”的完整等式。

`ctx.clues` 是授权目录，可以含其他线索。检查器只按 `rule.clue`、`rule.minus` 选择
两条，验证并读取这两条的读数，不读取其他目录条目的 `value`。存在显式 `evidence`
时，选中两条都必须在其中且读数一致。目录可以另含线索、规则和总量，不要求证据恰好
两条，也不使用额外线索或总量。`inspect`、`card`、`render` 的公开接口保持不变。

检查器从 `before` 重建选中两条线索的已知雷、已知点数、未知格和剩余读数，再按剩余读数
分出高侧、低侧。共同格的权重逐一比较；`[M]` 中权重由格所在位置固定，检查器仍保留
逐格双侧重算与比较，避免把不同线索口径误当成同一权重。

检查器同时生成两类结果：

- `forced`：高侧独有组全雷、低侧独有组全空。每个格都重新从同一份未修改的 `before`
  调用一次局部关系重建后核对，因此不依赖同一步先写入的其他结论。
- `conclusions`：当前证书真正声明的结论。逐条独立重算，只允许落在高侧独有组并声明
  为雷，或落在低侧独有组并声明为空。共同格、错误值、已在 `before` 中确定的格都会被
  拒绝。

卡面正文会说明高侧全雷、低侧全空；`writer.card` 的 `conclusions` 仍只传证书本步
实际声明的格。这样图卡的 `after` 与公共证明状态保持同一时序，不把本步未记录的另一
侧提前写进盘面。另一侧结论仍由 `analysis.forced` 从同一个 `before` 独立核对。

### 可读卡

卡标题直接写本步声明的具体结论：单格用字母，多格用色区。正文只使用雷、空、已知旗、
剩余读数和逐格计法：

- 先说明 `[M]` 下染色格有雷计 2、其余格有雷计 1；
- 每条线索先数清眼前的已知雷，原文写作“旗”或“已知雷”，再说明未知邻格还要计多少；
- 共同未知格使用条纹区，说明每格在两边计法相同，比较时略过；
- 只比较两侧独有的未知格，指出高侧多要多少，并说明高侧独有格全部放雷时的最大计数
  正好等于这个差数；
- 收束为高侧全雷、低侧全空，再重复本步实际声明的格。

多格独有区使用蓝区、橙区，共同区使用条纹区；单格使用公共 writer 分配的字母，两条
证据线索使用 ①、② 编号。卡面没有名额、容量、算式符号、反设、分类或分类讨论。

原盘目标为雷时，实际输出如下：

```text
第 1 步：绿框 A是雷。在 [M] 规则下，染色格里的雷在线索中计 2，其余格有雷计 1。
线索 ①的读数是 4，眼前已有染色旗B（计 2），未知邻格还要计 2。线索 ②的读数是 1，
眼前没有旗，未知邻格还要计 1。两条线索共同看到的未知格条纹区，每一格在两条线索里
的计法相同，共同的雷数一样，比较时可以略过。只看各自独有的未知格。线索 ①还要
计 2，线索 ②还要计 1，前者多要 1。即使绿框 A是雷，也只计 1，这是它最多能计的
雷数；它正好等于前者多要的雷数。因此绿框 A必须是雷，C必须为空。所以绿框 A是雷。
```

同一原盘、同一证据把目标改成低侧格 10 安全，生产入口给出另一张证书：
`count={cells:[10],value:0}`，卡标题为「绿框 A为空」。两张证书都把 `analysis.forced`
核对为格 2 雷、格 10 空，且各自图卡的 `after` 只写本张证书实际声明的格。

## 验收样例

新增：

- `hint-tool/pattern_cases/m5-weighted-difference-readable.js`：原盘、高侧雷方向与低侧
  空方向；
- `hint-tool/pattern_cases/m5-weighted-difference-readable-promoted.js`：改变独有组
  长度与染色权重的推广盘；
- `hint-tool/pattern_cases/m5-weighted-difference-readable-support.js`：两份样例公用的
  生产入口验收、公共 writer 对照和拒绝检查。

推广盘不是旋转或平移原图，而是 6×6 的新布局：

```text
?..???
??4.??
??.1.?
??????
??????
??????
```

六行分别为 `?..???`、`??4.??`、`??.1.?` 和三个 `??????`。两条证据线索为格 8 读数
4、格 15 读数 1。相对原盘的变化是：

| 区域 | 原盘 | 推广盘 |
| --- | --- | --- |
| 高侧独有未知格 | 1 格，权重 1 | 2 格，权重 2 与 1 |
| 低侧独有未知格 | 1 格，权重 1 | 1 格，权重 1 |
| 共同未知格 | 2 格，权重都是 1 | 2 格，权重都是 1 |
| 剩余读数差 | 1 | 3 |
| 高侧独有组最大计数 | 1 | 3 |

生产 `P.proveHint` 在推广盘自行找到一步 `weighted-balance`：
`rule={clue:8,minus:15,subtract:[]}`、
`count={cells:[1,2],value:3}`、结论格 1 与格 2 都为雷。把目标改成低侧格 16 安全时，
同一入口自行给出 `count={cells:[16],value:0}`。实际推广卡以「蓝区全是雷」为标题，
正文为：

```text
第 1 步：蓝区全是雷。在 [M] 规则下，染色格里的雷在线索中计 2，其余格有雷计 1。
线索 ①的读数是 4，眼前没有旗，未知邻格还要计 4。线索 ②的读数是 1，眼前没有旗，
未知邻格还要计 1。两条线索共同看到的未知格条纹区，每一格在两条线索里的计法相同，
共同的雷数一样，比较时可以略过。只看各自独有的未知格。线索 ①还要计 4，线索 ②还
要计 1，前者多要 3。蓝区全部放雷也只计 3，这是它最多能计的雷数；它正好等于前者
多要的雷数。因此蓝区必须全放雷，A必须为空。所以蓝区全是雷。
```

同一命令还检查：

- 去掉原盘眼前染色旗并改为未知格时，检查器从新的 `before` 重新分组，得出
  `highOnly=[2,7]`、差值 3、最大计数 3，不沿用写死的原盘三格；
- 把该旗改成已知安全格后高侧剩余格不足，检查器拒绝；
- 推广盘移除高侧权重 2 的独有格 1 后，剩余读数差与最大计数不再相等，生产
  `P.proveHint` 不再推出目标；
- 单线索容量步骤、奇偶性步骤、非空 `subtract`、缺 `minus`、共同格结论、错误赋值、
  `before` 中已经确定的结论以及普通非 `[M]` 盘都不命中；
- 推广盘把生产结论缩成可经公共校验器接受的单格子集时，检查器仍逐条独立接受，
  同时保留完整 `forced`；
- 每张样例证的 HTML 和文本都直接来自同一公共 writer 图卡，正文不含名额、容量、
  算式符号、反设、分类、`undefined` 或引用控制符。
- 原例与推广例都补了授权目录隔离检查。目录含第三条读数 getter 抛错的线索，显式
  `evidence` 含该线索、额外规则和总量，其总量 getter 也抛错。`inspect` 与 `render`
  均通过，所有无关 getter 的读取次数为零，正文和引用线索保持为选中两条。分别移除
  任一选中线索的授权，或修改选中线索的授权读数后，检查器拒绝。

一条命令验收：

```bash
node hint-tool/check_pattern.js m5-weighted-difference-readable m5-weighted-difference-readable-promoted
```

本次实际结果：

```text
PASS m5-weighted-difference-readable · weighted-balance；关键前提移除后拒绝 weighted-balance · 60 ms
PASS m5-weighted-difference-readable-promoted · weighted-balance；关键前提移除后拒绝 weighted-balance · 25 ms
```

## 共享接入最小 hook

以下 hook 尚未应用，供父任务接入并完成设计审核。它只改动共享入口，不把新模块的逻辑
复制进共享文件。

1. 在 `proof_render.js` 的 Node/浏览器依赖中加载
   `proof_weighted_difference_view.js`，得到 `WeightedDifference`。
2. `renderStep['weighted-count']` 在调用 `renderWeightedCard` 前先尝试
   `WeightedDifference.card(v.ctx, v.st, step, { number: n })`。命中时返回
   `readable.writer.html(v.proof, [readable.card], v.assumed)`。
3. 文本渲染的 `weighted-count` 分支在 `AlgebraView.weightedCapacityCard` 前调用
   `WeightedDifference.card(countCtx, st, step, { number: first })`。命中时直接
   `lines.push(pad + readable.writer.text([readable.card]))`，保留循环末尾
   `branch.apply(step, ...)` 的原有状态推进。
4. `renderProofHtml` 计算 `capacityOnly`、`hasWeightedCounts` 和
   `hasRegionFormulas` 时，对只含本适配的证明采用与 `capacityOnly` 相同的处理，避免
   页面标题区仍显示加权公式图例。可按同样方式增加 `differenceOnly`。
5. `scan_proof_audit.js` 为每条被选记录调用
   `WeightedDifference.inspect(proof, record.traceEntry.before, record.step)`，命中时
   加独立标志并按简单候选处理，不再落入 `weighted-*` 的算术拒绝。建议标志名为
   `weighted-difference-direct`，并在最终分类接受列表和 `human-review-required`
   流程中保留其与容量卡相同的审核边界。

接入后应把 HTML、文本、审计分类与图片显示一起复核；未完成这一步前，生产页面仍走的
是旧的加权公式展示和算术拒绝。

## 父代理接入复核

父代理已将严格模块接入 HTML、文本、图例与逐步骤审计。仅检查器认可的双线索比较成为简单候选；一般加权链继续拒绝。原盘实际生产正文与浏览器图卡已核对，条纹只覆盖共同格，单格标字母，未增读其他线索或总量。原盘与推广同入口、公共重放、无关证据 getter 零读取检查通过。人工接受原盘图卡不等于接受所有加权模板。
