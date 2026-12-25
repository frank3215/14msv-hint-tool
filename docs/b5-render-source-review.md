# B5 完整来源链与多关系账本复核

本文件保留代理在下述私有快照中的原始重放结果。父层随后收紧了重复前提、
单前提比较及整组零贡献关系的读取条件；这里的 670 条结果不代表收紧后的
生产版本重新完成了全量验收。当前集成、文字与反审计结果见
[父层审核](b-ledger-parent-review.md)。

本改动只位于 `hint-tool/proof_balance_source_chain_view.js`、B 自己的
`b5-render-source-*` 样例/探针/清单和本复核文档。没有修改数学规则、
`proof_count_difference.js`、`proof_color_difference.js`、Certificate、
搜索器、registry、共享 Algebra、Audit、页面或冻结数据。

独立审核快照：

- 快照路径：`/tmp/14msv-b-ledger-9a5be74.OiSFfg`
- 快照基准：`9a5be74`（含父层 B `3a16dc7` 与 M）
- 冻结输入来源：
  `14msv-proof-scan-data/frozen-replay-5fd42c8-cohort/runs/B-5/results.jsonl.gz`
- 主工作树未用于本轮公共验证，也没有被修改。

## 670 条冻结错误的完整公共重放

冻结 B5 共 2215 条：852 条 `replayed`、693 条 `no-proof`、670 条 `error`。
本轮只逐条读取 670 条 `error` 的原始输入和已保存 proof，调用公共
`Certificate.verifyProof` 得到完整重放 trace，再交给严格 View、公共
HTML/text 与 Audit。没有对 670 条重新调用 `Prover.proveHint`，也没有
重跑 852 条既有 `replayed` 回归。

最终结果：

| 项目 | 结果 |
| --- | ---: |
| 冻结 error 总数 | 670 |
| Certificate 公共重放成功 | 670 |
| 严格 View 接收 | 670 |
| 保留未解 | 0 |
| 公共 HTML 成功 | 670 |
| 公共 text 成功 | 670 |
| Audit `verified-simple-candidate` | 670 |

原 11 个来源族继续接收原来的 595 条，分类与卡数没有变化：572 条单卡、
23 条双卡。此前保留未解的 75 条多轮 `count.compare` 相消网络，现在由
通用关系账本全部接收：58 条 3 卡、7 条 4 卡、3 条 5 卡、6 条 7 卡、
1 条 9 卡。所有新卡均为每卡 2–3 个 primitive。全部 670 条的卡数分布为：

```json
{"1":572,"2":23,"3":58,"4":7,"5":3,"7":6,"9":1}
```

按冻结 record 第一次抛出的 View 错误统计：

| 原错误 | 接收 | 未解 |
| --- | ---: | ---: |
| `b.line-difference` | 631 | 0 |
| `b.equal-line-floor` | 31 | 0 |
| `count.compare` | 7 | 0 |
| 整行整列引用错误 | 1 | 0 |
| 合计 | 670 | 0 |

## 可变前提数的关系账本

旧 11 个固定链分支原样保留。多比较链进入新的通用账本，不按关卡号、坐标
或固定次数匹配。它只接收完整公开 trace 能逐原子解释的步骤：

`count.source` / 授权 `source`、`b.line-difference`、任意前提数的
`count.compare`、`n.difference-upper-bound`、`count.fill` /
`count-fill`。

`checkLedgerCompare` 按当前 `before` 盘面重新读取每个前提：

- 前提必须是精确 `count` 或现有 `color-difference` 关系；固定旗从关系
  数值中折算，已知空格保留为 0 贡献。
- `signs` 与前提等长，每项只允许 `+1` 或 `-1`。同一格合并后的系数必须
  始终在 `-1..1`；出现 `±2` 直接拒绝。
- 结果必须与当前盘面上的颜色差结论完全一致，不采用调用方另给的数值。
- `source` 的旧式总雷数分支只在证据前提明确为 `total` 且当前未知格与
  `proof.total` 一致时接受；普通行差链的 `proof.total` 必须为空。

`buildRelationLedger` 从公开引用记录每一步的此前发表事实，形成有向依赖图。
每个 primitive 必须由引用指向此前步骤，且全部步骤都必须能由最后一次填格
反向到达。`context` 另外无条件执行
`Certificate.directGoalSteps(trace, proof.target)` 全覆盖检查，因此既不能
跳过步骤，也不能附加与目标无关的合法步骤。

分卡保持完整时序和可读性：

- 每卡 2–3 个 primitive，最后一张包含上界与填格，必要时再带入其前一条
  直接关系。
- 目标格只能由最后一张确定；前卡不得提前写出目标。
- 跨卡共用的多格原子固定配色，单格原子固定字母，字母在 Writer 内跨卡
  稳定；已知旗保持原生旗。
- 画出行列关系时保留原生整行整列框，引用线索时保留线索序号。
- 标题直接写结论，正文使用“雷、空、相同、去掉、至多”等朴素措辞；
  不使用算式、“联立”、抽象配额词或内部占位符。
- 超过当前固定 8 种区域配色，或原子数无法完整分成 2–3 个一卡时，
  View 明确拒绝，不拆掉步骤、不退回单卡、不静默忽略。

## 真实无 options 默认搜索的原例与推广

### 原盘

冻结记录 `normal:B:5x5/[B]5x5-10-12072@r14`，原始结果第 276 行。输入只
授权线索 `(19, 2)`、`balance` 和目标格 `7`，没有总雷数。

真实入口 `Prover.proveHint(input)` 不带 options 找到：

```text
count.source → b.line-difference → count.compare →
b.line-difference → count.compare → n.difference-upper-bound → count.fill
```

共 7 个 primitive、2 次 `count.compare`，渲染 3 卡：

```text
[0,1]      A、B与橙区的雷数相同
[2,3]      B、蓝区恰有 2 颗雷
[4,5,6]    A为空
```

目标 `A=cell7` 只在最后卡确定为空格；`[13,14]` 与 `[23,24]` 的配色跨卡
稳定，`B=cell12` 的字母也跨卡稳定。

### 改变关键条件的推广

冻结记录 `normal:B:5x5/[B]5x5-10-12038@r2`，原始结果第 570 行。它使用
两条彼此独立的真实授权线索 `(0,1)` 与 `(23,1)`，默认链必须做 3 次
`count.compare`，最终填出两个空格，而不是只填一个目标格。

真实入口 `proveHint(input)` 不带 options 找到：

```text
count.source → count.source → count.compare → b.line-difference →
count.compare → b.line-difference → count.compare →
n.difference-upper-bound → count.fill
```

共 9 个 primitive、3 次 `count.compare`，渲染 3 卡：

```text
[0,1,2]   蓝区与橙区、紫区的雷数相同
[3,4,5]   A、B与C、紫区的雷数相同
[6,7,8]   A、D全为空
```

依赖图检查确认全部 9 步都进入最终 `A、D` 填格；3 次比较分别引用此前已
发表关系，没有任何一次只是名称相同或孤立放在链中。多格原子 `[1,6]`、
`[17,18,19]`、`[22,24]` 跨卡固定同色，目标 `A=cell10` 只在最后卡确定。

两例的标准入口验证：

```text
node hint-tool/check_pattern.js \
  b5-render-source-ledger-original \
  b5-render-source-ledger-promoted
```

结果：

```text
PASS b5-render-source-ledger-original · 7 primitives · 3 cards
PASS b5-render-source-ledger-promoted · 9 primitives · 3 cards
```

## 严格读取器与拒绝测试

`canonicalData` 在 `Certificate.verifyProof` 收到 proof 之前逐层拒绝：

- 非普通原型、自定义原型、Date/Map/TypedArray 或其他 exotic 对象；
- symbol、函数、非字符串键、非枚举或非数据属性、自定义
  writable/configurable 描述符；
- 数组空洞、额外 `undefined` 字段、隐藏字段或 symbol 字段；
- `-0`（与 `0` 使用 `Object.is` 严格区分）。

`checkedTrace` 始终先运行完整 `Certificate.verifyProof`，再对调用方传入的
trace 用递归 `same` 逐字段比较：精确原型、`Reflect.ownKeys` 顺序、完整
descriptor、访问器引用和 `Object.is` 值全部一致才接受。partial、额外
字段、重排、children、imports、assumptions 或伪造 trace 均拒绝。

每个标准 fixture 实际执行 `checkStrictRejections`；其中同时做了：

- 原 proof 必须由公共 Certificate 重放，再由 View 自身重放并覆盖全部
  primitive。
- 只在末尾追加、以及只在最后填格前插入的合法 `b.line-difference`，
  即使公共 `Certificate.verifyProof` 通过，也必须被 View 以“多余步骤”
  拒绝。
- 把 `count.compare` 的 signs 改成会使某格系数达到 `±2` 的取值，公共
  Certificate 与 View 都拒绝；改 compare 结论正文也由两者拒绝。
- `checkLedgerCompare` 边界测试接受 3 前提 `[1,1,-1]` 与不相交关系的
  反向比较，拒绝 lengths/取值不符、count 非 exact、结论正负组或 value
  不符。

没有增加任何 Audit 豁免。Audit 只有在公共 HTML/text 实际渲染成功、
卡数与严格 View 一致且证明重放通过时才给出
`verified-simple-candidate`。

## 公共产物与有界验收

父层公共产物由独立脚本生成，位置：

- 生成脚本：
  `/home/cgf/文档/GitHub/14msv-proof-scan-data/build-b-ledger-parent-public.js`
- JSON：
  `/home/cgf/文档/GitHub/14msv-proof-scan-data/b-ledger-parent-public.json`
- HTML：
  `/home/cgf/文档/GitHub/14msv-proof-scan-data/b-ledger-parent-public.html`
- manifest：
  `/home/cgf/文档/GitHub/14msv-proof-scan-data/b-ledger-parent-public-manifest.json`
- patch：
  `/home/cgf/文档/GitHub/14msv-proof-scan-data/b-ledger-parent-public.patch`

脚本真实无 options 搜索四条 fixture（旧两条回归与新的原盘/推广），并只对
670 条冻结 proof 做公共 Certificate、HTML、text、Audit 重放。HTML 嵌入
`9a5be74` 提交版 `hint-tool/index.html` 样式；JSON 保存四条真实搜索的
proof/trace/完整公共 HTML/text/Audit，以及 670 条的逐条公共分类。

最短验收命令（在独立快照中运行）：

```text
node hint-tool/pattern_cases/b5-render-source-probe.js
node hint-tool/check_pattern.js b5-render-source-ledger-original b5-render-source-ledger-promoted
```

父层把 B 文件集成到 `9a5be74` 并提升 Audit 卡计量版本时再跑生产默认入口。
本 snapshot 没有修改共享 Audit；当前快照基准的
`CARD_METRIC_RENDERER_VERSION=30`，父层集成后应递增为 31，避免读取旧卡
计量缓存。

## 修改文件与停止点

快照相对 `9a5be74` 只修改/新增：

- 修改 `hint-tool/proof_balance_source_chain_view.js`
- 修改 `hint-tool/pattern_cases/b5-render-source-support.js`
- 修改 `hint-tool/pattern_cases/b5-render-source-probe.js`
- 修改 `hint-tool/pattern_cases/b5-render-source-cohort.json`
- 新增 `hint-tool/pattern_cases/b5-render-source-ledger-original.js`
- 新增 `hint-tool/pattern_cases/b5-render-source-ledger-promoted.js`
- 修改 `docs/b5-render-source-review.md`

未改数学 checker/search/registry/Certificate/shared Algebra/Audit/pages，
未提交、未运行浏览器、未更换盘面、未重扫冻结队列或既有 852 条回归。
