# `bool.unique-intersection` 严格完整可读 View 与私有集成审查

## 1. 私有快照与改动边界

- 稳定私有快照：`/tmp/14msv-unique-intersection-integration-1798175794`
- 当前基线：`f0bb940cc43cd9a43035a1cf3b4b88c2bd6d1104`（已含 M View v3）
- 共享 Main `/home/cgf/文档/GitHub/14msv-hint-tool-proof-scan` 未写入。
- 原 unique 私有快照 `/tmp/14msv-unique-intersection-view-1798173139` 未修改。
- 新快照从 `f0bb940` 干净导出后，只重放本项所需的 unique 接线；没有整文件覆盖共享基线。
- 相对 `f0bb940` 恰好 11 个文件变化，其中 6 个新增、5 个接线修改：

```text
新增：
hint-tool/proof_unique_intersection_chain_view.js
hint-tool/pattern_cases/unique-intersection-readable-original.js
hint-tool/pattern_cases/unique-intersection-readable-promoted.js
hint-tool/pattern_cases/unique-intersection-readable-support.js
docs/unique-intersection-readable-review.md
docs/unique-intersection-wiki-fragment.html

接线修改：
hint-tool/proof_algebra_view.js
hint-tool/scan_proof_audit.js
hint-tool/index.html
hint-tool/index-friendly.html
hint-tool/proof-wiki.html
```

共享数学实现、`proof_certificate.js`、注册表、搜索器、`proof_render.js` 和 M View
`proof_weighted_group_bounds_view.js` 均未修改。M 页面接线保留
`proof_weighted_group_bounds_view.js?v=3`。Audit 缓存版本由 34 升为 35；两个页面在
Algebra 前加载 unique View，并把 Algebra 版本由 163 升为 164。

## 2. 支持范围与数学

本版选择**严格完整的单算子证明**作为支持范围：

```text
v2 / mode=direct / root direct
  无 imports、assumptions、children
  根节点恰好 1 个 operator 步骤：bool.unique-intersection
  前提至少 2 条，全是直接的 total 或实际最小 evidence 授权的 clue
  无 bound/prop 中间计数前提
```

`source -> bool.unique-intersection`、`count.source -> bool.unique-intersection`
等前缀形状不由本 View 放行，继续交给各自已有的可读 View 或保持未审。本版没有按
关卡号、规模、坐标或朝向匹配，也不从盘面上补入最小 evidence 之外的线索或总雷数。

数学直接调用公共 `Composition.uniqueIntersection(facts, v)`。`facts = [whole, ...parts]`
中的整个格组与局部格组数量可变；每个局部格组都是整体格组的子集，并且每个局部格组
至少包含一个目标值（雷或空）。

- `v=0`：整体格组中恰有一个空格；所有局部格组都至少包含一个空格，因此唯一空格必须
  落在交集。交集只有一格时直接定它为空；交集外的整体格全为雷。
- `v=1`：整体格组中恰有一颗雷；所有局部格组都至少包含一颗雷，因此唯一雷必须落在
  交集。交集只有一格时直接定它为雷；交集外的整体格全为空。
- 交集多格时，只确定交集外的相反值和交集内的候选范围，不逐个猜交集内哪一格。

## 3. 严格读取、重放和覆盖

公开入口 `renderChain`、`render`、`html`、`text`、`inspect`、`analyze` 每次调用都
自行执行一次公共 `Certificate.verifyProof`。读取顺序如下：

1. **克隆前检查原始 proof**：递归检查普通对象原型、数组原型、精确字段、数据描述符、
   可枚举/可配置/可写属性；拒绝 accessor、Symbol、非枚举字段、数组空洞、数组附加
   属性、typed array、`Date`、函数、`undefined`、`NaN`、无穷值和 `-0`。
2. 原始数据通过后才 `structuredClone`，再要求公共 `Certificate.verifyProof` 成功并
   返回完整 trace。
3. **传入 trace 同样先做原始描述符检查**，再与公共完整 trace 做字段、原型、描述符、
   数组和值的严格比较；缺字段、多字段、数组附加属性、typed array、原型变化和键序
   变化均拒绝。
4. 检查闭合根证明：仅 `version=2`、`mode=direct`、无其他规则、无导入/假设、根恰一
   步骤、步骤无 children，且 `directGoalSteps(trace, target)` 恰为 `[0]`。
5. **独立重算前提和读取记录**，不以 `entry` 自报内容为事实来源：
   - `total` 由 `proof.total`、全部未知格和已知旗重算；
   - `clue` 由授权线索值、八邻未知格和邻格已知旗重算；
   - `proof.total` 与 total 前提一一对应，`proof.clues` 与实际最小 evidence 及当前步骤
     引用完全一致，拒绝未使用或授权外的线索；
   - 按公共检查器的前提顺序重算 `facts`、`premises`、`reads`、`refs`、`before`、
     `after`、provider/variant/trust 和根状态。
6. **独立重算交集**：调用公共 `Composition.uniqueIntersection`，要求全部根 claims 与重算
   `items` 逐格、逐值、按序恰好一致，编号从 1 连续。公共 C 只要求 claims 是重算结果的
   子集；本 View 额外拒绝漏掉任何非目标 claim、错值、重复或换序。目标格必须在该完整
   列表中且值等于 `proof.target.value`。
7. 逐条根 claim 必须以独立字母结论在标题和正文按根序显式出现，恰好公布一次；最终
   盘面只写入这些根 claims，不越权改写已有旗、安全格或其他未知格。

### 实际 Audit 输入绑定与防豁免

两参数公开接口 `View.renderChain(proof, trace)` 保留兼容，`analysis.inputBound=false`。
公共 Audit 必须传实际输入：`renderChain(proof, trace, { input })`。绑定检查核对：

- `N`、`rows`、目标 `{cell, value}`；
- 实际输入最小 `evidence` 中全部 `clue` 的 `(cell, value)`；
- 实际输入最小 `evidence` 中的 `total` 及 `input.total`（若存在）；
- `proof.clues`、`proof.total` 与上述外部证据逐项一致；
- 实际输入启用的范围外规则必须为零。

Audit 只有同时看到一张卡、一个 item、`recordIndices` 与 `card.recordIndices` 恰为
`[0]`、`items[0].entries` 恰为 `[0]`、`cardCount===1` 且 `inputBound===true`，才把
唯一 record 加入 `checked-readable-relation:bool.unique-intersection`。没有按算子名
blanket 豁免；完整 View 失败时仍走原有 `unknown-operator` 或 `invalid-proof`。

## 4. Pauli 反审计与最终缺陷修复

### 9839 真三来源推广改为 `cell3=0`

`unique-intersection-readable-promoted.js` 使用既有 `test_unique_intersection.js` 的 9839
盘面，目标改为 `{cell:3, value:0}`。冻结输入 SHA-256 为
`a8bfc5ce37c7517e5fb6735fe329c38c712b21dbb357cf31d0f7fa60a755fae6`，最小 evidence
SHA-256 为 `fa0cebe44806ecce07f549b08a0b5be719252da5106ef74e37f8deb5c6090c67`。

真实无 options `P.proveHint(input)` 命中一条 `bool.unique-intersection`，实际前提顺序为
`total + clue7(4) + clue9(1)`，推出六条结论：
`cell0=雷, cell1=雷, cell2=雷, cell3=空, cell4=雷, cell5=雷`。

删去三条来源中的任意一条：

- `Composition.uniqueIntersection` 不再确定目标 `cell3`；
- 真实无 options 默认搜索失败，不能用两条来源证明 `cell3`。

同一无 options 入口也对 9839 的 `cell0..5` 六个目标分别找到并重放证书，均输出同一份
完整六条 claims，证明目标不是靠 `cell0` 的偶然恒值。

### 证据边界负例

- T7 冻结证据 `clue13=2 + total20` 的目标是 `cell4=雷`。把总雷数改成 19、目标翻成
  `cell4=空` 后，公共 C 仍接受自洽伪造，但绑定实际输入后 View 与 Audit 均拒绝，并记录
  `evidence-boundary-failed`。
- T7 夹带证据外的非冗余真实线索 `clue11=5`：公共 C 和不带输入的两参数 View 可接受
  自洽完整结构，但绑定 T7 冻结输入时 View 拒绝、Audit 为 `invalid-proof` 并带
  `evidence-boundary-failed`。
- 9839 夹带证据外 `clue8=2`：公共 C 接受，View 与 Audit 拒绝。
- 真实 `source -> bool.unique-intersection` 前缀公共 C 可回放，但本 View 明确拒绝；
  Audit 保持 `unreviewed`、含 `unknown-operator`，没有 `checked-readable-relation`。

### 不同来源的冗余 part 拒绝

对 `facts[1..]` 的每个局部 part 逐个删除并重算 `Composition.uniqueIntersection`。若删去
某个不同来源的 part 后，`common` 和 `items` 都不变，则该 part 对结论没有贡献，View
直接拒绝，错误信息为“第 N 个局部前提没有贡献”。因此：

- T7 夹带 `clue12=2` 即使被扩权输入授权，也因冗余被拒绝；Audit 不得按算子名放行。
- 9839 夹带 `clue8=2` 被拒绝。
- 9839 真推广的 `total + clue7 + clue9` 三个 part 均有贡献，不被该规则误伤。

### 文案与雷空对称

- 唯一雷统一写“一颗雷”，禁止“一个雷”；唯一空仍写“一个空格”。
- 当共同格等于全部整体格（`outside` 为空）时，不再输出悬空句“都不能是……”。
  单格直接收束为“所以 A 就是那个唯一的空格/雷”；多格只写“具体是哪一格还不能定”。
- `v=1` 雷向与 `v=0` 空向使用同一套推理结构；`v=1` 小模型输出“A 为空”，正文使用
  “正好只剩一颗雷”“至少有一颗雷”。
- 不再出现“名额、容量、扣除、枚举、反证、假设、联立、绿框、坐标”和算式。

## 5. 公共接线

- `proof_unique_intersection_chain_view.js`：UMD 暴露
  `HintProofUniqueIntersectionChainView`，Node 导出 `OP`、`handles`、`inspect`、
  `analyze`、`inspectTrace`、`renderChain`、`render`、`html`、`text`。
- `proof_algebra_view.js`：Node/UMD 在原有 View 列表末尾引入 unique View；只在完整
  渲染成功、恰一张卡且 `recordIndices===[0]` 时，供 `P.renderProofHtml` 与
  `P.renderProofText` 使用。
- `scan_proof_audit.js`：引入 unique View，将 `CARD_METRIC_RENDERER_VERSION` 升为 35；
  仅按上文完整 `[0]` 覆盖和实际输入绑定授予 `checked-readable-relation`。
- `index.html` 与 `index-friendly.html`：在 Algebra 前加载
  `proof_unique_intersection_chain_view.js?v=1`，加 `renderChain` 函数加载检查，把
  Algebra 版本升为 `v=165`，Render 升为 `v=108`；两页都保留 M 的 `proof_weighted_group_bounds_view.js?v=3`。
- `proof-wiki.html`：目录在 `[V]` 普通计数下加入
  `<a href="#unique-intersection"><small>[V]</small>　唯一空格或唯一雷必在共同格</a>`，
  正文使用同标题、同锚点 `unique-intersection`。没有独立 nav，也没有 `uiw-wiki` 宽度、
  字号或标题覆盖；只保留局部棋盘样式。
- `docs/unique-intersection-wiki-fragment.html`：纯正文 `<article>` 片段，无样式或独立目录。

Wiki 正文开头说明 `?` 是未定未知格、`空` 是已翻开安全格，并直接提出总雷数 1 和 2
时上方中格各是什么。两幅完整 3×3 对称盘分别展示 `v=1` 与 `v=0` 的 before/after；
蓝/橙括线表示两个数字 1 各自看到的两格，金色只标共同格，图例仅保留括线与金色共同格
3 项。正文概括了可变格组数量、大小、形状和重叠方式，并明确写出“唯一雷在其中则外面
全空；唯一空在其中则外面全雷”。

## 6. 验证与公开产物

唯一验收命令（在私有快照根目录运行）：

```bash
node hint-tool/check_pattern.js unique-intersection-readable-original unique-intersection-readable-promoted
```

最终结果：

```text
PASS unique-intersection-readable-original · bool.unique-intersection；关键前提移除后拒绝 bool.unique-intersection
PASS unique-intersection-readable-promoted · bool.unique-intersection；关键前提移除后拒绝 bool.unique-intersection
```

另外以 `node hint-tool/check_pattern.js m-k2-default-chain m-k2-default-chain-promoted`
核对 M v3 未受接线影响，两项均 PASS；没有重跑大型数学套件。

该命令内的 support 同时验证：

- 两个样本都由无 options 生产入口自行找到，公共 `Certificate.verifyProof` 全量重放；
- 每个公开 View 入口各调用一次 `Certificate.verifyProof`；
- 公共 `P.verifyProof`、`P.renderProofHtml`、`P.renderProofText` 与 Audit 均采用新 View；
- 原始数据/原型/描述符变异、supplied trace 严格比较、额外步骤/导入/假设/规则/
  children 拒绝；
- 公共 C 接受的真子集、漏非目标 claim、错值、乱序 claims 都被 View 拒绝；
- T7 与 9839 的输入边界、冗余 part、雷空量词、单格全包含文案和源前缀不豁免。

公开产物位于 `/tmp/14msv-unique-intersection-public-u1798/`：

- `verify-public.js`：无 options 生产入口、公共 C/HTML/text/Audit、3×3 模型和负例复核脚本；
- `summary.json`：汇总与产物索引；
- `t7-original.{proof.json,trace.json,audit.json,proof.html,proof.txt,card.json}`；
- `9839-promoted-cell3.{proof.json,trace.json,audit.json,proof.html,proof.txt,card.json}`；
- `9839-six-targets.json`、`9839-target3-minimality.json`；
- `wiki-3x3-total1.*`、`wiki-3x3-total2.*`、`wiki-3x3-models.json`；
- `symmetry-unique-mine.*`；
- `negative-cases.json`；
- `inputs/*.json`；
- `integration.patch`：相对 `f0bb940` 的 11 文件补丁；
- `hashes.sha256`：私有快照 11 个改动文件的精确 SHA-256。

公开复核结果：

- T7：`A是雷`，Audit `verified-simple-candidate`，renderer 35；
- 9839：`B是雷，C是雷，D是雷，A为空，E是雷，F是雷`，Audit
  `verified-simple-candidate`，renderer 35；
- 3×3 总雷 1：唯一模型 `[[0,1,0]]`，生产证明推出中间为雷、两侧为空；
- 3×3 总雷 2：唯一模型 `[[1,0,1]]`，生产证明推出中间为空、两侧为雷；
- 7 组负例全部按预期拒绝或收束：T7 total=19 翻转、T7 线索 11、T7 冗余线索 12、
  9839 线索 8、单格全包含空 `outside`、唯一雷“一颗雷”、源前缀不豁免。

剩余工作仅由父层完成最终文字/图审、浏览器视觉检查、生产合并与提交；本代理未操作浏览器。
