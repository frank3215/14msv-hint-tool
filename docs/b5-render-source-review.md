# B5 完整来源链图卡复核

本 View 只处理冻结 B5 的渲染错误，不改 checker、search、数学规则、registry、共享 Algebra、Audit、旧 B View 或页面。冻结数据来自
`14msv-proof-scan-data/frozen-replay-5fd42c8-cohort/runs/B-5/results.jsonl.gz`，共 2215 条：
852 条 `replayed`、693 条 `no-proof`、670 条 `error`。下表只统计 670 条错误。

## 完整链分类与固定范围

670 条原始错误按第一次抛出的视图错误分为：

| 原始错误 | 总数 | 本 View 接收 | 保留未解 |
| --- | ---: | ---: | ---: |
| `b.line-difference` | 631 | 563 | 68 |
| `b.equal-line-floor` | 31 | 31 | 0 |
| `count.compare` | 7 | 0 | 7 |
| 整行整列引用错误（`column` 未正规化） | 1 | 1 | 0 |
| 合计 | 670 | 595 | 75 |

本 View 只接收以下 11 个来源族。按原始 primitive 的精确拼写展开是 12 条完整链（旧式总雷 `source` 与普通线索来源 `count.source` 单列），每个 primitive 必须按表中的完整顺序出现一次；没有通配、跳过或兜底分支。595 条接收记录实际写出 618 张卡：572 条单卡、23 条双卡。

| 完整链 | 条数 | 卡数 | 卡面中实际写出的上下界或比较 |
| --- | ---: | ---: | --- |
| `b.line-difference → n.difference-upper-bound → count.fill` | 409 | 1 | 两线雷数相同，去掉共同格后比较各自旗数与余下未知格；一侧没有未知格时，线差正文已经直接推出另一侧为空。upper 与 fill record 仍完整保留在同一张卡里，不再重复“上限步骤”或“因此” |
| `count.source → b.line-difference → count.compare → n.difference-upper-bound → count.fill` | 50 | 1 | 线索给出一组精确雷数，线差给出两线独有格的雷数差；去掉两式共同格后得到新的差，再把一侧格数上界与差值对照，推出另一侧至多 0 颗 |
| `b.line-difference → count.source → count.compare → n.difference-upper-bound → count.fill` | 33 | 1 | 同上，前两条事实次序相反；正文按公开 trace 的次序逐步写出线差、线索精确数和比较结果 |
| `b.line-difference → b.line-difference → count.compare → n.difference-upper-bound → count.fill` | 2 | 1 | 两条线差各自写出独有格差值，再去掉共同格合并差值；格数上界与合并差对照后得到零上界 |
| `b.line-difference → group-parity.combine → group-parity.tight → count-fill` | 49 | 1 | 线差已经直接定出目标格为空或为雷；奇偶与紧界 record 仍按完整链进入同一张卡，但不重复“奇偶步骤／紧界步骤”的机器话术。必要奇偶说明只保留在真正需要多组相消的族中 |
| `count.source → b.equal-line-floor → count.fill` | 19 | 1 | 用正向标量上界说明 `[B]` 全行全列同数：n 条线每条一雷（或每条至多 `floor-1` 颗）合起来只有多少颗，而这些格已经有更多雷，所以每条至少 `floor` 颗；随后按目标线已有旗与剩余未知格直接填格 |
| `source → b.equal-line-floor → count.fill` | 10 | 1 | 同上；`source` 只来自冻结 `evidence` 明示授权的总雷数，图卡直接说明当前未知格共有多少雷 |
| `count.source → b.line-difference → n.difference-upper-bound → count.remainder → count.fill` | 9 | 2 | 先由线差与单格容量得到某组上界；第二卡把总数与该组上界对照，明写去掉上界组后剩余格至少多少雷，填格结论已经在前句写出，不再追加“因此” |
| `count.source → b.line-difference → n.difference-upper-bound → count.project → count.remainder → count.fill` | 8 | 2 | 先把整组上界缩到可见子组，再把子组上界从线索总数中对照扣除，写出剩余至少要放几颗并填满。两张卡通过 reserved 固定同一组格的颜色：project 子组始终为蓝区，另一侧始终为橙区，跨卡不换色 |
| `count.source → b.line-difference → n.difference-upper-bound → count.remainder → b.line-difference → bool.difference-implication → bool.cover` | 2 | 2 | 第一卡由总数减上界得到某组至少 1 颗；第二卡直接写“目标与蓝区雷数相同、蓝区有雷时目标也必须是雷”，由正下界推出目标为雷。implication record 仍完整在卡内，不写“条件步骤” |
| `count.source → b.line-difference → group-parity.combine → group-parity.tight → count.compare → n.difference-upper-bound → count.remainder → count.fill` | 2 | 2 | 第一卡是真正需要多组奇偶的族：写出线索计数的偶奇、线差关系的偶奇、共同格可去掉及目标奇偶，再由 0／1 的取值定值；第二卡写比较、上界、剩余下界和填格，填格结论不重复 |
| `count.source → b.equal-line-floor → b.equal-line-floor → count.sum → count.remainder → count.fill` | 2 | 2 | 第一个 floor 用正向标量上界写出下档总数与已知雷数的对照；第二个复用同一前提并链接同数性质，分别写出两条目标线的下界后用互不重叠格组合并；剩余卡直接写出剩余至少 1 颗并定值 |
| 合计 | 595 | 572 单卡 + 23 双卡 | |

剩余 75 条全部含至少两次 `count.compare`，属于多轮相消网络。其中 68 条在一次比较已经成立后，因完整链不在上表白名单而拒绝；另外 7 条在某一 `count.compare` 处就不满足“两条前提直接去掉共同格得到公开结果”的可读形式。这些记录需要额外的组关系账本，本轮保持未解，不把累计相消冒写成一次相减，也不启用旧内容兜底。

## 逐族文字规则

所有 595 条均经公共 `ProofWriter` 生成：

- 单格结论直接写「A为空」或「A是雷」，标题也使用同一结论；不再写“绿框 A”“A 中／里的雷”或“A 共有 1 格”。
- 多格结论统一写「蓝区全为空」或「蓝区全是雷」，同一结论组只用一种区域颜色，不逐格加字母；已知雷保持原生旗。
- 每条被引用的线索显示公共序号；每个行差步骤的两条线、每个 floor 步骤的全部覆盖线与目标线都实际画出原生行列框，并以方位词辨认同向线。
- 线差卡先写 `[B]` 的两条线雷数相同，再写共同格如何同时计入两边、各自独有格的旗数是否相同，以及去掉旗后余下未知格的雷数关系。两边都没有未知格、只剩一边时可数出 0 颗的情况，也会把“余下未知格雷数相同或相差多少”与“另一边只能是 0”完整对照。
- 上界卡只在确实还需要容量比较时出现，直接接着前一句关系写另一侧实际有几格、全放雷最多也只有几颗，最后写出目标组至多几颗或直接为空；若前一步已经给出同一零上界，只保留数学链 record，不重复“前面的比较已经确定”或“上限步骤写成”。
- 剩余卡先并列写出整组雷数与所去子组的上界，再明确写“对照前面的总数和该组的上限”，并说出剩余几格里至少要有几颗雷，最后才写全雷或单格为雷。
- 线差已经直接定出单格雷／空时，奇偶与紧界 record 仍进入同一张卡并保持完整重放覆盖，但正文不再出现“奇偶步骤／紧界步骤”。必要奇偶语句只保留在 `source-line-parity-compare-remainder-fill` 这种必须相消两组奇偶的族里，并用“线索计数／两条线的同数关系／这一格只能放 0 或 1 颗”直接说明。
- cover 卡直接写正下界、等雷数关系与“蓝区有雷时目标也必须是雷”，推出目标为雷；不写“条件步骤把……列成”。
- floor 卡采用正向标量上界，不假设再矛盾，也不直接报出 `ceil`：正文写「[B]要求所有横行、竖列的雷数相同。n 条线每条一雷（一般下档为 `floor - 1`）合起来只有若干颗，这些格已经有更多雷，所以每条至少 `floor` 颗」。n、下档和已知雷数都从 record 计算。每次 floor 都通过当前 Wiki 条目 `api.wiki('b-equal-line-floor', '所有横行、竖列的雷数相同')` 形成真实链接，并继续写出目标线已有几旗、还剩哪几格、还至少需几颗；第二个 floor 共用前提时复用同一结论但保留自己的目标线。
- 所有由 upper、floor、remainder、cover 已经写出目标定值的卡，不再追加“因此……”；`count.fill` record 仍完整保留在 `recordIndices` 中并接受逐 primitive 校验。
- `source-line-project-remainder-fill` 的两张卡把 project 子组固定为蓝色、剩余组固定为橙色；同一批格跨卡使用同一颜色，读者可直接按本图配色对应。
- 禁用空泛或内部说法（名额、容量、枚举、联立、反证、分类、假设、坐标、矛盾、份雷、计数扣减、容纳、地板、交点、非交点等）以及未完成占位符；证明不要求读者列算式。

## 670 条逐条外置分类

[`hint-tool/pattern_cases/b5-render-source-cohort.json`](../hint-tool/pattern_cases/b5-render-source-cohort.json) 冻结了全部 670 条 `status=error` 记录的公开 View 分类结果，`schemaVersion` 为 1。每条记录包含：

- `resultLine`、`inputLine`、`id`、`proverInputSha256`：冻结文件中的定位与原始输入身份；
- `originalError`：原 B5 渲染失败的首次错误类别；
- `chain`：公共 `Certificate.verifyProof` 重放得到的完整 primitive 顺序；
- `status`、`classification`：公开 `View.classify` 的接收/保留结论与族名；
- `cardCount`、`cards`：实际 Writer 卡数及每张卡承载的 `recordIndices`；保留未解的记录写 `null` 和空数组；
- `reason`：保留未解的具体原因，接收记录为 `null`。

探针每次都对全部 670 条冻结 proof 重新调用公共 `Certificate.verifyProof`，再把完整 trace 交给公开 `View.classify`，并与外置 JSON 做完整深比较。接收记录另调用 `View.render`，核对实际卡数、连续 `recordIndices`、每个 primitive 恰好使用一次、盘面 `before/after`、线索序号、原生行列框、区域颜色和上述文字要求。该批量探针不调用 `Prover.proveHint`，不会重跑 670 次慢速默认搜索。

## 旧 B View 为什么没有接住

对 670 条冻结 proof 各调用一次公共 `Certificate.verifyProof`，再把完整重放 trace 交给现有五个 B View。五个 View 的接收数都是 0；`proof_balance_parity_view.js` 还在一条合法的 `kind: "column"` 线参数上抛出了“图卡整行整列引用无效”。原因分别是：

- `proof_balance_count_view.js` 只识别它按引用关系拼出的少数基本零差／上界形状，不识别本轮的奇偶收紧、同线地板、投影、剩余下界与连续多次比较。
- `proof_balance_line_fill_view.js` 要求比较前已经有一条整行或整列完全定格，再排空另一条线。B5 这 595 条都是从尚未定格的两条线取差，没有这个前提。
- `proof_balance_parity_view.js` 固定为一种 8 步、目标为雷、两条同向线配成单格与两格奇偶组的形状，且直接把原始 `column` 交给只接受 `col` 的公共 Writer。它既接不住 49 条四步奇偶链，也会在合法列参数处失败。
- `proof_balance_equal_line_floor_view.js` 需要最终目标为雷、恰有一个 `b.equal-line-floor`，并在其后单独出现 `count.remainder` 到单格的链，还设了线数与点数上限。B5 的 29 条直接由 `source → floor → fill` 收束，另有 2 条是双地板合并；两者都不在它的形状内。
- `proof_balance_difference_fill_view.js` 固定为六步且数值很窄的 `source → line → upper → project → remainder → fill`，并要求整线已定、单格目标为雷。它接不住本轮的通用投影例，也不覆盖没有 `project` 的九步族。

因此新 View 独立读取公开重放，不改旧 View。父代理接入时先让新 View 尝试完整的行差／同线地板链；其余不含 `b.line-difference` 或 `b.equal-line-floor` 的旧 B 证明仍由原入口接管。

## 新 View 的严格边界

`hint-tool/proof_balance_source_chain_view.js` 不包含 checker、search、registry 或 dispatch。每个公开读取入口先调用 `Certificate.verifyProof(structuredClone(proof))`，只有在公共重放成功时才继续。调用者若提供完整 trace，View 再对它与同次公共重放生成的规范 trace 做递归全字段比较，规则与 P/X/M 严格读取器一致：

- 基本值用 `Object.is`，因此 `-0` 与 `0` 不等；
- 对象原型必须完全相同，只接受 `Array.prototype` 数组与 `Object.prototype` 普通对象；Date、Map、TypedArray、数组子类、无原型对象和自定义原型实例一律拒绝；
- 用 `Reflect.ownKeys` 检查有序自有键集合，数组的索引、`length`、额外字符串键、不可枚举键、symbol 和 hole 都必须与规范 trace 一致；额外 `extra=undefined` 也不能漏过；
- 每个属性比较完整 descriptor：`enumerable`、`configurable`，数据属性再比较 `writable` 和值，访问器属性比较 `get`／`set` 身份且不触发求值；把数据属性改成只读、不可配置或访问器都会被拒绝；
- 省略 `supplied` 时只使用同一次公共重放产生的 trace，不接受片段、额外步骤或从其他证明导入的事实。

父代理反审核另发现原 proof 的 imports、assumptions、steps 数组装饰和根属性描述符会被公共重放规范化掩盖。现已在克隆前复用 L 完整读取器的普通数据约定，递归检查原型、数组字段、属性描述符和负零；访问器与循环对象在求值或克隆前拒绝。原盘与推广例共同覆盖 14 个新增原始证书变异。supplied trace 的严格比较继续独立保留。

读取器另外检查：

- 根作用域、v2、direct、`balance:true`、目标、初始盘面、授权线索，以及不含 import、assumption、分支或混合规则；
- 目标依赖必须覆盖 trace 的每个步骤；完整链必须精确落在 11 种白名单之一，每张卡的 `before`、`after` 与首尾 primitive 的完整状态一致；
- `count.source` 只使用当前授权线索的八邻未知格并扣除已有旗；旧式 `source` 只在 `proof.total` 存在、前提直接写 `total`、`rule.from` 恰为 `[{kind:"total"}]` 且总雷数扣除已有旗后仍落在未知格数内时才成立；其余 585 条不使用总雷数；
- 共同格只按公开的两组关系相消；奇偶只接收一或两条已公开组，并明确写出共同格为什么可去掉；
- 填格只接收当前未知格上确实被上限排空或被下界填满的整组结论，不把“至多”或“至少”外推成定值。

## 标准原例与改变条件的推广

标准原例是 `normal:B:5x5/[B]5x5-10-7172@r6`，完整链为
`b.line-difference → n.difference-upper-bound → count.fill`，一张卡，标题「A为空」。
两条线共享一个未知格，两边各有一旗，另一侧没有余下未知格，所以共同格只能是空。

推广例 `balance:line-upper-fill:6x6-parallel-rows-two-empty` 改变了行方向和格数：两条平行横行没有共同格，两边各有三旗，线差证明两行余下未知格的雷数相同，其中一行已无未知格，所以另一行余下两格全空。最终变化是两格全空，使用同一区域颜色「蓝区全为空」，没有把两格画成额外字母。删掉第一条线的一面旗后，公共入口在同一 `b.line-difference` 处拒绝旧证书。

实际命令与期望结果：

```text
node hint-tool/check_pattern.js b5-render-source-original b5-render-source-promoted
PASS b5-render-source-original · b.line-difference → n.difference-upper-bound → count.fill；关键前提移除后拒绝 b.line-difference
PASS b5-render-source-promoted · b.line-difference → n.difference-upper-bound → count.fill；关键前提移除后拒绝 b.line-difference
```

支持脚本对原例的完整 trace 做逐项拒绝：顶部字段 scope、version、status、target、before、assumed、after、finish、imports、assumptions、children、未知字段，以及步骤的 index、scope、version、前后状态、reads、refs、premises、facts、provider、variant、trust、children 和 step；另拒绝缺步、重复步、换序、残缺 certificate、分支、根 imports、根 assumptions 和篡改结论。严格比较还以真实拒绝例覆盖 `target.value = -0`、只读 descriptor、不可配置 descriptor、返回值相同的访问器 descriptor、重排自有键；以及数组额外 `extra=undefined`、额外不可枚举字段、把已有数组索引改成不可枚举、额外 symbol、hole、嵌套步骤数组上的同类变异，以及自有字段相同但原型为自定义对象、null 原型、Date、Map 或 TypedArray 的伪造 `finish`。测试还向原 proof 追加一条本身能通过公共 `Certificate.verifyProof`、但没有进入目标依赖的合法 `b.line-difference`，确认 View 以“完整链含有未进入目标证明的多余步骤”拒绝。

## 670 条冻结完整重放

单次批量探针不重新运行 670 次慢速 `Prover.proveHint`。它逐条读取冻结原始输入与 proof，核对 `N`、`rows`、`target`、授权线索和 `total` 后，再调用公共 `Certificate.verifyProof`，把生成的完整 trace 显式交给新 View 的公开分类与渲染入口。595 条接收记录逐卡核对 HTML 盘面等于 trace 的 `after`，并核对行列框、线索序号、原生旗、区域颜色、标题、禁用措辞、floor 的正向标量对照与 Wiki 链接、project 跨卡固定配色。75 条拒绝记录核对每条都至少含两次 `count.compare`，且只由上述两个明确原因拒绝。全部结果再与外置分类 JSON 做完整深比较。

最短验收命令（真实无 options 默认搜索、严格拒绝测试、670 条公共重放与外置清单都在其中）：

```text
node hint-tool/pattern_cases/b5-render-source-probe.js
PASS production find normal:B:5x5/[B]5x5-10-7172@r6 · default no options · 3 primitives · 1 card
PASS production find balance:line-upper-fill:6x6-parallel-rows-two-empty · default no options · 3 primitives · 1 card
PASS frozen B5 complete replay · 670 error records · 595 accepted / 75 multi-compare unresolved
PASS frozen source cohort manifest · hint-tool/pattern_cases/b5-render-source-cohort.json · 670 records match public View classification and card counts
accepted cards · {"1":572,"2":23}
accepted families · {"line-upper-fill":409,"line-parity-fill":49,"source-floor-fill":29,"line-source-compare-upper-fill":33,"source-line-compare-upper-fill":50,"source-line-remainder-fill":9,"source-remainder-implication-cover":2,"source-line-project-remainder-fill":8,"double-floor-remainder-fill":2,"source-line-parity-compare-remainder-fill":2,"two-lines-compare-upper-fill":2}
source error kinds · {"b.line-difference":{"accepted":563,"rejected":68},"b.equal-line-floor":{"accepted":31,"rejected":0},"count.compare":{"accepted":0,"rejected":7},"line-reference":{"accepted":1,"rejected":0}}
rejections · {"多次 count.compare 相消网络需要额外的组关系账本，本轮保留未解":68,"count.compare 没有给出两个前提去掉共同格后的直接关系":7}
```

## 父快照公共接线审核

主工作树的共享 `proof_algebra_view.js`、Audit、页面和公共发散入口仍保持未改。本轮从提交 `a19915a` 用 `git archive` 建立新的独立 `/tmp` B-only 快照，只把本轮 B 文件复制进去，并在该快照内接线 Algebra、Audit 与 `index.html`、`index-friendly.html`。新 View 在 Algebra 中先尝试；它明确拒绝时保留错误，不能让旧 B View 或通用卡吞掉。Audit 同样先尝试新 View，并在快照内提升其 `CARD_METRIC_RENDERER_VERSION`。

该快照只执行有界真实默认搜索 13 条：两条标准 fixture 与每个接收族一条冻结原输入。13 条均由 `Prover.proveHint(input)` 无 options 找到证明，再由公共 `Certificate.verifyProof` 重放，并通过公共 HTML、公共 text 与 Audit。冻结的 670 条只做公共证书重放、公共 HTML/text 与 Audit 分类，结果是 595 条 `verified-simple-candidate`、75 条 `unreviewed`，没有例外放行。既有 852 条 `replayed` 的公开回归已在上轮快照验证为 852/852；本轮文字与严格读取器只作用于新 B View，按有界任务说明未重复跑该回归，也不把旧结果写成新跑结果。

父验产物保存在数据目录的 `b-source-parent-public.html`、`b-source-parent-public.json`、`b-source-parent-public-manifest.json` 与 `b-source-parent-public.patch`。HTML 原样嵌入 `a19915a` 提交版 `hint-tool/index.html` 样式；JSON 记录 13 条真实默认代表的完整 proof/trace/公共 HTML/text/Audit，以及 670 条冻结错误的逐条公共重放分类。Patch 相对 `a19915a` 只含本轮 11 个文件，并在干净归档目录中实际应用核验。

## 修改文件与停止点

- 新增 `hint-tool/proof_balance_source_chain_view.js`
- 新增 `hint-tool/pattern_cases/b5-render-source-support.js`
- 新增 `hint-tool/pattern_cases/b5-render-source-original.js`
- 新增 `hint-tool/pattern_cases/b5-render-source-promoted.js`
- 新增 `hint-tool/pattern_cases/b5-render-source-probe.js`
- 新增 `hint-tool/pattern_cases/b5-render-source-cohort.json`
- 新增 `docs/b5-render-source-review.md`

主工作树未改共享接线或其他文件，未提交，未运行浏览器，也未重跑全部慢速 B 默认搜索或既有 852 条回放。75 条多轮 `count.compare` 相消链保持未解决；父代理可按快照 Patch 接线并审图。
