# [P] `p-segment-groups` 独立 View 与 Wiki 审查

## 交付文件

本次交付包含以下四个独立文件；按父审意见更新了 P View 的严格 trace 比较、support 拒绝用例、Wiki 片段及本审查文档：

- `hint-tool/proof_p_segment_groups_view.js`
- `hint-tool/pattern_cases/p-segment-groups-view-support.js`
- `docs/p-segment-groups-wiki-fragment.html`
- `docs/p-segment-groups-view-review.md`

没有修改冻结的 `hint-tool/proof_p_segment_groups.js`、该模块的四个 pattern/support、`proof_composition.js`、`proof_operators.js`、公共 `proof_algebra_view.js`、页面或 `proof-wiki.html`。没有提交，也没有使用浏览器。

## View 的完整重放边界

`proof_p_segment_groups_view.js` 是独立 UMD 模块，Node/CommonJS 导出 `View`，浏览器入口为 `HintProofPSegmentGroupsView`。导入它不注册或改写任何 Composition 算子、理论或默认 registry。

`View.readReplay(proof, trace)` 只接受完整的 v2 direct `[P]` 证明：

1. 证明必须带 `p: true`，不带全盘总雷数、竞争规则标志或子证明；`rows/facts/clues/target` 自洽。
2. 传入对象必须是完整的成功 `trace`，不是步骤数组或局部 trace；`status` 为 `proved`，`scope` 为 `root`，`imports`、`assumptions` 和子步骤都为空。
3. View 调用公共 `Certificate.verifyProof` 重算完整 trace，并要求传入 trace 与公共重算结果逐字段一致。比较不经过归一化或 JSON 序列化，而是递归比较 `Reflect.ownKeys` 的全部自有键、属性描述符和值：额外的 `undefined` 字段、数组自身附加字段、数组洞、非枚举属性或符号键都会使比较失败。普通对象必须是原型为 `Object.prototype` 或 `null` 的 plain 对象，空 `Date`、`Map` 等不能与空对象相等；typed array 还要比较构造器、长度和全部自有字段。所有克隆使用 `structuredClone`，不会擦除字段或改变类型。
4. 公共 `Certificate.directGoalSteps(trace, target)` 的依赖链必须恰好包含 trace 中每一条步骤。目标已证成之后附加的步骤即使能被公共 Certificate 重放，也因不属于目标依赖链而拒绝。
5. 每一步都须为 `provider: composition`、`variant` 等于实际算子、`trust: atomic`、零 children，前后盘面连续。View 用此前已发布事实重建 snapshot，再调用冻结的 `P.operators[op].check` 独立重算该步。
6. 步骤的声明前提 `step.premises`、重放列出的 `entry.refs` 与 `entry.premises[].ref` 必须逐项一致并指向已发布事实；`count` 前提携带的 `fact`、`p-segment-groups` 前提的事实均与发布内容一致。View 还核对声明的 `reads`、生成的 `claims/facts`、作用域及 `after` 状态。
7. 最后状态必须与证书最终状态一致，且目标格已得到证明中的值。

`View.analyze` 进一步只识别以下完整形状：

- `p.segment-groups-exact → bool.p-empty-segment-safe` 或 `bool.p-single-group-between-flags-mine`
- `count.p-nonzero-mine-bound → p.segment-groups-exact → bool.p-empty-segment-safe` 或 `bool.p-single-group-between-flags-mine`

它按当前盘面重算 `P.canonicalSegments`，逐段核对有序格集、`exact 0/1`、切口来源、占用依据和消费者结论。四原子均被覆盖：来源步骤可作三步链首步；段分配独立一步；空格/雷结论由两个薄消费者之一完成。若共享组合器以后生成更长的多段链，本 View 会返回 `null`，不会跳过或部分渲染。

## 图卡合并与索引覆盖

`View.render(proof, trace)` 只在整条 trace 已按上述规则重放后生成图卡。所有图卡都保持 `scope: root`、`role: derive`：

排空结论把来源、段组分配和排空合成一张以「A为空」为标题的结论卡。正文仍完整显示 P 数字数的是连续雷组、每一组雷至少有一颗雷、已知空/盘外如何切段，以及每条被保证有雷的段为何至少有一组。来源说明会交代来源线索的实际读数保证周围至少需要几颗雷，直接比较眼前已有雷与这个读数，说明未定格里仍有雷，而且这些未定格全在同一段里；随后明确说明这些不同段已经满足线索的全部雷组，所以其余分离段没有雷组，A 所在的分离段正是其中之一，因而 A 为空。这样既删掉“第一张已经说 A 所在段无雷、第二张再说 A 为空”的重复卡，也没有隐藏前面非显然的段组关系。

夹旗填雷结论保留两张卡。第一张得出“蓝区、橙区各恰有一组雷”或“蓝区恰有一组雷”，说明每个被保证有雷的段各恰一组；第二张再用同一段最前和最后的已有雷，推出中间一格接一格全是雷。这里第一张是独立且非显然的段组事实，第二张是另一种“两雷之间不能留空”的关系，分开两卡更易逐句核对，不把两层理由挤在同一正文里。

标题采用直述结论的朴实说法，例如「A为空」「A是雷」「蓝区恰有一组雷」「蓝区、橙区各恰有一组雷」「金区全是雷」，不使用“段分配”“预算”等做法或内部术语。单格结论标题严格写成「A为空」或「A是雷」；多格结论统一用同一色区和色区名，不逐格增加字母。多格分离段按环顺序用不同颜色区分；正文引用的单格已知雷也用字母；线索格显示原编号徽记。卡片经 `api.wiki` 链接到 `#p-segment-group-budget` 或 `#p-segment-group-between-flags`。

每张卡的 `recordIndices` 是它所解释的 trace 步骤下标；`card.proof` 同时记录 `atoms`、`conclusions`、外部 `premises`、`cardReferences` 和相同的 `recordIndices`：

- 原盘 r5：只有一张「A为空」结论卡，覆盖 `[0, 1, 2]`；`before` 取 P 来源步骤之前的初始盘面，`after` 取排空步骤之后的最终盘面，三个原子各出现一次。
- 推广 r5：只有一张「A为空」结论卡，覆盖 `[0, 1]`；`before` 取段分配之前，`after` 取排空之后，两个原子各出现一次。
- 原盘 r7：第一张覆盖 `[0]`，第二张覆盖 `[1]`，两张合计覆盖 `0..1`。
- 推广 r7：第一张覆盖 `[0]`，第二张覆盖 `[1]`；第一张的有序段七格为一个色区，第二张用另一色区同时推出两格全是雷。

输出校验要求：所有卡的 `recordIndices` 按顺序合起来恰好覆盖全部 trace 下标，每条一次；所有卡的 `atoms` 合起来按 trace 顺序恰好覆盖每个步骤一次；单个 r5 卡片的 `before` 必须等于最早步骤之前、`after` 必须等于最后步骤之后。r7 的两张卡各自停在正确的步骤边界，目标格在第一张之后仍未确定，只在第二张之后取证书值。`card.proof.conclusions` 逐项等于该卡所覆盖步骤发布的事实引用，`premises` 逐项等于不在该卡内部发布的声明前提：r5 单卡全部前提都在卡内，因此不列外部前提；r7 第二张卡恰好引用第一张卡发布的段组事实，并带 `cardReferences: [1]`。

## 验收命令与结果

在 `/home/cgf/文档/GitHub/14msv-hint-tool-proof-scan` 根目录执行：

```bash
node --check hint-tool/proof_p_segment_groups_view.js
node --check hint-tool/pattern_cases/p-segment-groups-view-support.js
node hint-tool/pattern_cases/p-segment-groups-view-support.js
```

结果全部通过。独立 support 的真实默认入口输出为：

```text
PASS r5 original: default P.proveHint → complete replay → cards=[0+1+2] titles="A为空"
PASS r5 promoted: default P.proveHint → complete replay → cards=[0+1] titles="A为空"
PASS r7 original: default P.proveHint → complete replay → cards=[0, 1] titles="蓝区、橙区各恰有一组雷" → "A是雷"
PASS r7 promoted: default P.proveHint → complete replay → cards=[0, 1] titles="蓝区恰有一组雷" → "金区全是雷"
PASS standalone UMD view: Four P atoms exposed; default registry untouched
PASS Wiki fragment: numeric clues, unresolved purple ?, positive proof
PASS strict complete-replay view: partial/extra/unsupported and tampered scope/reads/premises/facts/after traces all return null
```

同一批真实输入的无 options 默认生产数学入口仍为四例通过：

```bash
node hint-tool/check_pattern.js \
  p5-8092-r5-segment p5-8092-r5-segment-promoted \
  p5-8092-r7-segment p5-8092-r7-segment-promoted
```

```text
PASS p5-8092-r5-segment · count.p-nonzero-mine-bound → p.segment-groups-exact → bool.p-empty-segment-safe；关键前提移除后拒绝 p.segment-groups-exact
PASS p5-8092-r5-segment-promoted · p.segment-groups-exact → bool.p-empty-segment-safe；关键前提移除后拒绝 p.segment-groups-exact
PASS p5-8092-r7-segment · p.segment-groups-exact → bool.p-single-group-between-flags-mine；关键前提移除后拒绝 bool.p-single-group-between-flags-mine
PASS p5-8092-r7-segment-promoted · p.segment-groups-exact → bool.p-single-group-between-flags-mine；关键前提移除后拒绝 bool.p-single-group-between-flags-mine
```

support 的拒绝面包括：只有步骤数组或单步、截断 trace、非 `root` 作用域、未完成状态、步骤带额外 `undefined` 字段、数组附加字段、数组洞、非枚举自有属性、最后 `step.args` 从空对象改成 `Date`、`Map` 或 typed array、非空 imports/assumptions/children、错误 version/before/assumed、`reads` 缺项或被改、声明 refs/premises/fact 或 claim 被改、发布 fact 或 after 被改、盘面 rows 与证据不符、删除关键前提或打乱步骤，以及公共 Certificate 仍接受但不属于目标依赖链的额外来源步骤。`count.source`、`count-fill`、`count.remainder`、`x.count-source` 等非四原子算子由 `handles` 明确拒绝，伪造 trace 也返回 `null`。

## P 读数 0 文案修复

`allocationExplanation` 现在对 `clue.value === 0` 直接说明：

> 线索 ①的读数是 0。[P] 数字 0 表示环上没有任何连续雷组，因此各段都没有雷。

此分支不枚举被占用的段，不再生成“这零条已保证有雷的段各恰有一组”或双句号。零组推出各段无雷仍完全由冻结的数学模块和既有 `bool.p-empty-segment-safe` 保证；本次只改文案分支及 View 支持文件，没有改数学模块、共享接线或其他文件。

按“只验证一次纯文案代表”的要求，执行：

```bash
node -e "require('./hint-tool/pattern_cases/p-segment-groups-view-support.js').checkZeroCopyRegression()"
```

该回归先确认真实默认入口 `Prover.proveHint` 对已有 P0 输入 `rows: ['0.', '??']`、目标格 1 仍返回原生 `bool.wall2-zero-safe`，公共 Certificate 重放后目标格仍为空。默认搜索没有选择 segment 链，因此另用生产 registry 的 `p.segment-groups-exact.generate` 与 `bool.p-empty-segment-safe.generate` 依次生成完整 P0 证书；claims 不由测试手填，证书经公共 `Certificate.verifyProof` 重放，并由完整 `View.readReplay`、`View.analyze`、`View.render` 接受。这个证书只作 renderer 文案回归，不是新的默认搜索样例或数学推广样例。

实际输出：

```text
PASS P0 zero-group copy renderer regression (production generators; not a new default-search or math case)
第 1 步：A为空。[P] 数字表示八邻环上有几组连续雷；每一组雷至少有一颗雷，沿环相邻的雷属于同一组，已知空格和盘外位置会把环切开。 线索 ①的读数是 0。[P] 数字 0 表示环上没有任何连续雷组，因此各段都没有雷。 A所在的分离段没有雷组；没有雷组就是这一段没有任何雷，所以A为空。 这一关系的通用说明见被雷占用的分离段各恰有一组雷。 图下：同一底色表示环上的分离段；推出的空格用字母或另一色区标出。
```

回归同时断言卡数、`recordIndices [[0, 1]]`、完整 View 文本稳定，以及正文没有“零条”、空集占组措辞或重复标点。该检查也已加入 support 的 `main()`；本轮按限定只运行了这一个代表检查，没有重跑旧的全量标准入口。

## Wiki 与未接公共展示层的边界

`docs/p-segment-groups-wiki-fragment.html` 提供两个目录项和两篇正文：

- `#p-segment-group-budget`：分离段与雷组数总和的关系；含前后对照的三乘三原生格图，中心直接显示原生数字 2。蓝段零组后两格推出为空；橙段和紫段各恰有一组。紫段只有一面已有旗和一个同段未知格，因此该未知格在推出后保持问号与紫色段颜色，不能由“恰有一组”定为雷。文中明确区分雷组数与雷格数，并说明同段多事实不能重复占组。
- `#p-segment-group-between-flags`：一段恰有一组雷时首末已有雷之间全为雷；含前后对照的三乘三原生格图，中心直接显示原生数字 1。正文从“同一组连续雷从首到尾之间没有空”正向推出两旗之间全雷，不使用中格为空导致矛盾的反证表述；同时说明已知空会切开段，该结论不依赖具体线索数字。

两篇均用雷、旗、空、问号和色区解释，目录文字与文章标题一致，不使用操作指南或抽象记账术语。

真实默认生产入口已经接通的是冻结的 P 数学模块与默认 registry，所以上述四例确由 `Prover.proveHint(input)` 无 options 自行找到。**本交付的独立 support 直接加载 `proof_p_segment_groups_view.js` 验证完整重放与图卡输出，不验证公共 Algebra/Audit、页面输出的 HTML/text 组装或 `proof-wiki.html` 的目录/正文接线。** 这些共享入口由父代理审核后接入；独立 View 验收通过不等于公开页面默认展示已经验收，不能替代父代理完成接线后的公共入口回归。

公共入口和最终父审另见 [P 分离段父审](p-segment-parent-review.md)；本文件记录独立 View 的验收边界。
