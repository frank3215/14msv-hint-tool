# L5 完整来源链 View 审查

本轮只新增：

- `hint-tool/proof_liar_source_chain_view.js`
- `hint-tool/pattern_cases/l5-render-source-cases.js`
- `hint-tool/pattern_cases/l5-render-source-support.js`
- 本报告。

未编辑现有 `proof_liar_count_view.js`、数学 checker/search、公共
Algebra/Audit/页面、原扫描或已经交付的 S 四文件。未使用浏览器、
monkeypatch、替换 registry 或新数学算子，未提交。

## 数据路径与完整链型

实际 DATA 位于 `/home/cgf/文档/GitHub/14msv-proof-scan-data`：

- 冻结结果：`frozen-replay-5fd42c8-cohort/runs/L-5/results.jsonl.gz`
- 原始输入：`frozen-replay-5fd42c8-cohort/inputs/L-5.jsonl`

逐行读取全部冻结 render error，共 **1594** 条，全部为 direct。
每条公共 text/html 都报 `尚未支持的计数图卡：l.count-source`。
按完整 root 算子序列分为 **20** 族；没有只按最后一步或某个算子分类。

下表的“接／拒”来自对全部 1594 份冻结 proof 调用公共 Certificate，
再调用新 View 的实际结果。接收表示这个窄 View 能完整解释，
仍需父图审和公共 Audit 接线；不是把整批自动认定为简单证明。

| 完整链 | 冻结条数 | 新 View 接／拒 |
| --- | ---: | ---: |
| L来源 → count-fill | 1066 | 1066／0 |
| L来源 → L来源 → unique-intersection | 199 | 199／0 |
| L来源 → L来源 → remainder | 81 | 70／11 |
| L来源 → parity.combine → parity.tight → unique-intersection | 76 | 0／76 |
| L来源 → unique-intersection | 48 | 48／0 |
| L来源 → L来源 → remainder → unique-intersection | 32 | 32／0 |
| parity.combine → parity.tight → L来源 → unique-intersection | 19 | 0／19 |
| L来源 → L来源 → count.source → count-implication → count.remainder → cover | 12 | 0／12 |
| L来源 → parity.combine → count.project → parity.tight → count-implication → cover | 11 | 0／11 |
| source → L来源 → remainder | 11 | 7／4 |
| L来源 → source → source → partition-tight | 10 | 10／0 |
| L来源 → L来源 → remainder → reduce-known → remainder | 6 | 3／3 |
| L来源 → L来源 → count-implication → count.source → count.remainder → cover | 5 | 0／5 |
| source → L来源 → remainder → parity.combine → parity.tight → unique-intersection | 5 | 0／5 |
| L来源 → L来源 → count.source → remainder → remainder | 5 | 5／0 |
| L来源 → L来源 → remainder → count-fill | 2 | 2／0 |
| L来源 → L来源 → parity.combine → remainder → parity.tight → unique-intersection | 2 | 0／2 |
| L来源 → L来源 → remainder → parity.combine → parity.tight → unique-intersection | 2 | 0／2 |
| L来源 → remainder → L来源 → parity.combine → parity.tight → count-fill | 1 | 0／1 |
| L来源 → parity.combine → count.source → parity.tight → unique-intersection | 1 | 0／1 |
| **合计** | **1594** | **1442／152** |

表中 L来源为 `l.count-source`，parity 为 `group-parity`，
unique-intersection/count-implication/cover 均带 `bool.` 前缀。
source/remainder/count-fill 的真实 bound/derive 与 `count.*` operator
格式在专项中按完整名字保留，未把它们当成同一证书步骤。

152 条拒绝中，134 条含本轮未解释的奇偶或条件覆盖；
另 18 条余量不满足可直接解释的共同格／独有格比较。
没有从这些完整链里过滤步骤再生成卡，也没有扩大原始 evidence 来补证。

## 现有 L 语义与复用

`proof_liar_count_source.js` 独立重建数字格的八邻，L 真实相邻雷数只能是
显示值少一或多一；结合当前旗与未知格个数，排除不可能的读数，再发布未知
邻格的 min/max，以及只有一个可能数时的 exact。Source 自身拒绝未授权、
重复、数字不符或混合特殊读法的线索。

新 View 在公共全证书重放后，继续用 `Source.analyze` 独立核对每个 L 来源。
直接读取的 L clue 也走同样的 guard；全盘 total 只用 proof 中授权总数，
普通位置上界只用当前未知格。可见但未授权的数字不成为前提。

现有 `proof_liar_count_view.js` 是针对同雷数比较、蕴含传递与最终覆盖的
窄四卡模板，20 族的首个代表均未被其 render 接受。强行复用 render 会漏掉
真实链或依赖，因此未放宽或编辑旧 View。新 View 在全 operator 的完整链中
复用它的公开 `readReplay`，保留原有作用域、发表事实和引用检查；
其余图卡全部使用公共 `ProofView.createProofWriter`。

唯一交集使用公共 `Composition.uniqueIntersection` 重建：
整组只有一颗雷或一个空格，各子组都必须含这个雷／空，位置就在共同格。
这是可逐格核对的直接关系，不使用 SAT、分类枚举或新定理。

## 可读范围和严格拒绝

支持完整原子链：

`l.count-source / source / count.source / remainder / count.remainder /
reduce-known / partition-tight / count-fill / count.fill /
bool.unique-intersection`。

余量只解释两条可见计数的直接比较，独有格必须准确对应整组去掉共同格，
数量与原证书一致。非显然余量还要通过简单数量范围检查；
不合该范围时直接拒绝，18 条冻结拒例就是这一限制的实际作用。
partition-tight 只解释互不相交格组的最多雷数合起来刚好满足整组需求。
reduce-known 只整理前面已证明的雷／空，不能引入新的盘面事实。

**未支持奇偶、蕴含、cover、分支或其他算子。** 即使后台 Certificate
接受完整数学证明，新 View 也不因此把这些链当成人类可读证明。

所有公开入口 `render / inspect / analyze / inspectTrace / html / text`
都会自己调用 `Certificate.verifyProof(proof)`，再逐字段严格比较传入 trace
与公共返回的完整 trace，保留字段存在性、数组顺序、空槽和额外字段。
根 imports/assumptions、每步 scope/index、facts/refs/reads/premises、
before/after 等字段全部在比较范围内。

公共 `directGoalSteps` 必须返回全部原子索引。合法但未进入目标证明的
额外 source 会被拒绝；partial trace、篡改、导入、假设和末尾补空／雷同样
拒绝。每个原子 record 都在 items.records 中出现一次，每张卡带
recordIndices，拼接后必须按原顺序覆盖全链恰一次。

## 卡片与真实推广

L 来源与紧随的直接 fill 合成一张卡。普通 total/位置来源、reduce-known
准备合入它实际支持的下一张卡；余量与紧随同事实 fill 也可以合卡。
每卡 before 是首个归属步骤前，after 是最后归属步骤后，未提前填格。
每个非显然来源／唯一交集／余量结论保留在图卡正文。

23 个真实专项输入包括：20 族各一个原 evidence 代表；
两份真正推广；一份可被公共 checker 接受但因余量解释范围被拒绝的真实例。
全部从无 options 的 `Prover.proveHint(input)` 搜索，再重放完整 proof。
存在 DATA 输入文件时，逐字段核对 fixture 与原输入，包括 evidence。

代表实际卡数及映射：

| 原输入 | 实际卡数 | recordIndices |
| --- | ---: | --- |
| 12550@r3，单格空来源 → fill | 1 | `[0,1]` |
| 12550@r7，双 L 来源 → 唯一交集 | 3 | `[0] [1] [2]` |
| 12550@r1，双 L 来源 → 余量 | 3 | `[0] [1] [2]` |
| 12550@r14，L 来源与授权总数唯一交集 | 2 | `[0] [1]` |
| 7415@r6，余量先定雷再唯一交集 | 4 | `[0] [1] [2] [3]` |
| 8898@r11，授权总数／L 来源／余量 | 2 | `[0,1] [2]` |
| 9716@r14，刚好放满的分组 | 2 | `[0] [1,2,3]` |
| 10185@r4，定雷后整理已知格，再排空 | 4 | `[0] [1] [2] [3,4]` |
| 12142@r1，位置准备后两次直接余量 | 4 | `[0] [1] [2,3] [4]` |
| 12439@r9，余量与 fill 合卡 | 3 | `[0] [1] [2,3]` |

真正推广不是旋转原盘：

- `10754@r3`：显示 4，但只剩三个未知邻格。实际五雷放不下，
  因此三个格恰有三雷，全部为雷。同一生产入口自行发布该组 exact 并 fill；
  卡数 1，映射 `[0,1]`。它改变了来源范围和雷空结论，三个位置都参与。
- `10754@r6`：显示 0，周围已有一颗旗且有三个未知格。实际邻雷只能是 1，
  已知旗已经占了这颗雷，三个格全为空；同一入口自行发布 exact=0 并 fill。
  卡数 1，映射 `[0,1]`。旗的作用在专项中明确核对，未给旗命名字母。

多格结论用公共 group 和组色；单格用公共字母。原有旗保持原生旗。
前面刚证明的雷若再被引用，只说明已有多少确定的雷，再引用当前未知格；
不把已知雷重新贴成字母。公开 View HTML 每卡逐格核对完整 after 状态。

## 验收与父接线

```bash
node hint-tool/check_pattern.js l5-render-source-support
```

同一命令包含全部 20 族的真实无 options 生产代表：支持族完整呈现，
未支持族明确拒绝；另外核对三格雷／空推广、真实余量拒例、严格 supplied
trace、合法额外 source 拒绝、全部 records、原生旗、公开 View HTML/text、
每卡整盘时序和 UMD。

公共 Prover 的 HTML/text 尚待父接入新 View；目前仍报
`尚未支持的计数图卡：l.count-source`。专项明确打印
**PENDING parent public Algebra/Audit/page wiring**，没有把该状态记作公共
Prover 通过。父接线后同一命令会自动比较公共 Prover 的实际卡数、标题和
每卡整盘 after。

父可在新 View 模块加载后调用
`LiarSourceChainView.render(proof, checked.trace)` 并使用返回 writer/cards。
卡片已有 scope、role、before、recordIndices；Audit 只能在完整 View 成功时
使用它，不可按存在 `l.count-source` 就豁免整链。UMD 依赖 Core、公共
Writer、Certificate、LiarCountSource、旧 LiarCountView、Composition。
本轮不编辑这些共享接线文件。

## 父审后的单格引用修正

所有正文与标题统一经过 `groupText`：单个当前未知格用公共 `api.cell`，
多个未知格用 `api.group`。共同格、唯一交集、来源计数和最后结论使用同一
入口；已知旗与已知空格只说明确定的雷／空数量，不重新贴字母。
单格零计数直接写「A为空」，单格一雷写「A是雷」。
原 `Reflect.ownKeys` 完整 trace 比较与读者接受范围均未改动。
默认 12550@r3 仍为一张卡、`recordIndices=[0,1]`；必要准备合卡保持。

标准命令重新 PASS（42268 ms）。20 族的真实无 options 生产代表、两例
推广、真实余量拒例、严格 trace、每步完整覆盖及每卡 HTML after 全部通过。
专项还确认每个显式 group 至少两格，所有单格字母在本卡 before 中均未知。
公共 Algebra/Audit/页面仍为 PENDING，由父接线。

重新逐条重放的外置记录：
`/home/cgf/文档/GitHub/14msv-proof-scan-data/l5-liar-source-chain-strict-view-audit-5fd42c8-references-v2.json`。
实际冻结数为 1594，20 族；1442 完整接受、152 拒绝。与修正前外置审计比较，
完整链分类、接拒状态、实际卡数、失败原因改变条数为 **0**。
通过项卡数分布：1 卡 1066 条，2 卡 65 条，3 卡 271 条，4 卡 40 条。
每条新记录保留完整 `recordIndices`、实际标题、单格／已知事实引用检查及
公共 Writer HTML 整盘 after 检查；不按出现 L 来源就放行复杂链。

## observed31 队列的只读长链旁查

队列中实际超过 10 卡的 L 条目仅有 L6 两条，L5/L7 没有已记录的超长卡项；
这不表示 L6/L7 的 render error 或待审条目已经处理完。
两份冻结证书均通过当前公共 Certificate；当前公共 HTML 中去掉盘面概览后
也分别为 16 和 36 张卡。

| 原条目 | 实际卡数 | 结构 | 重复情况 |
| --- | ---: | --- | --- |
| 12102@r20 | 16 | 3 个反证引理，8 个直接填格步骤，4 个矛盾卡 | 两组完全相同的 total-unit 结论各出现 2 次 |
| 9734@r21 | 36 | 8 个反证引理，18 个直接填格步骤，9 个矛盾卡；最深两层子证明 | 三组完全相同的 total-unit 结论分别出现 5、2、2 次 |

上述重复全部跨不同假设作用域，完整 before 均不同；未发现同作用域、同
before 的重复填格。旧 `liar-clue-unit` 已把来源读数与初等 fill 放在同一
卡，并非本轮 `l.count-source → count-fill` 的拆卡问题。它们未组合的是
多个相似反证子证明；不能直接跨假设删卡或把子分支结论提前带回主分支。
若研究缩短，应另审可解释的共同性质与完整子证明呈现，不据此记为简单。
本轮仅只读核对，未改这两例、共享代码或扩大 L View 范围。

## a19915a 父审修订与最终严格边界

本轮仍只修改 L 自己的 View、support 和本报告，cases 不变。
从 `a19915a524f8b2ff435a4f7211be07e712fb1248` 用 git archive 创建的新快照：
`/tmp/l-source-a19915a-omit8rqw`。仅该快照接 Algebra、Audit 与两个页面；
原提交中的 P 接线、S 接线和公共 `pfig-caption` 修复保留。

来源与紧随 fill 的结论由标题收束，正文不再追加同一句结论；
单格原例和两份 source 推广均保持一张卡。
余量已明确收束全雷／全空时不重复追加同结论；唯一交集先说明唯一雷／空的
位置，再写本步骤真实声明的结论。来源范围中 min=0 时优先以有内容的 max
为标题，完整读数关系在正文保留，完整 min/max 在 records 和后续引用中保留。
每个 L 来源明确说出眼前已有多少雷、还有多少未知格、全放雷时最多多少雷；
不适合的少一／多一读数用这两个眼前界限排除。两个读数都可行时，明确说这是
[L] 规则允许的读数关系，不构造分支或增加线索。
已知雷整理在同一卡只说明一次。单格通过公共 `api.cell` 引用；
重叠格组产生的单格也通过公共分组识别后按单格引用，多个格仍用 `api.group`。
公共 Writer 解析后仅去掉正文及标题的目标「绿框」装饰，盘面高亮保持。
相同格组在不被本卡其他格组切开时用公共 reserved 复用组色，
直接写「由结论 1，……」；确实拆分时简写「按本图配色，结论 1 是……」。
唯一交集逐个说明子组至少有一颗雷／一个空格，然后说明整组只有这一个、
因此它必须在子组或共同格中，余下的格是什么；不把单个子组写成「每组」。

`same` 使用 Object.is，区分 -0/0；对象只接受 Object.prototype，数组只接受
Array.prototype。逐个 Reflect.ownKeys 比较完整属性描述符，包括 enumerable、
configurable、writable、data/accessor 以及值/get/set；比较不读取 getter，
不通过 JSON 或 structuredClone 归一化传入 trace。
原 proof 在克隆前检查类型、原型、数据描述符、数组洞/符号/额外字段与根形状。
只有副本送入 Certificate；原 root 的 imports/assumptions/finish 必须与真实
trace 相等。inspectReplay 对每个 entry 都严格比较 entry.step 与原
proof.root.steps[entry.index]，包括混合 bound/derive 链。

最终标准命令 PASS（42734 ms）。同一命令包含正常 20 族代表、两例推广、
未解释族拒绝、完整记录/HTML 时序，以及 custom/null prototype、Date/Map/
typed-array 空字段替换、descriptor、accessor、-0、原数组符号/洞/额外字段
等拒绝例。12550@r3 与带空 args 的 12142@r1 为真实 hybrid：
其原 proof 的 Date/Map、custom prototype、descriptor、-0 或装饰数组等变异
仍可被公共 Certificate 接受，而 View 必须拒绝；typed-array 原 proof 的
公共拒绝保持，不把它冒称成公共接受例。本轮还检查所有卡的正文与标题
均无「绿框」、无重复来源收束句、无「每组都必须有」或长重标声明。

完整冻结公共 render/audit 重放仍为 1594 条／20 族：1442
verified-simple-candidate（待父图审）、152 unreviewed，接拒与实际卡数变化 0。
全部接受项逐条验证每个 record 恰覆盖一次、每卡最后覆盖 step 的完整 HTML
after；复杂链未获得例外。P 独立支持脚本及 S 原／推广公共呈现的前次
验证保持，本轮只跑 L 专项及冻结 L 公共重放，不重跑无关 P/S。
快照卡数版本只增一次 26→27，Algebra asset 160→161。

已刷新外置 `l-source-parent-public.html/json`：10 个接受族的真实默认代表加
两例推广，嵌入 a19915a 的 index 与本地样式；`l-source-snapshot-manifest.json`
和仅四个接线文件的 `l-source-snapshot-wiring.patch` 随同更新。
共享工作树未接线，未提交，结果仍等待父视觉审核。
a19915a 独立快照保留原有 P/S；父层后续集成保留 P2/X，不在本轮改动它们。

## 最后 exact 余量文案修复（单代表验收）

父审指出旧余量正文只按 min／其他区分，把 exact 的子组计数写成「至少」。
8898@r11 中仅凭蓝区至少一雷、整组四雷，不能推出橙区全雷，遗漏了蓝区
至多一雷。本轮只修正文：exact 使用整组恰有、子组恰有，推出余下恰有
（或全雷／全空）；min 仍用共同格的上界，max 仍用子组的下界。
exact 所用的两个等号由原公共 Certificate 验证的参数保证；未改数学校验、
支持范围、原 evidence、严格原始 proof/trace 比较或合卡与 record 映射。

仅运行这一代表的真实无 options 公共入口：

```bash
cd /tmp/l-source-a19915a-omit8rqw
node hint-tool/pattern_cases/l5-render-source-support.js --remainder-writing
```

结果 PASS：8898@r11 为两卡、`recordIndices=[[0,1],[2]]`，公共 HTML/text、
每卡完整 before/after 与原 evidence 通过。结论 2 的正向正文为：
「整组蓝区、橙区恰有 4 颗雷，其中蓝区恰有 1 颗雷，所以余下的橙区全是雷。」
专项明确检查两个「恰有」，拒绝旧的仅以「至少」收束的文案。

本轮未重跑 1594 冻结证书、20 族搜索、两份推广或无关 P/S/X 回归。
外置 JSON 复用上轮实际 1442 接受／152 拒绝的逐条审计，明确记录该复用范围；
只从已保存的 12 份代表 proof 刷新公共 HTML/text，未重新搜索它们。
代表卡数与映射保持，审核页仍为 30 卡；最新来源 View 哈希及本次单代表
验收写入 manifest，历史全量验收保留为历史证据。
共享工作树接线由父层维护 Audit28／Algebra161、X/P2，本轮未 apply 接线 patch。
修复完成后停止编辑，等待父层选 stage 与独立审核当前公共接入。
