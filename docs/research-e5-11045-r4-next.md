# E 5×5-11045 r4：可见长度差、射线界与安全前缀的分层实现

研究对象为 `normal:E:5x5/[E]5x5-10-11045@r4`，取自冻结文件
`/home/cgf/文档/GitHub/14msv-proof-scan-data/supplemental-5439f06/E-5/hints.jsonl`
第 5 行。全部推导只使用该行的最小 `evidence` 与盘面已知雷、空事实，没有读取总雷数，
也没有读取盘面其他数字的读数。

## 精确保留输入与初始复现

盘面为：

```text
.....
..77.
2F5?.
.....
....4
```

目标格为 `6`（零基 `(1,1)`），结论为空。授权证据只有格 `7` 的 `7` 和格 `12` 的 `5`，
两者都带 `e:true`：

```json
{
  "N": 5,
  "rows": [".....", "..77.", "2F5?.", ".....", "....4"],
  "target": { "cell": 6, "value": 0 },
  "evidence": [
    { "kind": "clue", "cell": 7, "value": 7, "e": true },
    { "kind": "clue", "cell": 12, "value": 5, "e": true }
  ],
  "e": true
}
```

格 `8`、`10`、`11`、`12`、`13`、`24` 只按盘面状态使用：`11` 是已知雷，其余为已知
安全格。它们的数字读数没有进入推导，冻结记录里的 `total:10` 也没有进入推导。

在父代理尚未接线时，对本输入不传 options 调用 `P.proveHint` 的结果是：

```text
ok: false
error: 统一算子搜索在本次预算内未找到完整证明
proof: 不存在
```

当时没有证书可交给公共 `verifyProof` / Render；`Audit.auditProof` 返回
`classification:no-proof`、`renderedCardCount:null`，实际呈现卡数为 `0`。默认注册表在初始
状态产生 `0` 个候选步骤。r0/r2 的单线索 end-gap 与 prefix 对两条线索均无新格结论。

父代理随后把本轮的 theory、三个 primitive 与独占 View 接入默认 registry/公共展示入口。
现在对同一输入不传 options 调用 `P.proveHint` 已成功，`proof.verified:true`，依赖链恰为：

```text
eye.visible-difference
→ eye.visible-length-lower
→ bool.eye-visible-length-prefix-safe
```

当前重新实测结果：

- 公共 `P.verifyProof` 通过，公开 trace 的 3 步与根步骤一一对应；
- 公共 `P.renderProofHtml`、`P.renderProofText` 均由默认入口成功写出，实际是 `2` 张卡：
  方向差一张，长度界与目标安全合一张；
- `Audit.auditProof` 返回 `classification:verified-simple-candidate`、
  `renderedCardCount:2`，flags 含 `formal-verified`、`evidence-boundary-verified`、
  `certificate-v2`、`mode-direct`、三个 `checked-readable-relation:*` 与
  `human-review-required`；
- relation view 仍可对同一公开 trace 独立重放并产出同样的 2 张卡。

以上为本次重新实测的当前共享接线状态；前面的 `no-proof` 仅作为接线前的初始复现记录。

## 独立命题

在 `[E]` 中，对一条授权线索 `q` 和方向 `d∈{上,左,下,右}`，记该方向连续可见格数为
`L(q,d)`。规则给出：

```text
v(q) = 1 + Σd L(q,d)
```

若两条授权线索 `A、B` 在同一行或同一列，且两格之间的每个格当前都是已知安全格，
它们就在同一条连续安全段中。沿公共行或公共列，每条线索看见的都是这个连续段去掉
自己，因此：

```text
L(A,公共轴) = L(B,公共轴)
```

这一等式在公共段两侧遇到首雷、未知格或盘边时都成立，因为两条线索在公共轴所处的
连续安全段完全相同。由此，读数差只来自垂直于公共轴的四条射线：

```text
D = L(A,p0) + L(A,p1) - L(B,p0) - L(B,p1) = v(A) - v(B)
```

若已发表的差事实给出 `D ≥ Δ`，目标在 `A` 侧（`positive`）时可推出：

```text
L(A,t) ≥ Δ + L(B,p0) + L(B,p1) - L(A,另一个垂直方向)
```

其中前两条用当前有效下界，最后一条用当前有效上界。若已发表的差事实给出 `D ≤ Δ`，
目标在 `B` 侧（`negative`）时同理推出：

```text
L(B,t) ≥ L(A,p0) + L(A,p1) - Δ - L(B,另一个垂直方向)
```

`exact Δ` 可向两侧使用。任何一条目标射线得到正下界 `k` 后，从紧邻线索开始的前 `k`
格必须位于首雷之前，因此前 `k` 格全为空；只把其中当前仍未定的格作为新结论发布。
若推导出的下界超过目标射线当前上界，前提在当前状态不相容，检查器拒绝。

推导不做分类或反证，也不用通用线性求解；它只比较同一个差关系中的四条射线界。

## 最小事实结构与理论语义

两个 theory 使用独立 namespace，不把可见长度伪装成雷数 `count`：

```js
// eye-visible-length
{
  theory: 'eye-visible-length',
  body: {
    ray: { clue: { cell, value }, direction },
    side: 'min' | 'max' | 'exact',
    value: integer
  }
}

// eye-visible-difference
{
  theory: 'eye-visible-difference',
  body: {
    positive: [ray, ray],
    negative: [ray, ray],
    side: 'min' | 'max' | 'exact',
    value: integer
  }
}
```

`ray` 中的 `clue.value` 是签名读数来源；`direction` 使用既有的 `上=0、左=1、下=2、
右=3`。`positive` 与 `negative` 各是同一线索的垂直两射线。`normalize` 固定射线顺序并
按格号固定正负顺序；交换 `positive` 与 `negative` 时令 `value → -value`，并把
`min ↔ max`。长度界限制在 `[0, 射线长度]`，差界限制在 `[-(N-1), N-1]`。

两个 theory 都有真实整数界否定：

- 长度 `L = v` 否定为 `L ≤ v-1` 或 `L ≥ v+1`；`L ≥ v` 否定为 `L ≤ v-1`；
  `L ≤ v` 否定为 `L ≥ v+1`。超出射线合法范围的空支被省略。
- 差值 `D = v` 否定为 `D ≤ v-1` 或 `D ≥ v+1`；`D ≥ v` 否定为 `D ≤ v-1`；
  `D ≤ v` 否定为 `D ≥ v+1`。不把否定误写成另一条 exact 差。

两个 theory 不提供 `split`，直接证明不使用分类。可见长度的 `holds` 只从当前盘面算：
连续已知安全前缀给下界，到第一颗已知雷或盘边给上界；`exact` 只在该射线上下界已经
重合，或完整盘面已确定真实长度时成立，不要求全盘所有无关格都翻开。差值的 `holds`
从当前完整安全公共段重算读数差，或在完整盘面上直接算四射线的实际可见长度差；它不靠
“当前上下界允许某值”冒充已经成立。

检查器接受已发表事实作为前提时，事实的结构和理论值先由 `normalize` 校验；公共重放会
保留对应 premise reference。`holds` 不替代已发表事实的引用链。

## 三个独立 primitive

实现位于独占模块 `hint-tool/proof_eye_visible_relation.js`，没有修改旧单线索 prefix：

### 1. `eye.visible-difference`

输入两条当前授权的 `[E]` 线索，独立重算：

- 两格当前都是安全格且是 `ctx.clues` 中唯一授权线索；
- 两格在同一行或同一列；
- 两格之间每个格在 `step.before` 中为安全，包括前一步推出的安全格；
- 读数差 `v(first)-v(second)` 落在合法差范围。

它只发布 `eye-visible-difference exact`，不发布安全性结论，也不保存当时的射线极值。
检查器不读取垂直方向的旗、盘边或其他数字。原始来源不要求公共段外侧靠盘边或靠已知雷。

`reads` 明确包含两条线索的签名读数：

```js
{ cell: 7, val: 0, kind: 'clue-reading', reading: 7, sign: 1 }
{ cell: 12, val: 0, kind: 'clue-reading', reading: 5, sign: -1 }
```

中间每格另以 `kind:'interval-safe', interval:'common-axis'` 记录其当前 `val`。若中间格
是先前推出的安全格，这里会留下 `val:0`，使读取链跨步骤可追踪。

### 2. `eye.visible-length-lower`

输入一个已发表的 difference 事实，以及可选的、作用域中更早的
`eye-visible-length` facts。每条射线的当前有效区间为：

```text
下界 = max(盘面连续已知安全前缀, 已发表 min/exact 下界)
上界 = min(到首个已知旗或盘边的长度, 已发表 max/exact 上界)
```

检查器只发目标射线的正 `min` 结论。它直接按上节两条公式比较四条射线，不做多点传播或
大范围联立。已发表差前提不限于 `exact`：

- `exact Δ`：可向 positive 或 negative 侧目标推出下界；
- `min Δ`：只用于 positive 侧目标推出下界；
- `max Δ`：只用于 negative 侧目标推出下界。

这是必要的组合能力：差事实的 `min/max` 正是 theory 的真实否定分支，lengthlower 能消费
它们，理论层与证明层才一致。lengthlower 不重新要求“当前读数差等于该值”，也不把原始
公共安全间隔当成应用新前提；原始来源由 difference premise 的 ref 和读取链承担。它只
使用属于这一个差关系四条射线的长度前提，不接受无关方向夹带。它仍会记录两条线索的签名
读数、四条射线当前可见窗口、已知安全前缀以及首旗停止格。

生成器与检查器现在使用同一适用条件：差事实与先前列长事实必须已规范化为当前形式；
`min` 只给 positive 侧、`max` 只给 negative 侧、`exact` 两侧均可；没有当前正下界、或者
下界不超过当前有效下界的候选不生成。本模块当前只**发布**正 length `min`；它能**读取**
先前 length `min/max/exact` 来压紧目标下界，但不自行生成 length `max`。这符合“claim
只发布正下界”，也保留了后续其他来源发布 max bound 后的组合接口。

### 3. `bool.eye-visible-length-prefix-safe`

这是新算子名，未改旧 `bool.eye-visible-prefix-safe`。它只接受同一线索的
`eye-visible-length` `min/exact` 事实作为前提：

- 至少有一条正值长度下界；
- 每条声明的安全格必须位于对应射线最前面的 `k` 格；
- 只给当前未知格赋值，重复或越界声明拒绝；
- 不接受 difference 直接推出安全格，也不从单条线索读数自行补算。

`reads` 以 `{cell, val, kind:'length-prefix', rayDirection, lowerBound}` 记录所检查的
前缀格。这样，“差事实 → 长度下界 → 安全前缀”三段各有独立 checker，最后一段只处理
长度事实本身。

## 原盘两步卡与现有读取链缺口

原盘由同一生产搜索得到三步证书：

1. `difference(7,12) = 2`：两线索在同一安全列，垂直方向是左右；正侧箭头总数比负侧多 2。
2. `length(7, left) ≥ 1`：线索 12 右方至少 1 格、左方至少 0 格，线索 7 右方到已知雷
   最多 2 格，因此线索 7 左方至少看见 1 格。
3. `prefix-safe(6)`：长度下界 1 使左边第一格，也就是目标格 6，为空。

独立 relation view 将后两步合在一张比较卡中，因此共 2 张卡：

```text
第 1 张：线索①在左右比线索②多看见 2 格
第 2 张：A 为空
```

第二张卡把目标放在首位并标 A。卡面先逐方向比较：“只看右方：线索①最多看见 2 格，
线索②至少看见 1 格，所以右方线索①最多比线索②多 1 格。”随后引用上一卡“两边合计，
线索①比线索②多 2 格”，再直接收束为“其余至少 1 格只能在左方，所以左方线索①至少比
线索②多 1 格”；加上线索②左方至少看见 0 格，得到线索①左方至少看见 1 格。紧邻的一格
直接由可见长度的定义说明：既然能看见至少 1 格，它就在第一颗雷或盘边之前，是可见的
安全空格，不再先假定它为雷。卡末单格写“A为空。”，多格写“这些格全空。”；正文不出现
“已发表、下界、前缀、差关系、名额、容量、拒绝”等实现词。

通用适配器把四类有效界都写进比较：合计差、目标另一方向的上限、对手同一方向的下限、
对手目标方向的下限。正差且“合计优势严格大于另一方向上限”时使用上面的“其余只能在
目标方向”说法；其他符号组合走“两边合计的差等于两方差相加”的带符号比较，不说成
正数或正差。如果校验结果不能分解成这三个有方向的数与上述恒等关系，适配器拒绝生成
这张简单说明；证书与数学 checker 的结果不受展示拒绝影响。`reads` 仍保留全部三个原子
步骤，展示合并没有删掉校验步骤。

### View 的完整整链契约

公共展示入口和直接调用 `render/html/text` 只接受闭合的 v2 根直证：

1. 根必须是 `scope:'root'`、`direct:true`、无 imports、无 assumptions、
   `finish:{type:'goal'}`，且 `total` 为空；
2. 根步骤全部是 `kind:'operator'` 且属于本 view 的三个 primitive，任何一步带 children
   即拒绝；
3. 先用公共 `Certificate.verifyProof` 重放完整证书，再核对 trace 的 scope、version、
   status、before/assumed/after、目标、无 imports/assumptions/children，以及根步骤与
   trace 步骤逐项相同；
4. 若调用方传入 trace，必须是完整公共 trace 或完整的步骤数组；子集、追加、修改 scope、
   imports、assumptions、children、step 或来源引用都拒绝整条卡链；
5. 每个前提 ref 必须指向本链先前已发布且内容一致的 fact；每步发布事实与根声明一致；
   `Certificate.directGoalSteps` 必须覆盖全部步骤，有效但不参与目标推导的额外步骤也拒绝；
6. 卡片构建完成后再次核对所有已核对步骤恰好各进入一张卡，任何一步未展示都拒绝整链。

这些规则在 support 中用真实的额外合法步骤验证过：把既有
`bool.eye-visible-prefix-safe` 放在关系链前，以及把另一个 `eye.visible-difference` 放在
目标已推出之后，证书本身都通过公共重放，但本 view 都拒绝整链，旧式过滤展示不可能再把
未解释步骤藏掉后称整链可读。

共享生产缺口的定位如下：

- `proof_eye_prefix.js` 与 `proof_eye_extreme.js` 的 `analyze` 本来能局部算出每条射线
  的已知安全前缀与到首旗/盘边上限，但这些值只留在局部返回值里，不能作为后续步骤前提。
- `proof_operators.read` 对 `prop` 事实只把 count 内容还原为格组计数；新 theory 的事实
  需要由新 checker 通过 resolved premise 消费，不能让旧 count 读取器误当成雷数。
- 旧 E 算子只能发布 `bool`，因此两条线索的差与射线长度界没有可引用的中间事实。

父代理已在不改状态/引擎格式的前提下通过 `Composition.createRegistry` 注册新 theories
和 operators。本轮没有改共享注册表；该接线由父完成。

## 关键条件与必要性核对

原盘完整可见长度与完整布局核对仍成立：

- 单线索合法可见长度元组数分别为 `8` 和 `4`；
- 两线索共享格要求合并后剩 `6` 种联合签名，六种都让线索 7 左方至少看见 1 格；
- 未知格 `18` 的 `14336` 个完整布局全都使目标格为空。

关键条件：

- **公共轴所见相等需要两线索之间全为已知安全**：原盘两条线索紧挨，中间没有格，因此
  这一条件空缺成立；有间隔时（如 7×7 推广）中间格必须全为空。原盘撤去格 13 的已知空
  会削弱对手方右方至少看见的格数；把线索 12 读数由 5 改为 6 会改变读数差。两者都会
  出现目标为雷的完整布局，旧步骤或新下界被拒绝。
- **上限必须走到首旗或盘边**：不能把眼前第一个未知格当成停止点；未知格仍可能可见。
- **对手方已知安全前缀进入下界**：只比较两边最大可见数会得到下界 0，漏掉目标前缀。
- **低侧反方向的下界至少为 0 即可**：格 11 的已知旗不是目标安全证明的必需前提。
  即使撤去旗，左侧最大可见数变为 1，线索 7 左方仍由读数差与右侧夹逼得到至少 1 格。
- **格 8 的已知空也不是命题必要条件**：它只让某条射线当前下界更大；公共列相消和另一侧
  上下界已经足够。
- **差值符号不能取绝对值**：交换两线索或把盘面上下翻转会改变正负侧；`max` 差只向
  negative 侧给下界，`min` 差只向 positive 侧给下界。

已有长度事实加强下界的组合检查分两层完成：

- isolated checker 层：给定 `D=2` 与原盘射线界，线索 7 左方下界为 1；再加入合法作用域
  fact“线索 7 右方至多 1 格”后，下界增强为 2，没有该前提时 `min 2` 声明被拒绝；
- 真实状态层：在 `State.forkState` 放入已校验的 difference/长度 fact，用
  `generateLengthLower` 自己产生候选，再经 `Certificate.createRuntime(...).inspectOperator`
  与 `State.commitChecked` 提交，最后由 `generateLengthPrefix` 继续推出安全格。原盘作用域
  中放入 `difference min 1`（当前原始读数差其实是 `2`）和
  `length(7,right) max 1`，生成器经公共 runtime 提交 `length(7,left) min 1`，再推出格
  `6` 为空；去掉 max fact 时生成器和检查器都拒绝这条目标结论。

反向与负差也由真实状态验证：

- 原盘放 `difference max 2`：positive 目标既不生成也不通过检查；
- 把负差盘的第二条读数改为 `8`，使原始差为 `-3`，放入 `difference max -2`：negative
  目标生成 `min 1`，公共 runtime 提交后继续推出目标格 `16` 为空；这里 `-2 ≠ -3`，直接
  排除了“消费者重新要求差等于原始读数差”的可能；
- 同一负差盘放 `difference min -3`：negative 目标不生成，检查器也拒绝。

这些测试没有手填生产正例：正式 5×5 与 7×7 仍完全由无 options 的生产搜索自行选步。

## 推广与中间事实组合

### 7×7 生产推广

正式 fixture 使用：

```text
??.????
..8..F.
???????
???????
?F5....
??.????
??.????
```

授权线索为格 `9` 读数 `8` 与格 `30` 读数 `5`，目标格 `8` 为空。它与原盘实际不同的量：

- 边长由 5 变为 7；
- 两线索之间由相邻改为 2 格已知安全间隔；
- 读数由 7、5 改为 8、5，差值由 2 变为 3；
- 线索 9 右方到旗 12 之前最多 2 格；线索 30 左方紧接旗 29，右侧没有预置已知安全格。

公式给出线索 9 左方至少 `3 + 0 + 0 - 2 = 1` 格，因此目标格 8 为空。生产无 options
搜索自己选中三条新 primitive，没有靠固定坐标或样例名匹配。撤去格 12 的旗后，右方上限
变为 4，正下界消失，生产搜索诚实失败。该 fixture 已将关键盘面变化纳入标准
`check_pattern` 验收。

另外两组生产验证改变方向与符号：

- 原盘转置后，两线索改为同一安全行，生产和公共重放仍走三条新 primitive，目标左方的
  等价方向为空。
- 原盘上下翻转后，规范顺序下差值变为 `-2`，目标落在 negative 侧；生产和公共重放仍走
  三条新 primitive 并推出等价目标为空。

### 中间事实与 derived-safe 间隔

原盘另加格 5 读数 6，得到同盘的三线索作用域测试。初始时格 5 与格 7 之间隔着未知格 6，
所以它们不是可比较的公共安全行段；搜索先走原盘 `7/12` 差、`length(7,left) min 1`、
`prefix-safe(6)`，把格 6 定为空。此时同一状态中，格 5 与格 7 之间已经是已知安全间隔，
新的 difference checker 才能成功，且新步骤的 `reads` 明确包含：

```js
{ cell: 6, val: 0, kind: 'interval-safe', interval: 'common-axis' }
```

这验证了 derived safe 的时序和 `reads` 依赖可见。该测试使用 3 条授权线索连接两个事实
阶段，但目标是原有格 6，所以不声称“三条线索缺一不可证同一目标”的生产样例；多线索的
组合能力来自每一步显式引用已发表 fact/read，而不是为三条线索另写形状算子。若后续需要
一个必须以三条线索才能证新目标的关卡，应另按标准 `find` 搜索补 fixture，不能用这里
的人工串联冒充生产搜索。

### min/max 差与 length bound 消费

独立 checker 与真实状态组合测试覆盖：

1. `difference exact 2` 使原盘 positive 侧左方下界为 1；
2. `difference min 2` 仍得到下界 1；`min 1` 只得到 0，不能凭当前 exact 读数暗中补回；
3. `difference max` 不能给 positive 侧目标下界，但 reflected board 的 `max -2` 给
   negative 侧目标下界 1；`max -1` 只得到 0；
4. 已发表 length max 加强目标反方向上限后，新下界由 1 增至 2；真实状态中
   `min 1 + length max 1` 经 generator/runtime/commit 推出 target 与安全格；
5. prefix checker 接受 length min 1 推出目标格 6，拒绝直接传 difference、max-only 以及
   混入不参与前缀的 max 前提；
6. lengthlower 只接受属于该差关系四条方向的长度前提；反转两条线索参数时，公开签名读数
   仍按规范化后的 positive/negative 方向记录；
7. `Composition.negate` 对 length 与 difference 的 exact/min/max 均返回真正的整数界分支，
   `Composition.split` 返回 `null`。

真实状态的两条反向测试还验证了生成器与检查器完全一致：positive+`max`、
negative+`min` 都不产生候选且公共 runtime 拒绝；positive+`min`、negative+`max` 产生的
候选全部能被 runtime 接受并提交。正式 5×5 与 7×7 正例仍由生产 no-options 搜索生成。

### 改变关键条件后由什么参与结论

- 原盘到 7×7 推广同时改变边长 `5→7`、间隔 `0→2` 个已知安全格、读数差 `2→3`；目标
  反方向上限仍为 `2`。生产搜索实际使用新的公共安全间隔与读数差，取出的证书记录
  `difference` 值 `3`；撤去格 `12` 的旗后，右方上限扩成 `4`，生产搜索和标准拒绝测试
  都失败。
- 转置盘把公共轴从竖列改成横行，生产链改为比较两线索上下方向，实际使用轴方向变化。
- 上下翻转盘让规范化差值成为 `-2`，目标落入 negative 侧；生产链实际走最大/负侧方向，
  不是把原盘正例平移到同侧。
- 三线索 derived-safe 测试把格 6 由未知变已知空，使原本隔着未知格的格 5/7 成为同一安全
  行段；后一步 `reads` 实际记录格 6 的 `interval-safe val:0`。
- min/max 真实状态测试分别改变“已发表约束类型”和“原始读数差是否等于该约束值”，使
  正侧/负侧、加强长度、拒绝反侧都由对应新条件参与。

## 文件与验收

本轮独占新增/更新的文件：

- `hint-tool/proof_eye_visible_relation.js`
- `hint-tool/proof_eye_visible_relation_view.js`
- `hint-tool/pattern_cases/e5-11045-r4-next.js`
- `hint-tool/pattern_cases/e5-11045-r4-next-promoted.js`
- `hint-tool/pattern_cases/e5-11045-r4-next-support.js`
- `docs/e-visible-relation-wiki-fragment.html`
- `docs/research-e5-11045-r4-next.md`

没有修改共享生产、registry、search、旧 prefix、公共 writer、Wiki 主文件或 audit，也没有
commit 或 push。共享 theory/operator/View 接线由父代理完成；本轮只改上述独占文件。

实际运行的专项命令：

```bash
node --check hint-tool/proof_eye_visible_relation.js
node --check hint-tool/proof_eye_visible_relation_view.js
node --check hint-tool/pattern_cases/e5-11045-r4-next.js
node --check hint-tool/pattern_cases/e5-11045-r4-next-promoted.js
node --check hint-tool/pattern_cases/e5-11045-r4-next-support.js
node hint-tool/pattern_cases/e5-11045-r4-next-support.js
node hint-tool/check_pattern.js e5-11045-r4-next e5-11045-r4-next-promoted
```

本次最后运行结果：

```text
PASS r4 production · no-options Prover verified · eye.visible-difference → eye.visible-length-lower → bool.eye-visible-length-prefix-safe · view 2 张卡
PASS r4 public Render · HTML/文本均由公共入口生成
INFO r4 audit · classification=verified-simple-candidate · renderedCardCount=2 · flags=formal-verified,evidence-boundary-verified,certificate-v2,mode-direct,checked-readable-relation:eye.visible-difference,checked-readable-relation:eye.visible-length-lower,checked-readable-relation:bool.eye-visible-length-prefix-safe,simple-direct-candidate,human-review-required
PASS r4 strict View · 完整根 v2 trace；子集、未解释步骤、未用步骤、scope/imports/assumptions/children/source 前缀/step 不一致均拒绝整链
PASS r4 theories · difference/length normalize + 真否定 · no split · exact length 在已知雷限定的射线上可成立
PASS r4 min/max consumers · min→positive lower · max→negative lower · 已有 length max 加强新下界
PASS r4 real composition · seeded min/max difference → generator → 公共 runtime inspect/commit → prefix；min≠raw diff 也真实通过，反侧无候选
PASS r4 prefix boundary · 只消费 length min/exact · 拒绝 difference/max-only
PASS r4 derived safe interval · 后一步 reads 记录格 6 val=0 (common-axis)
PASS r4 promotions · 7×7 间隔 2/读数差 3 · 转置行轴 · 负差 -2 · 撤格 12 的旗后生产搜索诚实失败
PASS e5-11045-r4-next · 未修改共享生产文件
PASS e5-11045-r4-next · eye.visible-difference → eye.visible-length-lower → bool.eye-visible-length-prefix-safe；关键前提移除后拒绝 eye.visible-length-lower · 166 ms
PASS e5-11045-r4-next-promoted · eye.visible-difference → eye.visible-length-lower → bool.eye-visible-length-prefix-safe；关键前提移除后拒绝 eye.visible-length-lower · 20 ms
```

## 交父代理与独立复核

1. **父审数学与组合条件**：复核 `min` 只给 positive、`max` 只给 negative、`exact` 两侧、
   已发表 length min/max/exact 的有效区间合成，以及“无关长度前提拒绝”是否保持所需
   通用性；本模块目前生产只发布正 length min，length max 仍需其他来源或后续任务。
2. **父审 View 整链契约**：确认公共入口应保持“未解释有效额外步骤拒整链”，不能吞掉本
   view 的错误后由另一适配器只展示部分关系步骤；`support` 已提供两条证书有效但多余步骤
   的对抗样例。
3. **父审卡片文字与视觉**：抽查公共 HTML/文本中两张卡的字号、颜色、线索序号、A 标记与
   长行换行；第二卡现按“右方最多/至少 → 两边合计 → 左方至少多出的格 → 目标方向至少
   看见 1 格 → 按定义得到安全格”的顺序，无设雷反证和实现术语。
4. **Wiki 合并与抽查**：`docs/e-visible-relation-wiki-fragment.html` 已按原生 `mini-board`
   重画：真实竖盘 ＋ 按行列互换的真实横盘、明确 `?/空/旗/7/5`、再单独画 A 的推导图；
   父合并时补目录项 `e-visible-difference`、`e-visible-length-prefix`，并抽查窄屏换行。
5. **最终分类**：当前公共 audit 为 `verified-simple-candidate` 且带
   `human-review-required`；本轮不改 audit 策略，最终分类由父按数学与可读性审核决定。
