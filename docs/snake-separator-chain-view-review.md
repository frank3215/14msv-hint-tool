# [S] 四邻分隔链严格完整 View 实施审查

本轮写集如下：

- `hint-tool/proof_snake_separator_chain_view.js`
- `hint-tool/pattern_cases/snake-separator-chain-support.js`
- `hint-tool/pattern_cases/snake-separator-chain-original.js`
- `hint-tool/pattern_cases/snake-separator-chain-promoted.js`
- `hint-tool/pattern_cases/snake-separator-chain-unique-promoted.js`
- `hint-tool/pattern_cases/s5-render-chain-10650-r9.js`（只更新旧样例的当前默认
  入口，并保留冻结旧四步回归）
- 本文件

没有修改共享 solver、checker、`proof_certificate.js`、算子注册与数学实现，
也没有修改旧的 S small-region/L View、`proof_connected_region_bounds*`、
`proof_algebra_view.js`、页面或 audit。`proof-wiki.html` 中父代理已加入的
`#s-four-neighbor-separator` 只被链接，没有被本轮编辑。

## 新增公开入口与匹配范围

`proof_snake_separator_chain_view.js` 导出：

```js
HintProofSnakeSeparatorChainView.renderChain(proof, suppliedTrace, options)
HintProofSnakeSeparatorChainView.render(proof, suppliedTrace, options)
HintProofSnakeSeparatorChainView.html(proof, suppliedTrace, options)
HintProofSnakeSeparatorChainView.text(proof, suppliedTrace, options)
```

它只接根证明形如：

```text
source... → count.conn-separator → count-fill
source... → count.conn-separator → bool.unique-intersection
```

其中 source 是由授权数字线索直接得到的精确未定格计数（正文允许与已知旗配合），
`count.conn-separator` 是不带参数、无分支、恰有两个前提的平直算子，cut 是尚未
确定的目标单格 `min 1`。至少一步 source，最多两步 source；任何未进入分隔步骤的
额外 source 都会被拒绝。

- `count-fill` 收尾只把该单格写定成雷；目标格不能属于分隔的任一侧前提，因此正文
  里的“两边各有雷”是独立盘面事实。
- `bool.unique-intersection` 收尾只接受 `val: 1`：目标格恰属于分隔的一侧 source，
  该 source 恰有 1 颗雷且还留有其他未知格；unique 必须用产生该 source 的原授权
  线索与刚得分隔结果，结论恰好把所有该 source 格写完，即目标为雷、其余全为空。
  另外一侧仍是独立有雷前提。

连续探测会识别这两个链前缀；一旦匹配，就不允许再追加额外步骤。

匹配时返回唯一一张结论卡的 `cards`、`writer`、`analysis`、`items`、
`recordIndices`、`html`、`text` 和 `colors`。`analysis.chain` 分别为
`source-separator-fill` 或 `source-separator-unique`。

## 严格自校验

完整链入口不假定调用者已经替它检查 trace。`renderChain`、`render`、`html`、
`text` 在匹配该链时都会各自调用一次公共 `Certificate.verifyProof`。具体顺序与
检查如下：

1. **整个 proof 的公共证书重放。** 先 `structuredClone`，再对其完整调用
   `Certificate.verifyProof`。任何步骤、前提、结论、引用、盘面状态或编码错误都会
   直接拒绝；不会只相信传入 trace。
2. **完整 supplied trace 逐字段比较。** 将调用者传入的完整 trace 与公共重放返回的
   trace 做保留字段存在性、数组顺序和全部重放状态的深比较。普通对象、数组和 typed
   array 都用 `Reflect.ownKeys` 比较全部自有字段及其 descriptor；数组或 typed array
   上额外的字符串属性、Symbol 属性、非枚举属性，以及 descriptor 或字段值的任何变化
   都拒绝。额外步骤、额外顶层字段、删除字段、修改
   reads/premises/facts/before/after 都不例外；不接受只传步骤数组来绕过完整 trace。
3. **根证明严格闭合。**
   - proof 必须是 v2、`mode: "direct"`、`snake: true`、`total == null`；
   - 不得同时启用 `conn/multi/liar/wall/cancellation/cross/domino/outside/quad/
     triple/p/e/balance` 等其他读法；
   - `root` 只允许本形证明的标准字段，且必须是 `scope: "root"`、
     `direct: true`、`finish: { type: "goal" }`；
   - `root.imports`、`root.assumptions` 必须为空，`root.children` 不得含子节点；
   - 公共 trace 必须是根作用域、v2、`status: "proved"`、目标相同、无导入/假设/
     子节点的闭合重放。
4. **时序、scope 与索引完整覆盖。**
   - 每步的 `index`、`scope`、`version`、`step` 与根步骤一致；
   - 每步 `before` 与上一步 `after` 连续，首步前状态等于 rows 解析出的冻结盘面，
     末步 `after` 等于 trace 的最终盘面；
   - 每步 `children` 不存在或为空；
   - `Certificate.directGoalSteps` 必须按顺序恰好返回 `[0, 1, ..., n-1]`，拒绝
     不进入目标依赖链的额外步骤；
   - 唯一图卡的 `recordIndices` 必须是同一完整数组，`analysis.recordIndices`
     与返回对象顶层 `recordIndices` 亦相同。
5. **source 逐步独立重算。**
   - 用 `Core.buildAdj(N)` 保留普通数字线索的八邻读法，独立从原始 rows 重算线索
     格、八邻、未定邻格、已知旗数、扣除已知旗后的精确雷数；
   - 核对 bound 的格组严格排序、side 为 `exact`、数值为正且等于重算结果；
   - 核对 source 的 `entry.reads` 恰好覆盖该线索八邻，每格一次，读值与原始盘面
     一致；
   - 核对 trace premise 中 `{ cells, side, value, known, clue, all }` 与独立重算
     结果完全相同；
   - 核对 refs、发布事实、前提、盘面前后不变；每个 source 编号唯一，并且恰被
     分隔步骤用作一侧前提一次。
6. **separator 逐步独立重算。**
   - 只接受空 `args`、空 `children`、两步之一恰为已知旗或前置 source 的两个前提；
   - 复核 flag 在当前盘面确为旗，source 的格组仍全未定且数值保证该侧有雷，发布
     prop 与 trace premise 的 ref/prop/fact 一致；
   - cut 必须严格是单格 `side: "min", value: 1`，就是 proof 目标且当前未定，
     目标要求为雷；分隔步骤不改变盘面；
   - 按**上下左右四邻**独立构造图（不调用普通线索八邻），在去掉 cut、排除所有
     已知安全格后，从一侧广搜另一侧；两侧去 cut 后都必须仍可放雷，并且不得相通。
     一旦发现绕开 cut 的四邻通路，View 直接拒绝；
   - `count-fill` 链继续要求目标不属于任一侧前提；`unique` 链要求目标恰属于一侧
     `source` 前提，该 source 必须是 `exact 1`、格组长度至少为 2，且另一侧不含目标；
   - 复核步骤读取了当前盘面全部已知格，发布且只发布一条 cut 计数事实。
7. **count-fill 逐步独立检查。**
   - 规则只允许 `type/from`，`from`、唯一 ref 和唯一 premise 都只能消费分隔步骤
     刚发表的同一 `count` prop；
   - 唯一结论必须把该 cut 从未定写成雷；读取格、前后状态和盘面变化都必须恰好
     只改变这一个目标格；
   - fill 不得另发计数事实。
8. **unique-intersection 逐步独立检查。**
   - 只接受唯一 `args: { val: 1 }`、无 children、恰有两个前提的平直
     `bool.unique-intersection`；
   - 第一个前提必须是产生目标侧 source 的原授权数字线索，View 独立按八邻重算该
     线索当前未定邻格与扣除已知旗后的精确值，确认仍等于该 source 的 `exact 1`；
   - 第二个前提必须是分隔步骤刚发表的目标单格 `min 1`；两条 trace premise 的
     ref/prop/fact 与独立重算值都要完全一致；
   - `entry.reads` 必须逐项等于授权线索八邻中当前已知格的读取记录；
   - 结论格与顺序必须恰好等于 source 的完整未知格组：目标写雷，其余每个格写空；
     不得缺格、不得夹带组外格、不得重排；
   - 每条 claim 与每条已发表 bool 事实的 id、scope、内容和顺序必须一致；id 必须
     为正、互不重复，且不与分隔 prop id 冲突；
   - 步骤前该 source 每格都未定，步骤后只把目标写成雷、其余格写成空，其他格不得
     变化，最终状态也要与机器重放一致。
9. **组装后再次回查唯一图卡。**
   - 卡片前后盘面对应完整链首步 before 与末步 after；
   - 所有多格前提都以 `api.group` 引用并按侧着蓝/橙区，所有单格目标、单格前提和
     已知旗使用唯一字母且不重复；
   - unique 的目标 source 在卡面拆成单格 A 与其余未知格；其余格是单格时用字母，
     是多格时用 `api.group` 与区域染色，不与 A 重复叠字母；
   - 每个实际授权的数字线索都用 `api.clue` 引用并有`①/②`等序号徽标；
   - 卡片的 `newCells` 必须覆盖收尾宣布的全部格；unique 正文还必须明确说明同一
     条线索已经看到 A 是一颗雷，所以剩余区域或单格为空；
   - 返回前重新检查图卡中的集合引用、区域色、目标字母 A、单格/多格映射、标题、
     四邻说明、Wiki 锚点与 HTML 中的 `wr-blue/wr-orange` 实际染色。

## 人类可读呈现

整条链只出一张结论卡，标题直接写「A是雷」。source 的准备推导合入正文，不再单独
出「A至少一雷」中间卡，也不在正文结尾重复标题结论。

- 单格：目标固定为字母 A；单格旗或单格 source 用其他不重复字母。已知旗保留游戏
  原生旗/字母身份，不把整片已知旗摊成逐格字母。
- 多格：fill 链直接给 source 格组调用 `api.group`；unique 链把含目标的 source 拆成
  单格 A 与剩余未知格，剩余格只有一格时用不重复字母，多格时调用 `api.group`。单侧
  多格着蓝区，两侧多格分别着蓝区、橙区，颜色不超过两种；不按格展开字母。
- 线索：用 `api.clue` 生成线索徽标，并用读者能核对的原文「由线索 ①……」说明。
- 正文只使用雷、空、旗和四邻路径语言，说明 [S] 要求所有雷沿上下左右连成一条
  不分支路径、斜角不能接、两侧各有雷、已知安全格挡住其他去路、连接两边的每条路
  都必须经过 A。没有名额/容量扣减、隐藏枚举、算式或内部算子名。
- unique 链先说「A 和蓝区合起来恰有 1 颗雷」，分隔推出 A 后有雷，再追加「同一条
  线索看到的这一颗雷就在 A 上，所以蓝区全为空」。这样目标和全部安全格结论都由
  同一条原授权线索解释，不弹出孤立的 bool 结论。
- 通用说明只链接
  `api.wiki('s-four-neighbor-separator', '两片含雷时唯一跨边必经')`，对应
  `proof-wiki.html#s-four-neighbor-separator`；不使用 C 的八邻 `#conn-separator`
  读法。

原例实际公开卡文（无 HTML）为：

```text
第 1 步：A是雷。按 [S]，所有雷沿上下左右连成一条不分支的路径；斜角相邻的两格不能接上。 B是已知旗，已经是一颗雷。 由线索 ①，未翻开的蓝区恰有 1 颗雷。 已知安全格（翻开的数字格和空格）不能放雷；把它们挡开后，从一边沿上下左右逐格检查，连接两边的每条路都必须经过A。 两边各有雷，按 [S] 必须由一条上下左右的雷路连起来；这条雷路必须经过A，而雷路上的格都是雷。 四邻分隔的通用说明见两片含雷时唯一跨边必经。
```

推广例实际公开卡文为：

```text
第 1 步：A是雷。按 [S]，所有雷沿上下左右连成一条不分支的路径；斜角相邻的两格不能接上。 由线索 ②，未翻开的蓝区恰有 1 颗雷。 由线索 ①，未翻开的橙区恰有 1 颗雷。 已知安全格（翻开的数字格和空格）不能放雷；把它们挡开后，从一边沿上下左右逐格检查，连接两边的每条路都必须经过A。 两边各有雷，按 [S] 必须由一条上下左右的雷路连起来；这条雷路必须经过A，而雷路上的格都是雷。 四邻分隔的通用说明见两片含雷时唯一跨边必经。
```

10650 唯一交集原例实际公开卡文为：

```text
第 1 步：A是雷。按 [S]，所有雷沿上下左右连成一条不分支的路径；斜角相邻的两格不能接上。 B是已知旗，已经是一颗雷。 由线索 ①，未翻开的A和蓝区合起来恰有 1 颗雷。 已知安全格（翻开的数字格和空格）不能放雷；把它们挡开后，从一边沿上下左右逐格检查，连接两边的每条路都必须经过A。 两边各有雷，按 [S] 必须由一条上下左右的雷路连起来；这条雷路必须经过A，而雷路上的格都是雷。 同一条线索 ①看到的这一颗雷就在A上，所以蓝区全为空。 四邻分隔的通用说明见两片含雷时唯一跨边必经。
```

唯一交集推广例实际公开卡文为：

```text
第 1 步：A是雷。按 [S]，所有雷沿上下左右连成一条不分支的路径；斜角相邻的两格不能接上。 B是已知旗，已经是一颗雷。 由线索 ①，未翻开的A和蓝区合起来恰有 1 颗雷。 已知安全格（翻开的数字格和空格）不能放雷；把它们挡开后，从一边沿上下左右逐格检查，连接两边的每条路都必须经过A。 两边各有雷，按 [S] 必须由一条上下左右的雷路连起来；这条雷路必须经过A，而雷路上的格都是雷。 同一条线索 ①看到的这一颗雷就在A上，所以蓝区全为空。 四邻分隔的通用说明见两片含雷时唯一跨边必经。
```

## 真实无 options 原例与改条件推广

各 pattern case 的 `find()` 都直接调用真实默认
`P.proveHint(structuredClone(input))`，不传 `optionsProver`、候选或额外预算。
`check_pattern.js` 再用公共证书 registry 重放返回根；support 还逐项核对返回 proof
和公共 trace。

### 原例：冻结 r10

冻结 input：

```json
{"N":5,"rows":["??1..","??1.F","11?3.",".....","....."],"target":{"cell":14,"value":1},"evidence":[{"kind":"clue","cell":10,"value":1},{"kind":"snake"}],"snake":true}
```

- 整个 input SHA-256：
  `63a99d627ca81e62ae8356e182915919c40db35a94d4614fd5b07148fd8fefb5`
- 最小 evidence SHA-256：
  `50fd8f7e437a918fa45b0c433995fc85df2a24f2a62c5626903557a5ae97a8c9`
- 默认实际链：`source → count.conn-separator → count-fill`
- trace 索引：`[0, 1, 2]`，全部进入目标依赖链且按时序各一次
- scope：`root`；imports/assumptions/children：均为 0
- source：线索 10 独立重算得到 `[15,16]` 恰有 1 雷
- separator：已知旗 `[9]` 与 `[15,16]` 两侧都有雷，cut 为目标 `[14]` min 1
- fill：只把格 14 从未定写成雷，最终状态为 `1`
- View：唯一一张 `recordIndices: [0,1,2]` 的卡；蓝区 `[15,16]`、单格字母
  `A→14` 与 `B→9`、线索 `10→①`

### 真正改条件推广：两个独立 source、无固定旗

冻结 input：

```json
{"N":5,"rows":["??1..","??1..","11?3.",".....","....."],"target":{"cell":14,"value":1},"evidence":[{"kind":"clue","cell":2,"value":1},{"kind":"clue","cell":10,"value":1},{"kind":"snake"}],"snake":true}
```

- 整个 input SHA-256：
  `d041b853a7e9c243e0b0a48a27cfb96765d13ccd1c616c31b897eee164ea4882`
- 最小 evidence SHA-256：
  `023bb160c8b5a061915d33afb9c096299f5a4378286538d0b8ee066b38eb4bc3`
- 默认实际链：`source → source → count.conn-separator → count-fill`
- trace 索引：`[0, 1, 2, 3]`，全部进入目标依赖链且按时序各一次
- scope：`root`；imports/assumptions/children：均为 0
- 本盘没有固定旗。线索 10 独立重算出 `[15,16]` 恰有 1 雷；线索 2 独立重算出
  `[3,8]` 恰有 1 雷。两条授权线索缺一都会少一侧有雷前提，不能靠单条完成该分隔；
  两条 source 都实际进入 separator 的两个前提，且没有增加总雷数或其他证据。
- separator：两侧为 `[15,16]` 与 `[3,8]`，cut 仍为目标单格 `[14]` min 1
- fill：只把格 14 从未定写成雷
- View：唯一一张 `recordIndices: [0,1,2,3]` 的卡；蓝区 `[15,16]`、橙区 `[3,8]`、
  单格目标 `A→14`、线索 `2→①` 与 `10→②`

该推广真正改变了前提类型：从「固定旗 + 单 source」改成「两条独立数字线索各自推出
一侧有雷」，同时去掉固定旗并新增蓝/橙两个多格区域，不是只换坐标或增加无关线索。

### 唯一交集推广：source 格组从 3 格变成 4 格

冻结 input：

```json
{"N":5,"rows":[".F...","..31.","..?00","..4??","....."],"target":{"cell":2,"value":1},"evidence":[{"kind":"clue","cell":8,"value":1},{"kind":"snake"}],"snake":true}
```

- 整个 input SHA-256：
  `f156cc0c7d9a78f65cce7b36b69d8628175c4f38f6441b960feb11a8d306d700`
- 最小 evidence SHA-256：
  `389fcccea59f24365854fc02b7740a4e650486e2de64f5b2a3175954c2e44e83`
- 默认实际链：`source → count.conn-separator → bool.unique-intersection`
- source：线索 8 的未定八邻从 r9 的 `[2,3,4]` 扩为 `[2,3,4,9]`，仍精确为 1 雷；
  格 9 正是改变的关键条件，不是多放一条无关线索。
- separator：仍以旗 `[1]` 与 source 为两侧，cut 为目标 `[2]` min 1。
- unique：用原授权线索 8 与 separator 结果，把 `[2,3,4,9]` 全部写完，目标 2 为雷、
  格 3/4/9 全为空。
- View：唯一一张 `recordIndices: [0,1,2]` 的卡；目标 `A→2`、旗 `B→1`、
  剩余蓝区 `[3,4,9]`、线索 `8→①`；正文既说明分隔得 A 为雷，也说明同一条线索
  使蓝区全为空。

该推广真正改变了 source 的条件（三格变四格，且格 9 进入结论），仍由真实无 options
`P.proveHint` 自行找到同一链型；反例只去掉关键固定旗，source 仍成立而 separator
被公共算子校验拒绝。

## r9 唯一交集收尾

冻结 r9 input：

```json
{"N":5,"rows":[".F...","..31?","..?00","..4??","....."],"target":{"cell":2,"value":1},"evidence":[{"kind":"clue","cell":8,"value":1},{"kind":"snake"}],"snake":true}
```

其整个 input SHA-256 为
`5a15cd3ab7de66df3d52f3c1b75e0895869026f84a6394e4a1c21acb68739bf1`。
当前真实默认 no-options Prover 找到的是：

```text
source → count.conn-separator → bool.unique-intersection
```

`HintProofSnakeSeparatorChainView.renderChain(proof, trace)` 现在严格接受这条链并
返回一张卡：source 的原始格组是 `[2,3,4]`，卡面拆成单格 `A→2` 与蓝色剩余区
`[3,4]`；unique 结论 `2雷、3空、4空` 全部进入卡片最终状态和正文解释。

旧样例 `hint-tool/pattern_cases/s5-render-chain-10650-r9.js` 的当前默认断言已经改为
检查这张公共可读卡：入口仍调用无 options 的 `P.proveHint`，没有禁用或压低较优的
新搜索；公共 HTML/text 都必须呈现一张卡，文本解释蓝区全为空，HTML 最终盘面把 2
标成雷、3/4 标成空并给蓝区染色。

旧四步
`source → bool.domino-partner-cover-safe →
count.connected-small-region-empty → bool.unique-intersection` 的
connected-small-region View 保证继续由一份冻结旧证书保留：当前公共
`Certificate.verifyProof` 必须先接受它；旧 View 的四卡映射、`recordIndices`
`[[0],[1],[2],[3]]`、逐卡盘面状态、篡改 trace/proof 的拒绝，以及公共
HTML/text 的四卡依次盘面时序，都继续在同一验收中检查。

## 严格拒绝测试

`snake-separator-chain-support.js` 在正向验收中实际执行了以下拒绝测试：

- supplied trace 追加一步：拒绝，不能先过滤 trace 取前几步；
- supplied trace 加一个多余顶层字段：拒绝，逐字段完整比较；
- supplied trace 的数组中额外添加字符串属性：拒绝；
- supplied trace 的数组中额外添加 Symbol 属性：拒绝；
- supplied trace 的数组中额外添加非枚举属性：拒绝；
- supplied trace 的 typed array 额外添加自有字段：拒绝；
- supplied trace 修改 separator 事实值：拒绝；
- proof 内 source 数值改坏：由完整 `Certificate.verifyProof` 拒绝；
- root 追加一步：真实证明与 certificate stub 两种情况下都拒绝，不能忽略 extra；
- root 加入 import、assumption 或 children：由 View 的严格根检查拒绝；
- trace 步骤加入 children：拒绝；
- 在进程内临时让 certificate stub 放行后，单独把 source 格组改错：仍由 View
  source 独立重算拒绝；
- fill：certificate stub 放行并同步改 rows/facts/trace 打开格 13 后，两条 source
  仍成立，但旗 9 可经 `8–13–18–17` 四邻绕开目标 14；View 的独立四邻广搜仍拒绝；
- fill：certificate stub 放行且把 fill 结论同步改成安全格，View 的独立 fill 检查
  仍拒绝，因为它必须把唯一 cut 写成雷；
- unique：certificate stub 放行后把 `args.val` 改成 0，View 拒绝，因为唯一交集只
  允许 `val: 1` 推出目标雷；
- unique：把第一条前提改成不是产生目标侧 source 的线索，View 独立核对原授权线索
  后拒绝；
- unique：把一条 source 剩余安全结论换成 source 外的格，View 拒绝缺失、额外或
  顺序不符的结论；
- unique：保持结论不变但把 source 外的一个未知格在 `after` 中写成空，View 独立
  核对“只改变该 source 全部未知格”并拒绝。

这些测试只修改内存中的 clone 和进程内临时 stub，不修改任何共享文件。

## 验收命令与结果

10650 当前默认与旧四步回归、两条唯一交集样例、两条 fill 样例一次运行：

```bash
node hint-tool/check_pattern.js \
  s5-render-chain-10650-r9 \
  snake-separator-chain-unique-promoted \
  snake-separator-chain-original \
  snake-separator-chain-promoted
```

实际结果：

```text
PASS s5-render-chain-10650-r9 · source → count.conn-separator → bool.unique-intersection · 775 ms
PASS snake-separator-chain-unique-promoted · source → count.conn-separator → bool.unique-intersection；关键前提移除后拒绝 count.conn-separator · 1457 ms
PASS snake-separator-chain-original · source → count.conn-separator → count-fill；关键前提移除后拒绝 count.conn-separator · 1573 ms
PASS snake-separator-chain-promoted · source → source → count.conn-separator → count-fill；关键前提移除后拒绝 count.conn-separator · 1369 ms
```

语法检查：

```bash
node --check hint-tool/proof_snake_separator_chain_view.js
node --check hint-tool/pattern_cases/snake-separator-chain-support.js
node --check hint-tool/pattern_cases/snake-separator-chain-original.js
node --check hint-tool/pattern_cases/snake-separator-chain-promoted.js
node --check hint-tool/pattern_cases/snake-separator-chain-unique-promoted.js
node --check hint-tool/pattern_cases/s5-render-chain-10650-r9.js
```

结果为全部通过。10650 的当前默认三步唯一交集证法已由公共单卡 HTML/text 呈现，
同时旧冻结证明的公共重放和旧小区域 View 四卡回归仍在同一验收中通过。

## 父代理接入点

父代理可在 `proof_algebra_view.js` 的 `[S]`/平直直接证明分派中，先调用：

```js
HintProofSnakeSeparatorChainView.renderChain(proof, trace)
```

返回 `null` 时再落入现有
`ConnectedRegionBoundsView`、small-region 或其他既有 View。匹配完整链时，返回对象
的 `writer/cards/html/text` 已是公共视图可消费形状。

浏览器脚本早于 Certificate 或晚于 Certificate 加载都可工作：Node 端直接依赖
`proof_certificate.js`，浏览器端通过调用时惰性取得
`window.HintProofCertificate`。公共 `proof_algebra_view.js`、页面注册、Audit 与
公开 HTML/text 的最终接线由父代理完成。
