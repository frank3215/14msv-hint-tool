# normal:D:5x5/[D]5x5-8-9834@r13 原子研究

**状态（最新验收，覆盖下文中途历史状态）：**

- **错误 fallback 已撤除。** `hint-tool/proof_operators.js` 的 `proveUniqueIntersection()` 现在只做 unique-intersection；D recipe 只在 `generation.proposals()`（约 1789 行）注册一次。共享 Search 的 `preferDominoDirect` 由父层维护，本轮未修改 Search。
- **原盘默认入口与公共输出已通。** 无 options `P.proveHint` 实测返回 v2 direct 11 步证书（0 assumptions，公共重放通过），依赖链包含 `count.domino-known-mine-contact-cap`、`count.domino-partner-exclusion`、`count.remainder`、`bool.transitive`、`bool.cover`。父层已把严格整链视图接入公共 Algebra dispatch、audit 与两页；独占 support 对原盘和推广的无 options 根 trace 实测 `P.renderProofHtml`、`P.renderProofText` 均输出 5 卡，公共 audit 的 `unmet=[]`。
- **真正计数推导推广已解决。** 新独立样例 `d5-9834-r13-promoted-count.js`（四条普通线索 14=1、17=2、20=2、21=3）在无 options `P.proveHint` 下自行找到 v2 direct 11 步证书：3 次 `count.compare` 经 `bool.difference-implication` 推出 `9⇒10`，再经 `count.domino-partner-exclusion` 发布 `{3,9}≤1`，最后由 `bool.domino-partner-cover-safe` 推出目标 `3` 为空。该盘 `DominoImplication.inspect(9⇒10)` 返回 `null`，所以搭档关系不是 `uniqueSource` 几何，且合法完整模型 `[0,1,16,18,19,22,26,29,32,35]` 已核对。
- **严格整链视图已独立完成两种完整结构。** `hint-tool/proof_domino_partner_exclusion_chain_view.js` 对原盘真实 11 步证书按语义依赖压为 5 卡，对计数推导推广的默认 11 步证书也压为 5 卡：前两卡分别把两条来源计数与合并结论放在同一张有色格组图上；第 3 卡比较共同区与两个独有格；第 4 卡完整写出条件搭档与旁格排斥；第 5 卡合并已知雷接触和最终搭档覆盖。两例都恰好覆盖全部重放步骤，并严格拒绝片段、篡改轨迹、分支、假设及公共有效但多出的未解释步骤。此前把每条来源与每次比较分开的 10 卡中间稿不是最终写作，已撤下。父层已完成共享 `proof_algebra_view.js`、audit 与两页接入。
- 本轮未修改共享 `Composition / Operators / Search / Algebra / Audit / UI / Wiki / pages`（`proof_operators.js` 仅做上述已明确要求的 fallback 撤除），未 stage，未提交。

> 下文中间章节记录了研究过程中的历史状态（包括父层接线前的 7 步反证与早期推广失败尝试）；凡与本节或文末“最新验收”冲突，均以最新验收为准。

## 原盘与严格证据

源记录为 `/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/756d6ca3f95e0fc2.json`。盘面按 0-based 行优先编号：

```text
 0F  1F  2=3  3.  4?
 5=2 6=3  7.  8F  9?
10=0 11=2 12. 13=4 14.
15? 16? 17F 18. 19.
20. 21. 22. 23. 24.
```

目标为格 `23`，答案是安全。严格证据只有：

```json
[{"kind":"clue","cell":13,"value":4},{"kind":"domino"}]
```

格 `2、5、6、10、11` 只按已翻开的安全格处理，不读取数字；没有总雷数。只按线索 `13=4`、固定旗 `8、17` 和 `[D]` 检查所有未知格，共有 6 个合法盘面，目标 `23` 在 6 个盘面中都为空。这个枚举只用于核对结论确实由最小证据推出，不进入任何证明卡或证明正文。

## 新搭档排斥原子的通用命题

**命题（`count.domino-partner-exclusion`）。** 在 `[D]` 下，若已发表一条蕴含“`X` 是雷时 `Y` 一定是雷”，且 `X`、`Y` 上下左右相邻，那么对 `X` 或 `Y` 两端除彼此以外的任意正交邻格 `Z`，都有：

```text
X、Z 中至多一颗雷，即 {X, Z} <= 1。
```

前提只包含一条已发表的雷蕴含关系。`X`、`Y`、`Z` 的坐标、盘面尺寸、蕴含来自哪条规则或哪条线索都不固定；棋盘旋转、平移后命题同样成立。

**为什么成立。** `X` 是雷时，已发表的蕴含已经说明 `Y` 也是雷；`X` 与 `Y` 又正交相邻，所以此时它们只能互相作为唯一的雷搭档。若 `Z` 也是雷，不论 `Z` 是 `X` 还是 `Y` 的另一正交邻格，都会使 `X` 或 `Y` 同时有两颗正交雷邻格，违反 `[D]`“每颗雷恰有一个正交雷搭档”。因此 `X` 和 `Z` 不能同时是雷。这段推理不读取任何线索读数，只消费已发表的条件关系；它也不假设目标格、不做分类、不靠矛盾收尾。

**实现边界。** 检查器只按当前 snapshot 实际可见的 `(kind, scope, id)` 查找并匹配那条已发表蕴含，不强行要求来源与当前作用域相同；公共 runtime 仍然独立校验引用确实来自当前节点可导入的祖先事实。候选生成也遍历 snapshot 中可见的来源，但新事实的目标编号只在当前 `scope` 内分配，不把祖先来源复制成私有事实，也不把别的来源偷偷传播。检查器接受 `Z` 位于 `X` 端或 `Y` 端，且结论始终写成 `{X, Z} <= 1`，不会错误地写成 `{Y, Z} <= 1`。

**已知雷接触容量（`count.domino-known-mine-contact-cap`）。** 原盘还需要两条相邻未知对的“至多一雷”事实：若未知格 `A、B` 正交相邻，且 `A` 还正交贴着另一颗已知雷 `M`，那么 `A` 已经是 `M` 的搭档，不能再与 `B` 同为雷，所以 `{A, B} <= 1`。共享 `proof_rules.js` 的 `inspectPartnerCapPair` 已有同样的 `known-mine-contact` 见证，但 `Rules.createLocalRules(ctx)` 在原盘初始状态的 `capacityCandidates`、`clueCapCandidates`、`partnerCapCandidates` 全部返回 0：旧生成器只把配对容量包成“线索内目标必雷”的复合结论，不会单独发布 `{7,12} <= 1`、`{18,23} <= 1`。独立文件 `proof_domino_known_mine_contact.js` 把这条已有语义暴露为通用单步原子，不读取线索值、总雷数或目标。

## 原盘 11 步直接证书（公共重放）

原盘两个新 checker 已在默认 `Composition.registry` 中。手工逐步构造的 registry 仍用 `Composition.createRegistry({operators:{...CountDifference.operators}})` 打开 `[D]` 下的计数差分生成，以便对照旧原子组合；以下每一步都由公共 runtime 逐原子检查、提交，再由 `runtime.verifyProof` 回放。`Cert.directGoalSteps` 从目标 `23` 反向追踪出的依赖链正好包含这 11 步，没有分支、没有目标反设：

| 步 | 原子 | 前提 | 结论 |
|---|---|---|---|
| 1 | `count.source` | 线索 `13=4`，已知旗 `8、17` | `{7,12,14,18,19}=2` |
| 2 | `count.domino-known-mine-contact-cap` | 已知雷 `8` 贴着未知对端点 `7` | `{7,12} <= 1` |
| 3 | `count.domino-known-mine-contact-cap` | 已知雷 `17` 贴着未知对端点 `18` | `{18,23} <= 1` |
| 4 | `bool.domino-partner-implication` | `23` 的邻格 `18、22` 都已贴着已知雷 `17`，只剩 `24` | `23 雷 => 24 雷` |
| 5 | `bool.domino-partner-implication` | `14` 的未定格正交邻只有 `19` | `14 雷 => 19 雷` |
| 6 | `count.domino-partner-exclusion` | 步骤 4 的 `23 => 24`，`23` 与 `24` 正交，取 `Z=19` | `{19,23} <= 1` |
| 7 | `count.remainder` | 步骤 1 的 `{7,12,14,18,19}=2` 减去步骤 2 的 `{7,12} <= 1` | `{14,18,19} >= 1` |
| 8 | `bool.count-implication` | 步骤 3 的 `{18,23} <= 1` | `18 雷 => 23 空` |
| 9 | `bool.count-implication` | 步骤 6 的 `{19,23} <= 1` | `19 雷 => 23 空` |
| 10 | `bool.transitive` | 步骤 5 的 `14 => 19` 与步骤 9 的 `19 => 23 空` | `14 雷 => 23 空` |
| 11 | `bool.cover` | 步骤 7 的 `{14,18,19} >= 1` 加上步骤 10、8、9 的三条 `... => 23 空` | `23 空` |

关键推导是第 6 步：`23` 与 `24` 正交，已发表的 `23 雷 => 24 雷` 使它们在 `23` 为雷时互为唯一搭档；`19` 是 `24` 的另一正交邻格，所以 `19` 不能再与 `23` 同时为雷，得到 `{19,23} <= 1`。这条关系随后经已有 `bool.count-implication` 变成 `19 雷 => 23 空`，再与 `14 => 19` 传递，最后和另外两条指向 `23 空` 的关系一起覆盖 `{14,18,19} >= 1` 的全部可能位置。整份证书只读取线索 `13=4`，没有总雷数；`assumptions=0`、无子分支、目标重放后为 `0`。

独立 recipe 在**默认 `Composition.registry`** 下自行组装出同一组 11 个原子步骤。它先走局部路线（不启用比较闭包），实际首候选顺序为：

```text
count.source
→ count.domino-known-mine-contact-cap（{7,12} <= 1）
→ count.remainder（{14,18,19} >= 1）
→ bool.domino-partner-implication（14 雷 => 19 雷）
→ bool.domino-partner-implication（23 雷 => 24 雷）
→ count.domino-partner-exclusion（{19,23} <= 1）
→ bool.count-implication（19 雷 => 23 空）
→ bool.transitive（14 雷 => 23 空）
→ count.domino-known-mine-contact-cap（{18,23} <= 1）
→ bool.count-implication（18 雷 => 23 空）
→ bool.cover（23 空）
```

这 11 步全部落在 `Cert.directGoalSteps` 的目标依赖链上，只有一条 `count.source` 读取线索 `13`，没有 `count.compare`、没有目标反设、没有子分支。recipe 不把中间关系写入搜索状态：它只在本地依赖图上组合，最终整段序列逐步通过公共 `Operators` inspector 与 `State.commitChecked` 预演，再由 `runtime.verifyProof` 公共重放。

## 真正推广：从计数比较推导搭档关系，不依赖 `uniqueSource`

推广盘不复制原盘形状，也不靠“某格只有一个未定格正交邻”的唯一搭档几何；搭档关系本身来自四条普通线索的格组计数：

```text
N=6
rows  = ['?.????','?..1??','1???.?','.1?1??','??.???','??F???']
clues = [12=1, 19=1, 21=1, 9=1]，target = { cell: 1, value: 0 }，domino = true
```

四条线索的未知邻依次为：

```text
线索 12: {7,18}  = 1
线索 19: {18,26} = 1
线索 21: {16,26} = 1
线索  9: {8,16}  = 1
```

最直接的两条零差比较（符号 `[1,-1]`）是：

```text
{7,18} - {18,26} => 7 = 26
{16,26} - {8,16} => 26 = 8
```

因此手工证书可用两次 `count.compare`、两次 `bool.difference-implication` 和一次 `bool.transitive` 得到 `7 雷 => 8 雷`。通用 recipe 的代数闭包不写死这个三段形状：它把四条已授权的 exactly-one 计数和任意已发表零差关系两两做符号 `[1,-1]` 或 `[1,1]` 的组合，每次组合仍由公共 `CountDiff.checkCompare` 检查，于是自行找到一条更短的三比较路线：

```text
{8,16} - {7,18} = 0        （8 + 16 = 7 + 18）
{16,26} - {18,26} = 0      （16 = 18）
两式相减 => 8 = 7
```

一次 `bool.difference-implication` 把零差 `8 = 7` 展开成 `7 雷 => 8 雷`，不需要 `bool.transitive`。格 `7`、`8` 上下左右相邻；格 `1` 是 `7` 的另一正交邻格，且格 `1` 自己的另外两个正交邻格 `0、2` 都是已翻开安全格。于是：

1. `count.domino-partner-exclusion` 以计数比较得到的 `7 => 8` 为前提，取 `X=7, Y=8, Z=1`，得到 `{1,7} <= 1`。
2. 既有 `bool.domino-partner-cover-safe` 看到格 `1` 唯一可能成为搭档的未知正交邻格只有 `7`，而 `{1,7} <= 1` 封住了这唯一候选，所以 `1` 为空。

recipe 在默认 registry 下首候选的公共重放目标依赖链共 10 步：

```text
count.source × 4
→ count.compare × 3
→ bool.difference-implication × 1
→ count.domino-partner-exclusion
→ bool.domino-partner-cover-safe
```

其中没有任何 `bool.domino-partner-implication`，也没有旧的几何 `uniqueSource` 来源，所以这个推广确实检验了“搭档关系由计数推导”。四条授权线索都进入目标依赖链：逐条删掉任意一条，recipe 都返回 0 个完整候选。把线索 `21` 从 `1` 改成 `2` 后，四条来源与两次基础比较仍能成立，但第二次差分变成 `26 - 8 = 1`，零差组合无法再推出 `8 = 7`，`bool.difference-implication` 不发布雷蕴含，后续 `7 => 8`、`{1,7} <= 1` 与目标证明全部失效；手工的 11 步证书也同时被公共重放拒绝。该盘在 `[D]` 下恰有一个合法雷位集合 `{7,8,26,32}`（`7-8` 与 `26-32` 两对搭档），目标 `1` 在唯一模型中为空，说明推广盘本身一致且四条线索确实合用地参与了推导。support 同时保留手工 11 步 `transitive` 证书，用于证明两种计数组合路线都被公共 checker 接受；生产 recipe 走的是上面的 10 步三比较路线。

## 祖先与导入作用域

检查器和生成器都允许当前 snapshot 中可见的祖先/导入事实：

- `publishedPremise` 按 snapshot 里实际存在的 `(kind, scope, id)` 查找已发表蕴含，并核对调用方解析出的 `prop` 与存储内容一致；不再把 `ref.scope === snap.scope` 写死。
- `candidates` 遍历 snapshot 中可见的全部来源事实，因此子作用域可以以祖先事实为前件生成候选。
- `generate` 计算新事实编号时只看当前 `scope` 的事实，因此祖先事实编号 `11` 不会把子作用域的新编号推到 `12`；子作用域仍从当前 `id=1` 开始。
- 检查器不把不同来源重新私有传播：一条步骤只消费实际引用的那一条已发表蕴含，不复制、不扩展来源关系链。

公共 runtime 的嵌套重放测试放在 `d5-9834-r13-support.js` 的 `checkScope` 与 `checkRecipeScope`：根作用域先提交推广盘的 9 步计数前缀，发布根事实 `{kind:'prop',scope:'root',id:11}`（`7 => 8`）；第 10 步用 `cases` 按格 `18` 的值分成两个子作用域 `root/step:9/case:0` 与 `root/step:9/case:1`。两个子节点都只导入根事实 `11`，在子作用域内引用 `{kind:'prop',scope:'root',id:11}` 运行 `count.domino-partner-exclusion`，发布子作用域事实 `id=1` 的 `{1,7} <= 1`，再由 `bool.domino-partner-cover-safe` 得到子作用域 `id=2` 的 `1` 为空。公共 `verifyProof` 通过，两个子分支状态均为 `proved`，子作用域事实 `id=1` 没有泄漏回根作用域。

子作用域内直接调用 `Exclusion.generate` 与独立 recipe 都返回同样结果：前提保留祖先引用 `{kind:'prop',scope:'root',id:11}`，新结论编号是当前作用域的 `1`，且整段 2 步序列经公共 `runtime.inspectOperator` 检查、`State.commitChecked` 预演与公共 `verifyProof` 重放。若子节点不写 `imports`、只导入无关的祖先事实 `id=10`、或把引用的 `scope` 伪造成子作用域，公共重放或 checker 都会拒绝。未导入祖先事实时，`Exclusion.candidates` / `Exclusion.generate` 不会凭空引用祖先；recipe 可能仍用当前授权线索找到别的合法证明，但 support 逐条检查其候选步骤不引用任何未导入的祖先 ref，且把引用 `root/11` 的旧序列交给公共预演会被拒绝。即使调用方伪造一份包含祖先事实的快照，只要没有带真实 import 的 opaque 子状态，`validateSequence` 也拒绝，不能绕过公共 runtime。

## Recipe 输出规范与最小接线

`hint-tool/proof_domino_partner_exclusion_recipes.js` 只提供通用候选组装，不新增 checker，也不私有传播事实。对外导出：

```js
{
  VARIANT: 'domino-partner-exclusion',
  budgets: { nodes, relations, comparisons, implications, transitivity, candidates },
  guard(ctx, snapshot),
  generate(ctx, snapshot, objective, options), // propose 是同一生成器别名
  validateSequence(ctx, snapshot, steps, options),
}
```

- `ctx` 是公共算子语境（含 `N`、`adj`、`clues`、`domino`）；`snapshot` 是 `State.snapshot(state)`；`objective` 为 `{type:'goal', target:{cell, value}}`（也可直接给 `{cell, value}` 目标）。
- `options.state` 是真实 opaque proof state；当 snapshot 已含可见祖先/当前事实时必须传入，只有根初始空事实快照可由 recipe 自动创建预演状态。`options.registry` 默认 `Composition.registry`，`options.inspect` 默认 `Operators.createInspector(registry)`（浏览器取 `globalThis.HintProofOperators`，Node `require('./proof_operators.js')`），`options.budgets` 只限发现工作量，`options.stats` 可接收计数。预算只限制搜索量，不固定线索条数、棋盘尺寸或比较链长度。
- `generate` 逐个产出 `{ steps, provider:'composition', trust:'atomic', variant, discoveryEffort }`。`steps` 都是普通 `kind:'operator'` 步骤，`children:[]`，`premises` 引用真实可见 `(kind, scope, id)`，`claims` 的新编号只按当前 `snapshot.scope` 分配。recipe 不把中间关系提交到 state；每段候选先在临时预演状态中逐步通过公共 inspector 与 `State.commitChecked`，再检查最终目标；临时状态只用于目标核对，不会被拿来发现其他候选，也不会回写给调用方。
- `validateSequence` 用同一公共 inspector 逐步检查任意候选序列，不信任调用方自报的事实；support 用它验证整序列接受与篡改拒绝。
- 候选发现只做本地关系代数：从授权 `clues` 生成 `count.source`，复用 `Contact.candidates`、`DominoImplication.candidates`、`CountDiff.checkCompare`、`CountDiff.checkImplication`，再反复组合 `bool.transitive`、`count.domino-partner-exclusion`、`count.remainder` 与 `bool.cover` / `bool.domino-partner-cover-safe`。没有任何盘面模型枚举、隐藏反证、分类分支或固定原盘形状。局部路线优先；局部不完整时才按链式比较闭包组合计数差分，最后才回退到精确计数蕴含，避免把“计数推导搭档”的结果抢成纯几何最短。

父层接线只需在 `proof_operators.js` 的 `generation(...)` 候选迭代器数组中加一条 recipe 流，例如：

```js
Recipes.generate(ctx, snap, objective, {
  state,
  registry,
  inspect: registry === Composition.registry ? inspectOperator : createInspector(registry),
})
```

其中 `state` 必须是当前生成用的真实 opaque 状态；仅传纯 snapshot 无法建立祖先/已发表事实的重放，尤其不能绕过 `imports` 校验。父层还需保证 `proof_domino_partner_exclusion_recipes.js` 在浏览器两个页面的依赖（`Composition`、`CountDifference`、`Contact`、`Exclusion`、`DominoImplication`、`DominoCover`、`State`、`Operators`）之后加载；checker 已在父层注册进 `createRegistry`，无需再注册新 checker。此接线留在父层，本轮未修改共享文件。

## 图卡与文字

两个独立视图都只接收真实重放记录与公共 `proof_view` writer，不从原盘几何重推来源、不重新读取数字线索（`references.clues` 为空）。实际渲染例子：

- 原盘排斥卡标题为“B、A中至多一颗雷”，结论直接写在标题里；正文使用单格字母“由前置搭档结论，A是雷时，C一定也是雷。A和C上下左右相邻，所以A是雷时，它们互相成为雷搭档，各自不能再有别的雷搭档。B与A或C上下左右相邻；因此A与B不能同时是雷。所以蓝区中至多一颗雷。”其中 `A=23、B=19、C=24`。
- 原盘已知雷接触卡标题为“B、C中至多一颗雷”，正文为“已知D是雷，而且B与D上下左右相邻，所以B的雷搭档已经是D。C与B上下左右相邻；B不能再以C为雷搭档。所以蓝区中至多有一颗雷。”其中 `B=7、C=12、D=8`。
- 推广盘排斥卡标题为“A、B中至多一颗雷”，正文由前置搭档结论 `7 => 8` 推出 `1` 与 `7` 至多一雷；前置引用回调收到的是真实的根作用域事实 `{kind:'prop',scope:'root',id:11}`。子作用域渲染同一原子时，引用保留祖先 `scope/id`，不会改写成子作用域。

标题全部是已推出的雷/空结论，没有“计数扣减”“反证”等做法标题；正文只用雷、空、搭档、上下左右和区域颜色，使用单格字母与共同区域颜色。每个新原子在对应步骤各生成一张卡，不把多个原子揉成一张长条件网络卡，也不引入坐标、算式或未授权线索。视图对篡改的前后状态、结论、来源 `prop`、来源 `ref`、作用域、参数、前提数量和 `[D]` 开关均会抛错。

## 拒绝测试与关键前提

`d5-9834-r13-rejections.js` 用公开重放与独立 checker 覆盖下列拒绝：

1. **排斥 checker。** 原盘 `23 => 24` 下，`Z=18、22`（`X=23` 端）与 `Z=19`（`Y=24` 端）的 `{X,Z} <= 1` 都被接受；移除 `[D]`、`X、Y` 非正交、`Z` 不在两端正交邻集合、结论漏掉 `X`、把结论写成 `{Y,Z}`、错误 `side/value/cells` 长度或重复格、伪造前提 `prop`、不存在的 `ref`、错误 `scope/id`、步骤原文 `ref` 与解析前提不一致、缺失/多余前提、多条结论、多余 `args` 或非空 `children`、错误算子名全部被拒绝。
2. **已知雷接触 checker。** `{7,12}`、`{18,23}`（以及反序 `{12,7}`）被接受；移除 `[D]`、没有已知雷接触的 `{20,21}`、非正交 `{18,24}`、端点已赋值、错误结论形式、前提/参数/子步骤/算子名全部被拒绝；实现从不信任候选自报的见证，只从盘面状态重算已知雷接触。
3. **原盘公共重放。** 移除 `[D]`、保留 `[D]` 但把 `Z` 改成非端点正交邻（如 `{1,23}`）、把排斥结论换成另一个数学有效的 `Z=18`（破坏下游对 `Z=19` 的依赖）、引用错误蕴含、多一个前提，都会使公共 `verifyProof` 拒绝。只把授权线索 `13` 从 `4` 改成 `3` 后，原证书在第 1 步就失败；此时存在明确反模型 `雷格 = {0,1,3,8,12,17,23,24}`：固定旗保留，四对搭档 `0-1、3-8、12-17、23-24` 都满足 `[D]`，线索 `13` 看到 `8、12、17` 恰为 3 雷，目标 `23` 为雷。这证明读数 `4` 与 `[D]` 搭档规则都真实参与结论，不能仅凭局部几何无条件排除 `23、24` 配对，也不能把其他数字读数或总雷数偷偷加入证明。补充枚举核对：线索 `13=4` 时 6 个合法盘面目标全为空；线索 `13=3` 时有 8 个合法盘面，其中 2 个目标 `23` 为雷。
4. **推广公共重放。** 移除 `[D]`、保留 `[D]` 但把排斥 claim 的 `Z` 改成非端点正交邻 `15`、把 `Z=1` 换成另一个数学有效的 `Z=2`（使最后覆盖无法封住格 `1` 的唯一候选 `7`）都被拒绝。线索 `21` 从 `1` 改成 `2` 时，四条来源和两次基础比较仍成立，但第二次比较得到非零差 `1`，两次比较的零差组合无法推出 `8 = 7`，`bool.difference-implication` 不发布雷蕴含，新原子也就没有 `7 => 8` 前提可用；把同一改动套回手工推广证书同样被公共重放拒绝。
5. **作用域与公共 runtime。** 子节点省略 `imports`、只导入无关祖先事实、把祖先引用伪造成当前 `scope` 都会被拒绝；直接对子快照调用 checker 时，正确的祖先 `ref` 被接受，伪装成当前作用域的 `ref` 被拒绝；未导入祖先事实时 `Exclusion.candidates` 不再给出引用祖先的候选，recipe 候选也不引用未导入的祖先 ref。即使调用方伪造含祖先事实的快照，缺少真实 import 的 opaque state 时 `Recipes.validateSequence` 仍拒绝，不能绕过公共 runtime。
6. **视图篡改。** 对排斥卡与接触卡真实重放记录分别篡改 `after`、claim 格/值、前提 `prop`、前提 `scope/id`、步骤前提、`args`、多余前提、`before` 已知格或 `[D]` 开关，全部抛错；共 17 个视图篡改拒绝用例。祖先作用域的排斥卡用真实子重放记录渲染成功并保留祖先引用。
7. **recipe 候选拒绝。** 原盘移除 `[D]` 后 recipe 0 候选；推广盘逐条删掉任意一条授权线索都得到 0 个完整候选；把线索 `21` 从 `1` 改成 `2` 后 0 候选；把 recipe 输出的排斥 `Z` 改成非端点邻 `15` 或把前提 ref 改成不存在的 `999`，`Recipes.validateSequence` 与公共 `verifyProof` 都拒绝。对含可见事实的快照只伪造 snapshot 而不传真实 state，`validateSequence` 返回 `state-required-for-visible-facts`。

## 至少五种真正不同的抽象尝试

1. **直接沿用生产入口。** 默认 `P.proveHint`、`alternatives:true` 与网页出厂偏好都只返回七步 v1 反证；不延长预算的 `atomicOnly` 探针仍返回“未找到完整证明”。默认证书看得到同一块盘面，却从“假设 `23` 为雷”走向线索 `13` 最多只能有 3 雷，属于禁止的反证形式。

2. **把固定雷的搭档要求发布成格组计数。** 对“未配对固定雷的未知正交邻恰有一雷”建立独立原型后，可得到 `{3,7}` 恰一雷、`{12,18,22}` 恰一雷；它们能与线索 `{7,12,14,18,19}` 恰两雷做普通计数组合，但所有新计数格组都不含目标 `23`，搭档覆盖还需要目标与每个候选共同落入至多一雷组，仍缺 `{23,24}` 这一环。

3. **加入三格块至多两雷。** 对每个中心格及其任意两个正交邻格生成“至多两雷”，可把固定雷扣除后得到 `{18,23} <= 1`、`{22,23} <= 1`，却只能写出 `{19,23,24} <= 2`。它允许 `23、24` 同为雷而 `19` 为空，推不出目标为空。

4. **加入“贴着固定雷的相邻对至多一雷”。** 本轮的 `count.domino-known-mine-contact-cap` 正是这条路线：它能一次给出 `{7,12} <= 1`、`{18,23} <= 1`、`{22,23} <= 1`，配合既有蕴含生成与下游覆盖可解释多项关系，但单靠它仍缺少第三条目标邻格 `24` 的互斥事实。

5. **拆成条件配对与条件计数残格。** 让蕴含与残格反复组合，能得到 `23 雷 => 19 空`；再把 `19` 作为雷继续推线索残格，又会停在 `23 雷 => 19 雷`。每一步单独都能重放，但最终需要反证或长传播宏才能收束，均不符合直接、原子、可读的约束。

6. **先给下游搭档覆盖器补上缺的事实。** 临时只注入三条“至多一雷”事实，现有生产生成器一步选出 `bool.domino-partner-cover-safe` 并证出 `23` 安全。这证明链路后半段已经完整，问题只在第三条事实的来源。

7. **只看普通计数与三格块容量。** 把配额、线索和三格块至多两雷写成线性约束，仍可令目标 `23=1`；再加上“每颗雷至少要有一个正交雷邻”的含减项约束后，线性松弛中目标值最高只能到 `8/9`，整数解才排除目标为雷。相应取整证书含九倍权重，既不简单，实质上仍依赖同一前件的传播冲突。

8. **检查旧的非局部配对容量与局部网络规则。** 根状态 `Rules.createLocalRules(...).capacityCandidates`、`clueCapCandidates`、`partnerCapCandidates` 均为空；旧 `domino-partner-cap-mine` 只能把配对容量藏在一张“线索内目标必雷”的长结论里，其搭档饥饿见证还要求支持线索看到固定雷的全部候选，而格 `17` 的候选 `22` 不在线索 `13` 的八邻中；旧 `domino-local-network-fill` 已因不可解释而禁用，不能把六步传播再包一层。

9. **本轮收口：搭档排斥原子 + 通用 recipe。** 不再从目标反推或把目标与候选强行凑成三格块，而是消费一条已发表的雷蕴含 `X => Y`，在 `[D]` 与 `X、Y` 正交的条件下直接排斥两端其余正交邻格。原盘取 `X=23、Y=24、Z=19` 得到 `{19,23} <= 1`，无需 `{23,24} <= 1` 或长反证；推广盘用三步比较与一次差分蕴含从四条线索推出 `7 => 8`，取 `X=7、Y=8、Z=1` 得到 `{1,7} <= 1`，验证该原子能接在非 `uniqueSource` 的计数搭档关系之后。recipe 把已有的计数来源、接触容量、蕴含、比较、传递、排斥、余量与覆盖原子按依赖关系组装成可公共重放的完整序列，不按原盘布局写死组合。

## 默认入口、已有生成缺口与精确断点

**共享默认入口实测（`d5-9834-r13-diagnostic.js` 与 support 的 `probeDefaultEntry`）：**

- 默认 `P.proveHint(input)`：`ok=true, version=1, verified=true, assumptions=1, traceSteps=7, clueCells=[13], total=null`。v1 证书没有 `mode` 字段，但公共重放含一条目标反设，实际是反证；ops 为 `domino-run-cap × 2 → domino-partner-mine/safe × 2 → domino-partner-mine/safe → domino-no-partner-safe`。
- `alternatives:true` 加网页出厂偏好：同样只得到 `assumptions=1, traceSteps=7` 的七步反证。
- `atomicOnly:true, avoidRefutation:true`（沿用默认原子预算，不延长）：`ok=false`，错误为“统一算子搜索在本次预算内未找到完整证明”；`direct=false`。
- support 的 `probeDefaultEntry()` 实测同样报告 `direct:false`，所以独立验收输出明确打印 `OPEN default`，没有把默认入口未接通冒充为完成。

**父层已完成的共享接线（不在本轮写集）：**

- `Composition.createRegistry` 已引入并注册 `count.domino-partner-exclusion` 与 `count.domino-known-mine-contact-cap` 的 checker 与生成器，默认与扩展 registry 都能看见它们。
- 默认 `Operators.generate` 通过 registry 遍历生成这两个原子的单步候选；原盘与推广盘所需的单步原子不再缺生成器。
- 两个页面已由父层调整模块加载顺序，使两个原子模块在 `proof_composition.js` 前加载。

**仍需父层完成的具体断点：**

1. **`Operators.generate` 尚未接入 recipe 迭代器。** `proof_operators.js` 的 `generation(...).proposals()` 目前只遍历 registry 单步算子，没有调用 `proof_domino_partner_exclusion_recipes.js`。因此默认 `P.proveHint` 的 atomic 搜索在每个状态只能看到单步原子，无法在现有预算内自行串出原盘 11 步或推广盘 10 步的直接依赖链。最小接线是在候选迭代器数组加入：

   ```js
   Recipes.generate(ctx, snap, objective, {
     state,
     registry,
     inspect: registry === Composition.registry ? inspectOperator : createInspector(registry),
   })
   ```

   真实 opaque `state` 必须一起传入；recipe 不会信任伪造的纯 snapshot，也不私有传播中间关系。recipe 自身的默认 registry 生成、公共 inspector 逐步预演和 `Cert.createRuntime(...).verifyProof` 公共重放已在 support/rejections 中通过，缺的只是父层搜索入口这一条流。

2. **页面尚需加载独立 recipe 脚本。** `index.html` 与 `index-friendly.html` 需要按依赖顺序加入 `proof_domino_partner_exclusion_recipes.js`，再让 `Operators.generate` 使用它。本轮不改页面。

3. **旧生成器的接触容量缺口仍由独立原子补齐。** 原盘初始状态下，`Rules.createLocalRules(ctx)` 的 `capacityCandidates`、`clueCapCandidates`、`partnerCapCandidates` 都返回 0，旧生成器只把配对容量包在“线索内目标必雷”里；独立 `count.domino-known-mine-contact-cap` 已发布 `{7,12} <= 1` 与 `{18,23} <= 1`，并已注册进默认 registry。

4. **共享 `count.compare.generate` 的 `[L]/[B]` 门控仍然存在，但不是 recipe 的阻塞。** 默认生成函数只在 `ctx.liar === true || ctx.balance === true` 时产出；在 `[D]` 推广盘上直接调用默认生成器得到 0 条候选（support 的 `assertRegistryBoundary` 实测）。独立 recipe 不依赖这个默认生成器：它在本地把 exact 计数与已发表零差关系按 `[1,-1]`、`[1,1]` 组合，对每一对候选显式调用公共 `CountDiff.checkCompare` 校验，再走公共 `bool.difference-implication` / `bool.transitive` 等 checker。所以推广盘三比较链在默认 registry 下即可生成并公共重放，无需修改共享比较 guard。若有人单独依赖 `count.compare.generate` 做 `[D]` 搜索，它仍会被该门控挡住；这属于父层共享生成策略，不在本轮改动范围。

## 精确写集与验收结果

本轮只改动以下独立文件（未修改共享 `Composition/Operators/Search/UI/Wiki/pages`，未 stage，未提交）：

```text
hint-tool/proof_domino_partner_exclusion_recipes.js
hint-tool/proof_domino_partner_exclusion.js
hint-tool/proof_domino_partner_exclusion_view.js
hint-tool/proof_domino_known_mine_contact.js
hint-tool/proof_domino_known_mine_contact_view.js
hint-tool/pattern_cases/d5-9834-r13.js
hint-tool/pattern_cases/d5-9834-r13-promoted.js
hint-tool/pattern_cases/d5-9834-r13-support.js
hint-tool/pattern_cases/d5-9834-r13-rejections.js
hint-tool/pattern_cases/d5-9834-r13-diagnostic.js
docs/research-d5-9834-r13.md
```

验收命令与结果（实际运行输出）：

```bash
node hint-tool/pattern_cases/d5-9834-r13-support.js
# PASS original · normal:D:5x5/[D]5x5-8-9834@r13 · 11 steps · 公共重放与两张视图通过
# PASS promoted · promotion:D:6x6/count-derived-partner-exclusion · 11 steps · 计数推导搭档关系 + 排斥 + 覆盖
# PASS scope · 子作用域导入祖先 {"kind":"prop","scope":"root","id":11} · 新编号 1
# PASS recipe · 原盘 11 步 · 推广盘 10 步 · 比较 3 次 · 子作用域祖先引用 {"kind":"prop","scope":"root","id":11}
# OPEN default · 无 options P.proveHint 当前为 refutation · assumptions=1 · traceSteps=7；需父层接入 Operators recipe 钩子

node hint-tool/pattern_cases/d5-9834-r13-rejections.js
# PASS rejections · 排斥与接触 checker、原盘/推广/scope/recipe 公共重放与视图篡改全部按预期拒绝或接受
# recipeRejections: noDomino rejected; each of 4 dropped clues rejected;
#   changedClue21 rejected; tamperedSequence rejected false;
#   forgedAncestorSnapshot rejected without import state

node hint-tool/pattern_cases/d5-9834-r13-diagnostic.js
# defaultDirect=false
# normal/preferred: version=1 refutation assumptions=1 traceSteps=7 verified=true clueCells=[13] total=null
# atomic: ok=false（统一算子搜索在本次预算内未找到完整证明）
```

**历史阶段结论（已被文末“最新验收（覆盖前文历史状态）”覆盖）：** 当时独立数学命题、两个 checker、通用 recipe 候选组装、默认 registry 公共重放、祖先作用域引用和拒绝测试已经完成；默认 `P.proveHint` 的无 options 直接证明当时仍受父层搜索入口限制。该历史断点现已由父层 `preferDominoDirect` 与生产 recipe 钩子解除，以下最新验收为准。

## 最新验收（覆盖前文历史状态）

### 默认入口与严格整链视图

1. **错误 fallback 已撤除。** `hint-tool/proof_operators.js` 的 `proveUniqueIntersection()`（当前约 1865 行）只遍历 `uniqueCandidates(...)` 返回 unique-intersection，不含任何 D recipe 或其他完整证明 fallback。D recipe 只在 `generation.proposals()`（当前约 1790 行）进入统一候选流一次，传递真实 opaque `state`、`registry` 与公共 `inspect`。
2. **原盘无 options 默认结果。** `P.proveHint(originalInput)` 现返回 v2 direct、11 步、0 assumptions，公共 `P.verifyProof` 通过。算子顺序是：
   `count.source → count.domino-known-mine-contact-cap → count.remainder → bool.domino-partner-implication × 2 → count.domino-partner-exclusion → bool.count-implication → bool.transitive → count.domino-known-mine-contact-cap → bool.count-implication → bool.cover`。
3. **双结构 strict 整链视图。** 独立文件 `hint-tool/proof_domino_partner_exclusion_chain_view.js` 导出 `Object.freeze({ analyze, inspect, render })`：
   - `analyze(proof, trace?)`：合法完整链返回分析信息，否则返回 `null`；省略 `trace` 时自行调用公共 `Certificate.verifyProof`，传入时要求与实际公共重放完全一致。
   - `inspect(proof, trace?)`：返回 `{ ok: true, info }` 或 `{ ok: false, error }`。
   - `render(proof, trace?, options?)`：合法完整链返回含 `cards/html/text` 的读本结果，否则返回 `null`。
   它只接受无总雷数、无混合规则、无 imports/assumptions/分支、目标为空的完整 v2 direct `[D]` 根证明，并按末步与依赖图区分 `kind: 'remainder-cover'`（原盘 5 卡）和 `kind: 'count-derived'`（计数推广 5 卡）。所有格号、线索号、上下界与路线顺序都从真实公共重放读取；不保存样本坐标或步骤下标。原盘下界格组 `R` 可变化，每格一张路线卡，总卡数为 `|R|+2`，限制 `|R|≤8` 以保证不超过 10 卡。
4. **原盘 5 卡内容。** 标题依次是“紫区中至少有一颗雷”“E是雷时，A为空”“F是雷时，A为空”“J是雷时，A为空”“A为空”。正文始终使用条件前件（如“A若是雷，就只能与B做搭档；C与A相邻，不能再同时成为雷”），将未知格的条件雷写成完整前提；首卡标出线索序号，正文链接 `domino-known-mine-contact` 与 `domino-partner-exclusion` 两个 Wiki 锚点。视图按语义依赖分组，不按固定下标分组；原盘真实 11 步每步恰由一张卡拥有，除末卡外每个已发表中间结论都被后续卡引用。
5. **严格拒绝验收。** 片段、单独 steps 数组、篡改前提、参数或状态、分支轨迹、缺中步、公共重放本身就拒绝的病证、公共有效但多出的未解释步骤、非 `[D]`、反证模式、imports、assumptions、根分支与改盘面事实均被拒绝。原盘与计数推广各自实测 17 项严格拒绝全部通过；`d5-9834-r13-rejections.js` 也复跑两例。

### 真正计数推导搭档关系的默认推广

1. **盘面与完整模型。** `hint-tool/pattern_cases/d5-9834-r13-promoted-count.js` 为 6×6 `[D]` 盘，rows 为 `['.F..?.', '.??..?', '..1?.2', '..23.?', '.?..?.', '......']`，授权四线索是 `14=1、17=2、20=2、21=3`，无总雷数，目标 `3` 为空。合法完整模型是 `[0,1,16,18,19,22,26,29,32,35]`，满足四线索、`[D]`、已知旗与所有已翻开安全格。
2. **默认入口自行消费计数搭档关系。** 无 options `P.proveHint` 反复实测均返回 v2 direct、11 步、0 assumptions，公共重放通过。算子顺序是：
   `count.domino-known-mine-contact-cap → count.source × 4 → count.compare × 3 → bool.difference-implication → count.domino-partner-exclusion → bool.domino-partner-cover-safe`。
   三次公共 `count.compare` 推出零差关系，再由 `bool.difference-implication` 发表 `9 雷 ⇒ 10 雷`；初始盘上 `DominoImplication.inspect(9⇒10)` 返回 `null`，说明它不靠 `uniqueSource` 几何唯一搭档。随后 `count.domino-partner-exclusion` 消费该已发表关系，排斥 `9` 端旁的 `3`，发表 `{3,9}≤1`；与接触容量 `{2,3}≤1` 一起由覆盖原子推出 `3` 为空。计数关系、排斥和覆盖都由默认搜索自行发现，未换用独立 recipe 或延长预算。
3. **推广证书的 5 卡完整读本。** 同一 `chain_view` 把默认 11 步并入 5 张可读卡，每步仍恰好归一张卡且全部被后续真实依赖消费：
   - **第 1 卡：** 在同一张蓝、橙两色格组图上写出两条授权线索各自的未知格组与雷数，并直接比较两个不重合格组，推出合并后的格组恰有 4 雷。该卡拥有首组的两条 `count.source` 与一次 `count.compare`，不再把初等来源拆成独立卡。
   - **第 2 卡：** 用同样的格组对照写出另外两条线索及第二次不重合合并，推出另一组恰有 4 雷；同样合并两条来源与比较。
   - **第 3 卡：** 在当前图上用共同蓝区对照两个独有格 `9`、`10`。第 1 卡的两组计数是“共同蓝区 + `9`”，第 2 卡的两组计数是“共同蓝区 + `10`”；共同部分相同、总数也相同，直接得到 `9`、`10` 同为雷或同为空。
   - **第 4 卡：** 由第 3 卡写完整条件关系：`9` 若是雷则 `10` 也是雷；两格正交，所以此时互为唯一搭档；相邻的 `3` 不能再同时成为雷，因此 `{3,9}` 至多一雷。正文不把未知的 `9` 写成已知雷。
   - **第 5 卡：** 先完整说明已知雷 `26` 使 `{2,3}` 至多一雷，再引用第 4 卡的 `{3,9}` 至多一雷。正文把两格上界直接写成单格字母“A与E”“A与B”，不把绿框目标格包成区域名称。这两组恰好封住目标 `3` 的全部正交未知邻格，由 `[D]` 每颗雷必须有搭档推出 `3` 为空。
   把来源与比较拆成 10 张初等卡的中间稿已否决；当前每张来源比较卡都同时展示两组格、授权线索和合并结论，共同区比较也有单独图示，没有靠三段文字算式冒充直观证明。
4. **旧推广盘不算默认计数推广。** `d5-9834-r13-promoted.js` 的独立原子证书仍可公共重放，但该盘默认无 options 当前走 6 步 v1 旧链（`domino-partner-mine / domino-no-partner-safe / clue-unit / domino-partner-safe`），没有消费 `count.domino-partner-exclusion`。因此它保留作原子与 recipe 的独立验收样例，不能充当“默认入口使用计数搭档排斥”的推广证据。
5. **尝试次数。** 真正计数搭档关系的默认推广按留档盘面计共 2 次实质尝试：旧 `promoted.js` 未让默认消费新原子；新 `promoted-count.js` 一次成功，在 5 次上限内。另在数学抽象层面已记录 9 种不同尝试（路线 1–9），超过至少 5 种的要求。

### 可见祖先事实与 scope 保证

`count.domino-partner-exclusion` 的 `publishedPremise` 与 `candidates/generate` 按 snapshot 中实际可见的 `(kind, scope, id)` 匹配已发表蕴含，不写死 `ref.scope === snap.scope`。生成的新事实编号只在当前 scope 内分配，不把祖先或导入事实复制为当前 scope 的私有事实。公共 runtime 仍独立验证引用是否经真实 import 可达：`d5-9834-r13-support.js` 与 `d5-9834-r13-rejections.js` 已验证子作用域引用根事实 `{"kind":"prop","scope":"root","id":11}` 时，排斥发布当前 scope 的 `id=1`，公共重放通过；省略 import、导入无关事实、伪造当前 scope 引用，或仅伪造快照而不给真实 opaque state，均被拒绝。该验收在本轮复跑仍通过。

### 公共默认输出、审计与已知边界

1. **公共默认输出与审计已由独占 support 验收。** 对原盘和四条线索计数推广都只调用无 options `P.proveHint(input)`，不传 registry 或候选钩子；随后直接对返回证明调用公共 `P.verifyProof`、`P.renderProofHtml`、`P.renderProofText` 与 `Audit.auditProof`。两例根 trace 都以 `root` 开始、无 imports、无 assumptions、无子分支；公共 HTML 与 Text 都按实际输出解析出 5 张卡，标题与严格整链一致；公共 audit 的 `renderedCardCount=5` 且 `unmet=[]`。页面浏览器人读仍由父层另行检查，本文件不把独立测试冒充浏览器验收。
2. **共享 `count.compare.generate` 的 `[L]/[B]` 门控未改。** 在 `[D]` 下单独调用这个共享默认生成器仍返回 0 条；这是父层共享生成策略边界。独立 recipe 逐条候选显式调用公共 `CountDiff.checkCompare` 校验计数比较关系，再通过公共 checker 提交，因此默认统一入口已经找到推广证书，无需放宽该 guard。
3. **无其余 D 数学、公共重放或公共输出待项。** 当前独立写集的全部验收命令通过；原盘 5 卡与推广 5 卡已经由父层接入共享 dispatch、audit 与两页。

### 最终复跑结果

```bash
node hint-tool/pattern_cases/d5-9834-r13-chain.js
# PASS chain · 5 卡覆盖 11 步公共重放 · 条件前提/Wiki/自校验通过 · 17 项严格拒绝
# PASS promoted-chain · 5 卡覆盖 11 步默认证书 · 条件前提/Wiki/自校验通过 · 17 项严格拒绝

node hint-tool/pattern_cases/d5-9834-r13-support.js
# PASS original · ... · 11 steps · 公共重放、两张单步视图与严格 5 卡整链通过
# PASS promoted-atoms · ... · 11 steps · 独立证书：计数推导搭档关系 + 排斥 + 覆盖
# PASS chain · 原盘严格整链 5 卡 · ...
# PASS scope · 子作用域导入祖先 {"kind":"prop","scope":"root","id":11} · 新编号 1
# PASS recipe · 原盘 11 步 · 推广盘 10 步 · 比较 3 次 · 子作用域祖先引用 {"kind":"prop","scope":"root","id":11}
# PASS default · 无 options P.proveHint 直接证明 · 11 步 · assumptions=0 · 公共 HTML/Text 5 卡 · audit unmet=[]
# PASS promotion-default · 无 options P.proveHint 计数推导搭档关系 · 11 步 · 比较 3 次 · 排斥/覆盖 · 几何唯一搭档来源=false · 严格整链 5 卡 · 公共 HTML/Text 5 卡 · audit unmet=[]

node hint-tool/pattern_cases/d5-9834-r13-rejections.js
# PASS rejections · 排斥与接触 checker、原盘/推广/scope/recipe 公共重放与视图篡改全部按预期拒绝或接受；原盘 5 卡与推广 5 卡 strict 整链各 17 项拒绝

node hint-tool/pattern_cases/d5-9834-r13-diagnostic.js
# normal/preferred/atomic 均为 v2 direct、11 步、assumptions=0、verified=true

node hint-tool/check_pattern.js d5-9834-r13 d5-9834-r13-promoted-count
# PASS d5-9834-r13 · 默认 11 步直接证书生产发现与公共重放通过
# PASS d5-9834-r13-promoted-count · 默认 11 步直接证书生产发现与公共重放通过
```

### D 独立写集

```text
hint-tool/proof_domino_partner_exclusion_recipes.js
hint-tool/proof_domino_partner_exclusion.js
hint-tool/proof_domino_partner_exclusion_view.js
hint-tool/proof_domino_partner_exclusion_chain_view.js
hint-tool/proof_domino_known_mine_contact.js
hint-tool/proof_domino_known_mine_contact_view.js
hint-tool/pattern_cases/d5-9834-r13.js
hint-tool/pattern_cases/d5-9834-r13-promoted.js
hint-tool/pattern_cases/d5-9834-r13-promoted-count.js
hint-tool/pattern_cases/d5-9834-r13-support.js
hint-tool/pattern_cases/d5-9834-r13-rejections.js
hint-tool/pattern_cases/d5-9834-r13-chain.js
hint-tool/pattern_cases/d5-9834-r13-diagnostic.js
docs/research-d5-9834-r13.md
```

共享侧仅保留此前获授权的 `proof_operators.js` 接入（撤掉 `proveUniqueIntersection` 的 D fallback，并把 recipe 接入 `generation.proposals`）；Search 的 `preferDominoDirect` 由父层维护。本轮最新收口没有再改共享 `Composition / Operators / Search / Algebra / Audit / UI / Wiki / pages`，未 stage，未提交。
