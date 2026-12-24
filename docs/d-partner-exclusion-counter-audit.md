# [D] 搭档排斥与已知雷接触的独立反审计

审计日期：2026-12-25（UTC+08:00）。工作树基线 `b57f7d40cdc7276aae06710e7132cab5bd3ab15d`。

## 结论

- **06:13 并发快照修正。** 下文首次验收时（`proof_operators.js` 哈希 `11dc240e…`），原盘无 `options` 的 `P.proveHint` 确实返回 11 步 v2 直接证明。父层随后在 06:11:29 把该文件更新为 `b6771c2a40d785ad1381cd6735fabe08141a5c8962e5467e83d7710ecf74daaa`（增加了独立 recipe 的候选入口）之后，截至 06:13:28 复测，原盘无 `options` 已经回到 7 步 v1 反证、1 个假设；网页出厂偏好也没有改变这个选择。实测中显式传 `{ atomicOnly: true, avoidRefutation: true }` 能得到 11 步 v2 直接证明和 11 张卡。因此“原盘 11 步 v2 直接链及 11 卡可生成”仍成立，但“无 `options` 默认已接通”在当前工作树快照下不成立，需父层复核搜索优先级。推广盘的无 `options` 结果仍是旧的 6 步 v1 几何直接证明，没有使用新排斥。
- 两条新原子本身数学成立，当前 checker 没有从 `A 是雷 => B 是雷` 反向推出 `B 是雷 => A 是雷`，也没有推出错误的 `{B,C} <= 1`。
- 首次验收快照（`11dc240e…`）中，原盘 `normal:D:5x5/[D]5x5-8-9834@r13` 的公共默认入口已接通：`P.proveHint` 不传 `options` 返回 11 步 v2 直接证明，0 个假设，实际使用两条新原子，只读取最小证据中的线索 `13`，不读取总雷数；公共重放通过，公共 Render 能输出全部 11 张步骤卡。该“默认已接通”状态被上方的 06:13 并发快照修正取代。
- 原盘的 11 张卡满足“直接证明、无隐藏反证、无错误已知格”的底线，但超过 10 张，且第 7、10 张只是把上一步的两格上界改写成蕴含，第 11 张又把三条覆盖关系的对应关系压成一句“覆盖范围内无论哪一格有雷”。这两点应作为长证明可读性缺口处理。
- 四计数推广的独立 recipe、作用域导入和整条公共重放成立：默认 registry、不传数学选项时，直接调用 `Recipes.generate` 得到 10 步直接证明，四条线索 `9、12、19、21` 全部进入依赖链，`P.verifyProof` 通过。
- 但推广盘的公共默认入口没有选中这条 10 步链。对同一个输入不传 `options` 调用 `P.proveHint`，得到的是已有的 6 步 v1 几何直接证明，只使用线索 `12、9` 和已知雷 `32`；它甚至不需要线索 `19、21`。所以该样例只证明了“新 recipe 自己能组出四计数证法”，没有证明“默认搜索必须使用四条线索和新排斥原子”。这不构成错误证明，但使该样例作为“真推广默认验收”失效。
- 当前公共 Render 不能呈现上述 10 步四计数证书：`P.renderProofHtml` 与 `P.renderProofText` 都在 `count.compare` 抛出 `尚未支持的推导图卡：count.compare`。因此这条链目前无法完成逐卡人工审核；这是 Algebra/UI 接线阻塞。`bool.difference-implication` 在当前 `checkedCountText` 的算子白名单中也没有分支，修掉首个报错后仍会在同一处被挡住。
- `docs/d-partner-exclusion-wiki-fragment.html` 的数学内容正确，特别是第 55 行明确否定了 `B => A` 和 `{B,C} <= 1` 的错误推广。仅标题“A 的搭档只能是 B”省略了“若 A 是雷”的条件，可改成条件句更稳妥；正文已经交代清楚，不构成数学错误。

## 被审内容指纹

共享文件在审计期间发生过并发修改：`hint-tool/proof_algebra_view.js` 初测时为
`807c491ae4d6d6544a605af33d5418ebe3b87183db89a89ea86984a744877858`，
随后更新为下表的值；下表和全部最终结果均按更新后的
`6c98e6e543a33487acf679cade875ba709a4f61543db44192b77f192dc19ce79`
复测。两条新原子、recipe 和 view 的哈希在审计前后未变。

```text
6e70d2d6fa0042056fe54c380175f298b213ce8e2ab0e54f6d4b53b09fa39aa7  hint-tool/proof_domino_partner_exclusion.js
b797d09f953ce9f8ac257a9e39e151d44e546b6b986bde857aff061ea3e97885  hint-tool/proof_domino_partner_exclusion_recipes.js
c563dde690ea3af6884f4eb489615d9bb37aa512b0297e397b743efca94a2eb6  hint-tool/proof_domino_partner_exclusion_view.js
8163c5fb1f37d7eb2b7ec3d2968f684f2e146575886533565da0d52775fcabb6  hint-tool/proof_domino_known_mine_contact.js
141127c63534d161a9195a8c37908ab3af756ef470504c494709a31dce05b812  hint-tool/proof_domino_known_mine_contact_view.js
e592018541856752e5de341e5bc434cdbffd549d0dd8d2df6d776d347dbf313a  hint-tool/proof_composition.js
11dc240ebea120f6fce9358fc17d49dd2a82a2b7b69e475a873d02b54b809c2a  hint-tool/proof_operators.js
04c15f05df05156f9f83a0ec53aef2e63b2f7b4b69e98937b7180b1e6d8669c6  hint-tool/proof_certificate.js
6faf382cbcb0c3635b46958b33b14d57c58d6dfcab4bfbd0a163b6b0f27de007  hint-tool/proof_render.js
6c98e6e543a33487acf679cade875ba709a4f61543db44192b77f192dc19ce79  hint-tool/proof_algebra_view.js
76b9ca7eb59d2381d87a1841a2084e6850348f50cb949476ec7d051ba33688c2  hint-tool/proof_search.js
22d0c3f9372afef7aa0094cdc51784619a9fb109d80e895ab30256a73d915af7  hint-tool/prover.js
6f01ab40a2369bfaffa899dcd9448c471ef739c2580f698871de5c6a0c0b620e  hint-tool/pattern_cases/d5-9834-r13-support.js
8662f4bc13a1b978d3ba6b357eb21dce7ef4bb1c1ad240e2e3f119a907575b49  docs/d-partner-exclusion-wiki-fragment.html
```

## 两条新原子的数学与接受条件

### `count.domino-partner-exclusion`

**命题。** 在 `[D]` 下，若已经发表 `X 是雷 => Y 是雷`，且 `X、Y` 正交相邻，则对 `X` 或 `Y` 除彼此外的任意正交邻格 `Z`，有 `{X,Z} <= 1`。

**证明。** 若 `X` 是雷，则由前提 `Y` 也是雷；`X、Y` 正交相邻，所以在 `[D]` 的“每颗雷恰有一个正交雷邻”下，它们只能互为唯一搭档。若 `Z` 也与 `X` 或 `Y` 正交相邻，则 `Z` 为雷会让 `X` 或 `Y` 多出第二个正交雷邻，违反 `[D]`。故 `X、Z` 不可能同为雷，即 `{X,Z} <= 1`。这里不需要确定 `Y`，也不能把条件方向倒过来：`A => B` 不代表 `B => A`。

代码核对：

- `proof_domino_partner_exclusion.js:65-79` 只接受 `when.val = then.val = 1`，且检查两个不同格正交相邻。
- `proof_domino_partner_exclusion.js:81-86` 计算两端所有其他正交邻格；`:106-117` 要求结论恰为 `max 1`、两格不同、且其中一格必须是 `X`，另一格必须来自上述邻居集合。因此它接受 `{X,Z} <= 1`，拒绝把结论改成 `{Y,Z} <= 1`。
- `proof_domino_partner_exclusion.js:88-104` 按 `(kind, scope, id)` 查找已发表事实并核对内容；`:192-201` 还要求步骤原始引用与解析引用一致。它不重新读取任何数字线索或总雷数。
- 对 `X=>Y` 的检查不要求 `X、Y` 当前未知。若某端已知为空或为雷，结论仍分别因“不可能同雷”或 `[D]` 而成立，不能造成假阳性。

### `count.domino-known-mine-contact-cap`

**命题。** 在 `[D]` 下，若未知格 `A、B` 正交相邻，且 `A` 还与另一颗已知雷 `M`（`M != B`）正交相邻，则 `{A,B} <= 1`。

**证明。** 若 `A、B` 同为雷，则 `A` 同时以 `M` 和 `B` 为正交雷邻，违反 `[D]`。故二者至多一雷。结论不要求先确定 `A` 为雷。

代码核对：

- `proof_domino_known_mine_contact.js:58-69` 只接受两个不同且正交相邻的格，以及 `max 1` 结论。
- `proof_domino_known_mine_contact.js:71-86` 强制两端当前未知，另找一颗与端点正交相邻且不是另一端的已知雷；`:146-165` 再独立重算见证。没有自报 witness 参数，也不读取线索值或总雷数。
- `proof_domino_known_mine_contact_view.js:94-106` 的卡面把 `A、B` 都写成条件结论（“若 A 是雷，B 便不能再同时成为雷”），没有把未定格误写成已知搭档。

### 独立小规模枚举

用独立脚本枚举 `3×3`（512 盘）和 `4×4`（65536 盘）中全部满足 `[D]` 的盘面，不调用生产 checker：

```text
N=3: 25 个 [D] 合法盘面；排斥关系检查 882 次，接触关系检查 170 次，反例 0。
N=4: 314 个 [D] 合法盘面；排斥关系检查 26096 次，接触关系检查 4840 次，反例 0。
```

其中排斥关系只在该具体盘面满足 `X => Y` 时检查 `{X,Z} <= 1`；穷举范围内未发现违反。另用 `3×3` 盘面

```text
...
.FF
...
```

取 `A=3`（空）、`B=4`（雷）、`C=5`（雷），它满足 `[D]` 且 `A => B` 为空真，但 `A=0、B=1、C=1`，直接反驳了：

1. 从 `A => B` 偷换成 `B => A`；
2. `{B,C} <= 1`（在图上 `B、C` 紧邻，但 `A` 为空，`B、C` 可以组成合法多米诺）。

这也正是新 Wiki 第二篇第 55 行专门提醒的情形。

## Recipe、导入与作用域

- `proof_domino_partner_exclusion_recipes.js:344-349` 保留已有祖先/当前事实原引用，不把祖先事实复制成当前作用域事实。
- `:351-363` 只从当前 `ctx.clues` 建立 `count.source`；没有读取 `ctx.total`。`relationOf`（`:137-162`）会从正负格组中扣除盘面已知雷并移除已知安全格，不读取全盘其他线索。
- `:390-433` 的每一对比较都调用公共 `CountDiff.checkCompare`；`:435-464` 的零差蕴含也调用公共 `CountDiff.checkImplication`。这些只是候选过滤，最终 `:658-691` 仍把整条序列送进 `validateSequence`，由公共 `OperatorInspector` 逐步检查并用不透明 state 提交。`validateSequence` 不修改调用方状态（`:230-244`）。
- `proof_operators.js:1789` 已把 recipe 迭代器接入 `Operators.generate`，并真实传入 `{state, registry, inspect}`；`:1874-1884` 还有根状态的直接 tactic 入口。两处都使用默认/传入的公共 checker，没有私有传播。
- 根作用域、默认 registry、不传数学选项调用 recipe：原盘 11 步；推广盘 10 步，步骤为
  `count.source × 4 → count.compare × 3 → bool.difference-implication → count.domino-partner-exclusion → bool.domino-partner-cover-safe`，
  四条线索引用排序为 `[9,12,19,21]`，公共 `Cert.createRuntime(Composition.registry).verifyProof` 通过，`assumptions=0`。
- 子作用域复测：从已发布祖先事实 `{kind:"prop",scope:"root",id:11}` 出发，在 `root/step:9/case:0` 中 recipe 产出两步：排斥步骤引用该祖先 `ref`，并把新事实编号为当前作用域的 `1`；覆盖步骤引用 `{scope:"root/step:9/case:0",id:1}`，再得到当前作用域 `id=2`。真实带 `imports:[trans]` 的 state 预演通过；未导入该祖先事实时同一序列被公共预演拒绝。默认 `runtime.generateOperators` 在子状态也能产出这条两步候选。未发现作用域泄漏或不导入仍接受的情况。
- `d5-9834-r13-rejections.js` 全部通过：移除 `[D]`、非正交端点/目标、错误 `Z`、反向/错误格组、伪造前提内容、错误 scope/ref、缺少或多余前提、多条结论、伪 witness 参数、篡改 recipe 序列及 17 项 view 篡改均按预期拒绝或接受。

未发现可重复触发的数学不健全接受。需要保留的边界是：`publishedPremise` 信任“调用方提供的 snapshot 已经按运行时规则只含可见事实”，作用域越权由公共 runtime/state 的 `imports` 检查兜底；单独把伪造 snapshot 直接交给 checker 并不是有效证明入口。

## 默认入口与公共重放实测

### 1. 原盘 r13

输入只含线索 `13=4` 和 `[D]`，目标格 `23` 判空。不传任何 `options`：

```text
P.proveHint(input):
  ok=true, version=2, mode="direct", assumptions=0, traceSteps=11
  clues=[{cell:13,value:4}], total=null
  ops =
    count.source
    count.domino-known-mine-contact-cap
    count.remainder
    bool.domino-partner-implication
    bool.domino-partner-implication
    count.domino-partner-exclusion
    bool.count-implication
    bool.transitive
    count.domino-known-mine-contact-cap
    bool.count-implication
    bool.cover
```

`P.verifyProof` 返回 `ok=true, assumptions=0`；`d5-9834-r13-diagnostic.js` 的 `normal / preferred / atomic` 三条路径也都返回同一 11 步、0 假设直接证明。默认入口确实接通了原盘的新路径，不只是独立 recipe 自测。

### 2. 四计数推广盘

同一个 `promotion:D:6x6/count-derived-partner-exclusion` 输入，不传 `options`：

```text
P.proveHint(input):
  ok=true, version=1, mode="direct", assumptions=0, steps=6
  ops =
    domino-partner-mine
    domino-no-partner-safe
    domino-no-partner-safe
    clue-unit
    clue-unit
    domino-partner-safe
```

`P.verifyProof` 仍返回 `ok=true`，且没有反设或分类。但该 6 步证法完全走旧的 `[D]` 几何路线：

1. 已知雷 `32` 的唯一未知正交邻是 `26`，故 `26` 为雷；
2. `16` 与 `18` 的正交邻都已确定安全，故二者为空；
3. 线索 `12=1` 只剩 `7` 未知，故 `7` 为雷；
4. 线索 `9=1` 只剩 `8` 未知，故 `8` 为雷；
5. `7、8` 配对后，`7` 的其他邻格包含目标 `1`，故 `1` 为空。

它不包含 `count.compare`、`bool.difference-implication` 或 `count.domino-partner-exclusion`。把证据删到只剩 `[clue 12, clue 9, domino]`，同一 6 步证法仍通过重放；分别删掉四条线索中的 `12`、`19` 或 `21`，默认入口也仍能直接证明。只有删掉线索 `9` 或删到只剩 `[D]` 时，默认搜索返回存在反例。因此这四条线索在当前盘面上并非都必要，尤其不能宣称默认证法必须用它们。

如果直接调用 `Recipes.generate`，它确实会生成前述 10 步、四条线索全部参与、使用新排斥原子的证书；该证书本身公共重放通过。问题在默认选择与可展示性，不在 recipe 的数学结果。

现有 `d5-9834-r13-support.js` 的 `probeDefaultEntry()` 只检查原盘，因此打印 `PASS default · 无 options P.proveHint 直接证明 · 11 步` 并不能代表推广盘也已接入新路径。`docs/research-d5-9834-r13.md` 开头与末尾仍写“默认直接证明未完成”，在当前工作树下已经过时，但本轮只读，不修改该文件。

## 公共 Render 逐卡审核

这里使用生产公共入口 `P.renderProofHtml` / `P.renderProofText`（v2 经 `proof_algebra_view.js` 统一图卡，v1 经 `proof_render.js`）。

### 原盘默认证明：实际 11 张步骤卡（超过 10，单列）

HTML 中 `data-proof-title` 共 11 个；`P.renderProofText` 同样有 11 个编号步骤。依赖链无 `assume`、`cases`、`refute` 节点，`assumptions=0`。

| 卡 | 算子 | 实际卡面结论与理由 | 审核 |
| --- | --- | --- | --- |
| 1 | `count.source` | 线索 13 的未知邻格蓝区扣除已知雷 B、C 后恰有 2 雷 | 正确；使用授权线索 13 与已知旗，无其他数字。 |
| 2 | `count.domino-known-mine-contact-cap` | 已知雷 B 与 D 相邻，D 与 E 相邻，所以 D、E 至多一雷 | 正确；条件式表述，未把 D、E 说成已知雷。 |
| 3 | `count.remainder` | 蓝区加橙区恰有 2 雷，橙区至多 1 雷，所以蓝区至少 1 雷 | 正确；对应 `{7,12,14,18,19}=2` 与 `{7,12}<=1`。 |
| 4 | `bool.domino-partner-implication` | F 的其余正交邻都安全，F 的真正交候选只剩 G，故 F 雷带出 G 雷 | 正确；没有把 F 直接定为雷。 |
| 5 | `bool.domino-partner-implication` | 目标 A 的候选 I、J 各自贴着已知雷 C，若为雷就不能再与 A 配对；A 若为雷只剩 H | 正确；I、J 的条件没有误写成已知雷，前提仍只有 `[D]` 与已知旗。 |
| 6 | `count.domino-partner-exclusion` | 由结论 5，A 雷带出 H 雷；A、H 相邻，故此时 A、H 互为唯一搭档；邻格 G 不能再雷，得 `{A,G}<=1` | 正确；没有误推 `H=>A`，也没有产出 `{H,G}<=1`。 |
| 7 | `bool.count-implication` | `{A,G}<=1` 即 G 有雷时 A 为空 | 正确，但只是上一张两格上界的直接改写，属于显然准备步骤单独成卡。 |
| 8 | `bool.transitive` | 结论 4 的 `F=>G` 与结论 7 的 `G=>A空` 合成 `F=>A空` | 正确，引用两张前提清楚。 |
| 9 | `count.domino-known-mine-contact-cap` | 已知雷 C 与 I 相邻，I 与 A 相邻，所以 I、A 至多一雷 | 正确；卡面保持“若 I 是雷”的条件。 |
| 10 | `bool.count-implication` | `{A,I}<=1` 即 I 有雷时 A 为空 | 正确，但同样是把上界改写成蕴含的显然准备步骤。 |
| 11 | `bool.cover` | 结论 3 说蓝区至少一雷；蓝区内无论哪格有雷都推出同一结论，所以 A 为空 | 数学结论正确，但卡面只引用结论 3，未列出蓝区三格分别由结论 7、8、10 封住。**存在未解释传播。** |

长证明问题：

- 第 7、10 张可以并入对应的排斥/接触两格上界卡，或直接并入最后的覆盖说明，减少机械拆卡。
- 第 11 张的依赖实际是 `parents = 结论3 + 结论8 + 结论10 + 结论7`，但 `proof_view.js:609-616` 的通用 `coverImplications` 只写“由结论 3……覆盖范围内无论哪一格有雷，都推出同一结论”，不点出每个候选格到同一结论的具体蕴含。读者必须自己从前面三张卡拼出 `{14,18,19}` 的覆盖表，卡面本身没有完成可核对的一步。建议在最终卡或合并后的说明里逐项写出：`14` 经结论 4、7、8，`19` 经结论 6、7，`18` 经结论 9、10。

未发现隐藏反证或错误已知格；问题集中在卡片粒度与最后一步覆盖关系未展开。

### 推广盘默认证明：实际 6 张结论卡（另有 1 张提示局面卡）

公共 v1 Render 的 `pstep` 框共 7 个，其中 1 个是 `poverview`（提示局面），其余 6 个为结论卡；没有反证假设卡。各卡使用本卡局部字母，所以连续两张写“B 必为空”并不矛盾：对应规则目标分别是格 `16` 和格 `18`，第一张的 B 是格 `26`。

| 卡 | 规则目标 | 审核 |
| --- | --- | --- |
| 1 | 已知雷 32 的唯一未知正交邻是 26，故 26 为雷 | 正确，来自真实已知旗。 |
| 2 | 16 的正交邻均已知安全，若 16 为雷就没有搭档，故 16 为空 | 正确，是 `[D]` 的必要条件直接应用。 |
| 3 | 18 的正交邻均已知安全，故 18 为空 | 正确，与第 2 张是不同格。 |
| 4 | 线索 12=1 扣除 0 旗后只剩格 7 未知，故 7 为雷 | 正确；只读授权线索 12。 |
| 5 | 线索 9=1 扣除 0 旗后只剩格 8 未知，故 8 为雷 | 正确；只读授权线索 9。 |
| 6 | 7、8 已成搭档，7 的其他未知正交邻只剩目标 1，故目标为空 | 正确，无隐藏反证或错误已知。 |

这 6 张卡可以正常 Render，也足以证明目标；但它们全属已有几何/单线索规则，没有展示本次新增的四计数搭档与排斥卡。

### 四计数 recipe 的 10 步证书：无法进入公共 Render

直接调用默认 registry 的 recipe 得到 10 步后，`P.verifyProof` 通过：0 个假设、10 个 trace 步骤。随后：

```text
P.renderProofHtml(recipeProof)
  ERROR: 尚未支持的推导图卡：count.compare

P.renderProofText(recipeProof)
  ERROR: 尚未支持的推导图卡：count.compare
```

调用栈落在 `proof_algebra_view.js:841`（`checkedCountText` 的最终 `throw`）。该算子先经 `:645-647` 映射成 `rule.type = "count.compare"`，但 `:810-841` 没有 `count.compare` 分支。`bool.difference-implication` 同样不在算子白名单中；即使补掉首个报错，它仍会在同一处失败。因此当前无法用公共 Render 审核这 10 张卡，也不能声称四计数链已有可用的完整 UI 呈现。

## `docs/d-partner-exclusion-wiki-fragment.html` 逐句数学审核

### 第一篇：贴着已知雷的两格不能同为雷

| 行 | 内容摘要 | 判定 |
| --- | --- | --- |
| 2-3 | 两个目录项与锚点 | 与两篇标题和 `article id` 一致。 |
| 20 | `[D]` 要求每颗雷恰有一个正交搭档，斜向不算；图中是“已知雷、未定 A、未定 B”三个横邻格 | 正确。 |
| 23 | 图中 A 与已知雷相邻，A、B 用同框强调 | 几何正确：`雷-A-B` 三个横邻格。 |
| 26 | 两格合起来至多一雷，没有把其中哪格单独定为雷或空 | 正确，没有偷设 A 为雷。 |
| 29 | A 是雷时，已知雷就是它的唯一搭档；B 与 A 相邻，不能再作第二搭档；故 A、B 不能同为雷 | 正确，只证条件蕴含与互斥。 |
| 30 | 不要求先确定 A；A 仍可能为空；不能写成“A 已经有搭档” | 正确，明确区分“若 A 为雷时的搭档”与已确定搭档。 |
| 31 | 两个未定格正交相邻，其中一个还贴着另一已知雷，则二者至多一雷；旋转/转弯一样，只有斜邻不能套用 | 正确。最后半句的精确含义应是“仅斜邻时不能由本关系推出”，不是断言某些斜邻盘面一定两雷；作为规则适用边界表述可以保留。 |

### 第二篇：A 的搭档只能是 B，旁格不能与 A 同为雷

| 行 | 内容摘要 | 判定 |
| --- | --- | --- |
| 3、35 | 目录与标题写“A 的搭档只能是 B，旁格不能与 A 同为雷” | 数学上应理解为“若 A 是雷，则它的搭档只能是 B”。下文第 36、53、54 行已明确给出条件，所以不构成反向或已配对误解；标题可微调为“A 若是雷，搭档只能是 B”，但非必须。 |
| 36 | 前提是 `[D]`、A/B 正交相邻、前面已证 `A 雷 => B 雷`，且 A/B 仍未定 | 正确；没有把 A/B 直接写为旗，也没有添加 B=>A。 |
| 37 | 两图 C 分别挨着搭档两端，问 A、C 为何不能同雷 | 正确，检查对象始终是 `{A,C}`。 |
| 40-42 | 图 1：上排 A、B，C 在 A 正下方；已知关系 A=>B | 正确，图 1 中 C 与 A 正交相邻。 |
| 44 | C 挨着 A，橙框两格不能同雷 | 正确。 |
| 47-48 | 图 2：A、B、C 横排；已知关系 A=>B | 正确，图 2 中 C 与 B 正交相邻，不与 A 相邻。 |
| 50 | C 挨着 B，橙框两格同样不能同雷 | 在既有前提 `A=>B` 下正确，因为 A 若为雷则 B 也为雷，C 会成 B 的第二搭档；并未声称 `B=>A`。 |
| 53 | 两图共同关系是 A 雷时 B 也雷；字母只标未定 | 正确，避免把蕴含当作已知雷。 |
| 54 | A 为雷时 B 也为雷，二者互为唯一搭档；挨着 A 或 B 的 C 不能为雷；故 A 为雷时 C 必空，A、C 至多一雷 | 正确，方向始终是 `A=>C空` 和 `{A,C}<=1`。 |
| 55 | B 为雷时不一定与 A 配对：A 可为空，B 可与别格配对；不能照搬成“B、C 也不能同雷” | 正确且必要。上面的 `3×3` 反模型正好满足 `A=0、B=1、C=1`，证明这一限制不是措辞谨慎而已，而是真反例边界。 |
| 56 | 前提关系可来自数字、格组计数或先前推导；成立后两端任意其他正交邻 C 都不能与 A 同雷；C 的位置和来源可变，图外格不必先定 | 正确。它只消费已发表蕴含，不对来源、方向或固定几何布局作额外假设。 |

Wiki 没有把后台枚举写成正文，没有加入操作建议，也没有从 `A=>B` 推出 `B=>A` 或 `{B,C}<=1`。按数学正确性可直接保留。

## 首次验收的实际命令与结果（`11dc240e…` 快照）

```text
node hint-tool/pattern_cases/d5-9834-r13-support.js
  PASS original · 11 steps · 公共重放与两张视图通过
  PASS promoted · 11 steps · 计数推导搭档关系 + 排斥 + 覆盖
  PASS scope · 子作用域导入祖先 {"kind":"prop","scope":"root","id":11} · 新编号 1
  PASS recipe · 原盘 11 步 · 推广盘 10 步 · 比较 3 次 · 子作用域祖先引用 ...
  PASS default · 无 options P.proveHint 直接证明 · 11 步 · assumptions=0
  NOTE 默认直接证明已接通

node hint-tool/pattern_cases/d5-9834-r13-rejections.js
  PASS rejections · 排斥与接触 checker、原盘/推广/scope/recipe 公共重放与视图篡改全部按预期拒绝或接受

node hint-tool/pattern_cases/d5-9834-r13-diagnostic.js
  defaultDirect=true
  normal / preferred / atomic：均 ok=true, version=2, mode=direct, verified=true,
  assumptions=0, traceSteps=11, clueCells=[13], total=null
```

另外的独立探针（未改生产文件）得到：

```text
原盘默认 P.proveHint + P.verifyProof：v2，直接，11 步，0 假设，重放 true
原盘公共 Render：11 张 data-proof-title 步骤卡
推广盘默认 P.proveHint：v1，直接，6 步，0 假设，重放 true；仅使用线索 12、9
推广盘只给线索 12、9 + [D]：同一 6 步直接证明仍通过重放
推广 recipe 直接生成：10 步，使用线索 9、12、19、21，重放 true
推广 recipe 公共 Render HTML/Text：均抛“尚未支持的推导图卡：count.compare”
独立枚举 3×3 / 4×4 [D] 盘面：0 反例
```

补充：`node hint-tool/check_pattern.js d5-9834-r13 d5-9834-r13-promoted` 当前返回 `FAIL: 请指定实际范式的发现入口`，因为这两个 pattern fixture 没有导出 `find`，不能直接套用 `check_pattern` 包装器；本报告使用的是生产公共 `P.proveHint` / `P.verifyProof` / `P.renderProof*` 和独立行为探针。

## 需要父层处理的缺口（本审计未改生产）

1. **推广样例的默认证法不是四计数证法。** 若验收要求“无 options 默认自动找到并使用四条线索的计数搭档链”，当前不通过。需要让推广盘在完整 `[D]` 搜索下不存在只用 `12、9` 的旧几何捷径，或调整共享优先级，并让默认测试断言依赖链实际含 `count.compare` 与新排斥算子。仅给 recipe 单独加测试不够。
2. **四计数链无法进入公共 Render。** 需在 Algebra/相应图卡层支持 `count.compare`、`bool.difference-implication`（并保证它们与现有排斥/覆盖卡组成可逐句复述的正文），否则 10 步证书只能重放，不能展示。
3. **原盘 11 卡的长证明整理。** 建议合并显然的两格上界到蕴含的准备卡，并在最终 `bool.cover` 卡显式列出蓝区各格对应哪条蕴含；否则“11 张且末卡不说明覆盖映射”仍不满足长证明审核要求。
4. **测试与文档口径。** `d5-9834-r13-support.js` 的无 options 断言目前只覆盖原盘，导致 `PASS default` 容易被理解为推广盘也已接通；`docs/research-d5-9834-r13.md` 仍写默认未接通。两者需在父层接线完成后同步。

本审计未修改任何生产源码、样例、共享 Wiki 或现有文档；仅新增本文件。

## 06:13 并发工程状态复测

父层在首次审计后向 `hint-tool/proof_operators.js` 加入了
`DominoPartnerExclusionRecipes.generate` 的候选入口，使文件哈希从
`11dc240ebea120f6fce9358fc17d49dd2a82a2b7b69e475a873d02b54b809c2a`
变为
`b6771c2a40d785ad1381cd6735fabe08141a5c8962e5467e83d7710ecf74daaa`。
该变化没有推翻两条原子、独立 recipe 或公共校验的数学结论，但改变了原盘的默认选择：

```text
截至 2026-12-25 06:13:28 +08:00，无 options P.proveHint（原盘）：
  version=1, mode=refutation, traceSteps=7, assumptions=1,
  ops=domino-run-cap ×2 / domino-partner-mine / domino-partner-safe ×2 /
      domino-no-partner-safe

同一输入传 { atomicOnly: true, avoidRefutation: true }：
  version=2, mode=direct, traceSteps=11, assumptions=0,
  P.renderProofHtml 输出 11 张 data-proof-title 卡

推广盘无 options P.proveHint：
  version=1, mode=direct, traceSteps=6, assumptions=0；
  实际依赖仍只有旧几何步骤与线索 12、9，没有 count.compare 或
  count.domino-partner-exclusion
```

因此父层需在新的 `proof_operators.js` 快照下确认：为什么加入 recipe 候选
之后，原盘无 `options` 又先选中了 v1 反证，而没有先采用可用的 v2 直接
候选。这里只报告实测，不改共享搜索或优先级。
