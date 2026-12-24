# `[D]` Wiki 语言与数学说明审计

审计对象为 `hint-tool/proof-wiki.html` 中 7 个 `[D]` 条目、相关生产原子与卡片视图。四个可解释的基础条目已在共享 Wiki 改写；旧网络兜底说明已删除，路径护盾、三连恰二封印和角格封锁保留为待数学审核。本文保留修改前的问题记录，旧行号均指当时的 Wiki；最终正文以共享 Wiki 的同名锚点为准。本次没有新增数学 checker。

## 结论表

| 原锚点 | 关联生产项 | 处理结论 |
| --- | --- | --- |
| `domino-partner-capacity` | `domino-partner-mine/safe`、`domino-run-cap`、`domino-partner-cap-mine`、已撤的无 `focus` `domino-local-network-fill` | **部分可合入。** 规则背景、三格块至多两雷、贴着另一颗已知雷的相邻格不能互作搭档，可直接替换。无 `focus` 网络兜底必须删除，不能换词保留。生产仍在用的 `partner-starvation` 见证仍依赖反证链，留数学审核。 |
| `domino-only-partner` | `bool.domino-partner-implication` | **可合入。** 这是“X 是雷 ⇒ Y 也是雷”的中间关系，原说明已经接近直接关系，改写后明确区分已知、未定和推出的条件关系。 |
| `domino-shared-partner` | `domino-shared-partner-safe`、`domino-reverse-shared-partner-safe` | **可合入。** 正反两个方向都可由“已知雷必有一个搭档，而该搭档不能再配第二颗雷”直接说明，无需分类或反证。被另一颗已知雷占住的候选也顺手解释清楚。 |
| `domino-quota-overflow` | `domino-quota-overflow` | **可合入，但需删去混入的空方向示例。** 正向算子本身是直接链：共有格最多出一颗，独有对必须出雷，闭合对的唯一出口必雷。原条目的空方向属于另一类填充/排空算子，且大量使用名额、缺口、上下界和公式语言。 |
| `domino-path-shield` | `domino-path-shield-safe` | **暂不合入，交父数学审核。** 生产检查器枚举局部全部摆法，卡面正文明确分成“A 是雷 / A 不是雷”两支。不能算作直接证明。 |
| `domino-run-two-seal` | `domino-run-two-seal-safe` | **暂不合入，交父数学审核。** 检查器同样用局部枚举确认三连恒二、目标恒空，卡面正文明确分成“x 是雷 / x 不是雷”两支。不能算作直接证明。 |
| `domino-corner-support` | `domino-corner-support-safe` | **暂不合入，交父数学审核。** 检查器只接受旋转、镜像后的同一 3×2 固定几何，卡面按目标与哪一格配对分成两种情形。应优先拆成已有原子关系或重构，不能只把“固定几何”换一种说法。 |

## 硬冲突与失效说明

### 1. 无 `focus` 的 `domino-local-network-fill` 已经撤下，Wiki 仍把它写成正式算子

- 旧 Wiki 在 `proof-wiki.html:405-416` 写出“局部计数网络”算子，并说它“求所有合法摆法中恒同的格”，图例还是真实盘 8481 的格号 ③、⑤、㉑。
- 生产搜索已经明确移除无 `focus` 的完整传播步，见 `hint-tool/proof_rules.js:2285-2287`。公共校验器也直接拒绝无 `focus` 重放，见 `proof_rules.js:4250-4253`。
- 删除契约在 `hint-tool/test_domino_local_network.js:1-6,66-77`，其中专门构造无 `focus` 证书并断言返回“已移除”。`hint-tool/proof_search.js:316-318` 也把这类连续扣减记作长算术。
- 底层 `inspectDominoLocalNetwork` 仍在，因为它供带 `focus` 的单锚点步使用。该函数允许最多 24 个变量并遍历赋值，见 `proof_rules.js:515-520,591,655-673`。即使保留聚焦步，也不能把“所有合法摆法求交集”写成读者可逐步核对的直接证明。
- 生产视图还留有旧入口。`hint-tool/proof_view.js:1284-1330` 仍能渲染无 `focus` 分支，且写有“所有合法摆法”“不枚举具体搭配”。`hint-tool/proof_algebra_view.js:1365`、`hint-tool/proof_render.js:2545,3216` 也仍登记该类型。这些是父任务后续清理点，本任务未改共享源码。

因此，旧条目中“多个恰一颗接力”“图卡只展示组和名额”“由校验器独立重放”的整段说明应删除。只换掉“名额”一词会继续把已撤算子说成可用兜底。

### 2. “全程不用假设”与实际分类、反证正文相冲突

- `proof-wiki.html:414` 在图注中写“全程不用假设目标、也不列举搭配”，紧接着同一句就分成“若⑤是雷”和“若⑤为空”两种走法。这不是直接推导，而且该算子本身已经撤下。
- `proof-wiki.html:298,339` 用“假设 T 是雷”“假设 P 为空”后制造冲突。两例的结论可以改成性质链，但原文仍是反证写法。
- `proof-wiki.html:418,501,503` 的配对饥饿链先假设 P、Q 同为雷并配对，再推出 E 被迫为雷却没有搭档，以此否定假设。最后还笼统写“整个过程只数搭档与名额，不枚举摆法”。这仍是反证，且没有把每个可见前提写成无条件性质。
- `proof-wiki.html:566-569` 的路径护盾明确按端点 A 是否为雷分支。`proof-wiki.html:575-579` 的三连封印明确按中格 x 是否为雷分支。`proof-wiki.html:584-593` 的角格封锁按目标 T 与哪一格配对分成两种情况。
- `hint-tool/proof_view.js:818-867` 与上述三张卡一致，分别生成“若 A 是雷 / 若 A 不是雷”“分两种情况看中间格”“若与 bridge 配对 / 若与 c 配对”。这些卡片虽然被流程归入 direct，正文并没有满足本仓库的无反证、无分类标准。

`domino-quota-overflow` 原文 `proof-wiki.html:614-617` 的三步本身确有直接链，但同一条目 `proof-wiki.html:628-646` 又混入“低线索封顶、独有组缺口、上下界、名额清零”的公式与另一方向的示例。后者不是 `inspectDominoQuotaOverflow` 的结论范围，应与正向说明拆开。

### 3. 名额、容量、缺口语言过重，且混入坐标格号

对旧 7 个 `[D]` 条目正文粗计：

| 条目 | 问题词或写法 |
| --- | --- |
| `domino-partner-capacity` | “名额”22 次、“容量”7 次、“饱和”3 次、“假设”4 次、“所有合法摆法”1 次；另有真实盘 8481 的格号 ③、⑤、⑲、㉑、② 等 |
| `domino-quota-overflow` | “名额”6 次、“缺口”4 次、“容量”2 次、“上界/下界”各 2 次 |
| `domino-shared-partner` | “名额”1 次、“情况”1 次 |
| `domino-corner-support` | “名额”1 次、“情况”1 次 |
| 其余条目 | 少量“假设/枚举/情况”或用条件句描述结果 |

这些词把可直接数的格子关系藏成了算法记账。例如三格块应直接说“这三格全放雷会让中心格有两个搭档”，共有格应直接说“第一条线索还差几颗，共有格最多就出几颗”，出口应直接说“必有的雷放到锚格会再带出出口，所以雷只能在出口”。

真实盘 8481 的 ③、⑤、⑲、㉑ 是内部格号，读者对着棋盘看不到，也无法直接核对。新片段改用 2×2、3×3、4×4 的可见小盘，只标字母、雷、空、线索数字和高亮。

### 4. 固定几何与隐藏枚举不应包装成通用直接证法

- `dominoCornerSupportGeometry` 在 `proof_rules.js:67-109` 校验指定底边、两条上伸搭档位、第三层角和外侧桥格，实质只认一个旋转/镜像后的 3×2 模板。旧 Wiki `proof-wiki.html:593` 还明确写“它只认旋转/镜像后的同一 3×2 几何”。这是算子设计问题，改文案无法变成通用原子关系。
- `inspectPathShield` 在 `proof_rules.js:261-345` 对至多 20 个局部变量递归枚举，再抽取“A 雷分支”和“A 空分支”。检查成功只证明枚举结果，不提供读者能逐格复述的直接理由。
- `inspectRunTwoSeal` 在 `proof_rules.js:387-467` 同样对至多 20 个局部变量枚举，再要求目标在所有枚举解中都为空。
- 已撤的无 `focus` 网络传播更直接：它枚举最多 24 个变量，再把所有解的共同值输出，见 `proof_rules.js:519-520,591,655-673`。这只能是后台发现或证书校验，不能作为 Wiki 证明正文。

## 可在现有 checker 上核对清楚的部分

### `domino-only-partner`

`hint-tool/proof_domino_implication.js:57-92` 只从盘面重算 X 的正交未知邻，并剔除已经挨着另一颗已知雷的候选。若只剩一个可行邻 Y，就输出关系“X 是雷 ⇒ Y 是雷”，不把 Y 直接定为雷。现有样例 `domino-partner-implication` 还验证了关键前提移除后的拒绝。

片段小盘为 3×3，行编码 `??? / ?.. / F..`。现有 `HintProofDominoImplication.check` 重算出 `cell 4 是雷 ⇒ cell 5 是雷`，读取的盘面事实为 `cell 1 空、cell 3 空、cell 6 是已知雷`。这与片段的 X→Y 文字一致。

### `domino-shared-partner`

`domino-shared-partner-safe` 的重算在 `proof_rules.js:3301-3341`：T 没有已知雷邻，T 的每个未知正交邻都属于未配对已知雷 M 的未知正交邻。结论只用“候选若为雷，就已经以 M 为唯一搭档，不能再配 T”，不必分成“候选是雷/候选不是雷”两支。

反向 `domino-reverse-shared-partner-safe` 在 `proof_rules.js:3343-3372` 与 `dominoViablePartners`（`proof_rules.js:241-255`）重算。M 的可行搭档必须邻接 T，所以 M 的搭档本身已经有雷邻 M，不能再把 T 当作第二个雷邻。被另一颗已知雷占住的候选先剔除，也是直接事实。

片段小盘为 3×3，行编码 `..? / .F? / ?.?`。现有 `domino-shared-partner-safe` checker 重算目标 `cell 0` 为空，依据 `mine=4, group=[1,3,7], partners=[1,3]` 并验证通过。反向 2×2 小盘 `F. / ..` 由 `domino-reverse-shared-partner-safe` 重算 `target=3, mine=0, group=[1,2]` 并验证通过。

### `domino-quota-overflow`

`inspectDominoQuotaOverflow` 在 `proof_rules.js:694-728` 独立重算两条普通线索的未知邻、共有组 S、独有组 B、读数及锚格。它要求 B 恰为两格，其中锚格只有出口这一个未知正交邻，然后结论固定为出口是雷。`proof_composition.js:307-321` 的 v2 原子检查直接调用它。

片段 4×4 小盘行编码为 `12.? / ...? / ???? / ????`。现有 checker 输出：

```text
capClue = cell 0, value 1
clue    = cell 1, value 2
S       = [4, 5]
B       = [2, 6]
anchor  = 2
exit    = 6
```

文字链是：线索 1 只看到 S₁、S₂，所以两格恰一雷。线索 2 看到 S₁、S₂、a、e 且总计两雷，所以 a、e 恰一雷。a 唯一的未知正交邻是 e，因此 a 是雷必带出 e。于是 a、e 中必有的雷落在 e。全程没有假设某格是雷后制造矛盾，也没有按 a、e 分类。

原条目后半的另一方向示例（两线索夹住 S₁、S₂ 并把 S₁、S₂ 全逼成雷）不是 `domino-quota-overflow` 的检查范围，片段已删去，避免继续混写两个算子。

### `domino-partner-capacity`

可保留的内容是：

- 普通八邻计数与“每颗雷恰有一个正交搭档”的背景规则。
- 中心格加两个正交邻格的三格块至多两雷，这是规则本身的直接推论。
- 相邻未知格 A、B 中，若 A 另外正交贴着一颗已知雷 F，则 A、B 不能同为雷。对应 `inspectPartnerCapPair` 的 `known-mine-contact` 分支，见 `proof_rules.js:743-748`。
- 指向 `domino-only-partner`、`domino-shared-partner`、`domino-quota-overflow` 的三条直接关系。

片段保留了原 `domino-partner-starvation` 锚点，但正文只写上述可直接核对的接触情形。原饥饿链正文没有保留。生产 `domino-partner-cap-mine` 仍接受 `partner-starvation` 见证，见 `proof_rules.js:750-806`、`830-869`、`4231-4237`，但它的证明仍以“若 P、Q 同雷”开头。是否拆成原子步骤、改条件写法或下线该见证，应由父数学任务决定。

## 验证记录

仅跑了相关定向样例，没有运行随机盘或全量扫描：

```text
node hint-tool/check_pattern.js domino-shared-partner-safe-minimal domino-shared-partner-safe-multi \
  domino-reverse-shared-partner-safe-minimal domino-reverse-shared-blocked-candidate \
  domino-quota-overflow domino-quota-overflow-flag-cap

node hint-tool/check_pattern.js domino-partner-implication
```

7 个样例均 PASS，关键前提移除后均拒绝对应算子。片段中四个小盘另用现有 `Rules.verifyDerive` 或 `HintProofDominoImplication.check` 做过一次内存重放，全部通过，没有新增 checker 文件。

完整片段在 `/tmp/wiki-d-preview.html` 临时包入当前 Wiki 样式后，用本机 Chrome 按 1280×5200 截图检查。棋盘、图例、标题与正文没有重叠，4×4 出口图和共享搭档前后对照可辨。这里只做了单个预览页面的视觉检查，未把未解决的三个旧条目算作通过。

## 合入建议

- 可直接合入：`domino-only-partner`、`domino-shared-partner`、`domino-quota-overflow`，以及 `domino-partner-capacity` 中已删除网络兜底和饥饿链后的内容。
- 合入时同步改目录显示名。片段保留了原 `id`，但 `proof-wiki.html` 的目录文字及 `proof_view.js` 里的旧链接标签仍写“三格容量”“名额溢出与配对出口”。
- 必须交父数学审核：`domino-partner-cap-mine` 的 `partner-starvation` 见证、`domino-path-shield-safe`、`domino-run-two-seal-safe`、`domino-corner-support-safe`。
- 共享源码后续应清理 `proof_view.js:1284-1330` 的无 `focus` 网络渲染，以及 `proof_algebra_view.js:1365`、`proof_render.js:2545,3216` 的旧入口。无 `focus` 的 Wiki 说明已经确认过期，不能继续作为可用兜底发布。
