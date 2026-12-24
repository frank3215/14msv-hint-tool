# B7172 r1：A 是雷

已复用奇偶原子完成默认发现：原例和真正推广均由无 options 的 `P.proveHint(input)` 自行找到八步证书，公共 inspect、完整 replay、verifyProof 通过，独立 view 呈现三张事实卡。BalanceSource 已组合 parity recipe；父已直接注册 GroupParity，LiarCountSource 仍保留 liarOnly。没有扩大预算、修改冻结扫描或 UI；共享 render dispatch 仍由父处理。

## 精确输入

父代理在 `e57ed28` 提供：

```js
id = 'normal:B:5x5/[B]5x5-10-7172@r1'
rows = ['F.22?', '.....', '2....', '.....', '.....']
target = { cell: 1, value: 1 }
evidence = [{ kind: 'clue', cell: 2, value: 2 }, { kind: 'balance' }]
```

无 total。只读取格 2 的读数；格 3、10 的数字仅表示那些格子已知为空。B 的共同雷数起初未知，不读取关卡总雷数。

令 A 为目标格 1，蓝区为 `{6,7,8}`，第二行两端为 `{5,9}`。示意图将未授权数字格直接写为空：

| 旗 | A | 授权的 2 | 空 | 空 |
| --- | --- | --- | --- | --- |
| . | 蓝 | 蓝 | 蓝 | . |
| 空 | . | . | . | . |
| . | . | . | . | . |
| . | . | . | . | . |

## 两张事实卡即可解释的证法

**前两行至少有三颗雷**

数字 2 看到 A 和蓝区，那里恰有两颗雷。左上的旗不在数字看到的这组格子里，是另外一颗雷。这三颗雷都在前两行中。

**A 是雷**

B 让这两行的雷数相同。两行合计至少三颗雷，所以每行至少两颗雷。第一行只有旗和 A 可以放雷，因此 A 是雷。

这条推导没有反设、没有分类，也不需要消去一串算式。唯一的整数判断是“三颗雷由雷数相同的两行共同容纳，每行至少两颗”。共同雷数为 2 是由本轮证据与已知格推出的结果，不是从 total10 偷取的前提。

## 七条实际尝试（e57ed28 基线）

| 路径 | 实际关系与核对 | 结果 |
| --- | --- | --- |
| 1. 单独使用数字 | A 与蓝区恰有两雷，蓝区三格可提供两雷。独立 SAT 删除 B 后允许 A 为空。 | 不足；不能定 A。 |
| 2. B 线差、普通上界、投影、余量 | 公共检查 `count.source → b.line-difference → n.difference-upper-bound → count.project → count.remainder`。第二行比 A 多一雷；已有上界只给第二行至多两雷、蓝区至多两雷，最后 A 的下界仍为 0。 | 全部原子成立，但没有定格。 |
| 3. 两个精确关系直接相消 | 数字关系与第二行/第一行的 B 关系相减，A 的系数成为 2。实际调用 `CountDiff.generateCompare`，该输入没有比较候选；`combine` 明确只保留每格系数 -1/0/1。 | 精确表达缺口，不是排序或预算问题。 |
| 4. 只缩小共同雷数范围 | 第一行一旗、一未知，给出共同雷数 1..2。数字投影只给蓝区至少一雷，第二行仍只能推出至少一雷。 | 普通区间没有继续收紧；不采用按 k 分类的解法。 |
| 5. 普通交集/整数上界 | 检查 `count.intersection`、`bool.count-combination` 的输入：它们读取普通 count；B 线差仍是未知共同雷数的 `color-difference`。没有已发表的普通整行数值可供组合。 | 不能把未知 k 当成普通已知计数交进去。 |
| 6. 两行奇偶、两端恰一雷 | 前两行雷数相同，合计为偶数；旗与数字指出的两雷合计三雷，所以两端必须有奇数颗雷。两端只有两格，便恰有一雷。数学模型全部验证此结论；公共 `group-parity.combine` 在读取 B 线差的这一步拒绝，纯生成器也没有两端奇偶候选。 | 可读且能续接已有原子；缺精确关系这一种前提类型。 |
| 7. 同雷数组覆盖雷数下界 | 数字的两雷加旗得到已发表格组至少三雷；它们全在两条同雷数的整行内，所以各行至少两雷。`count.source + count.sum` 已公共重放，后续“各行至少两雷”数学通过。 | 最短人读证法；现有公共 registry 没有这条未知共同雷数的下界关系。 |

第 3 条的系数 2 可以用于诊断，不能把它的长算式改成文字当作证明正文。第 7 条直接数不同的三颗雷并比较两行，避开了这个表达问题。

## 未实施的同雷数组下界方向

**同雷数的若干格组覆盖了至少 b 颗雷时，每组至少有向上取整的 b/m 颗雷。**

前提是 m 个格组的雷数相同、某个已发表格组 D 至少有 b 颗雷，并且 D 的每个格子都被这些格组覆盖。m、格组长度、D 与 b 均可变；计数可以来自任意作用域内已校验的 count，不要求来自某个数字。

这是单一关系：逐组数雷至少数到 D 中的 b 颗，各组又一样多，便得到这个整数下界。组之间可以重叠；同一雷重复数只会增大逐组计数，不会削弱下界。B 的整行、整列可提供同雷数前提，其他已发表的零差关系也可以提供。

原盘中 m=2、b=3。得到第一行至少两雷后，既有 `count.fill` 即可结合旗与已知空格定 A。这里不新增 checker 或生产算子，只记录性质。

数学推广使用三组，长度为 2、3、4：

```js
groups = [[0,1], [2,3,4], [5,6,7,8]]
D = [0,2,3,5,6]  // 已发表至少四雷；不要求数字来源
```

三组同雷数时各至少两雷。对九格全部 512 个赋值独立核对，满足前提的布局有 7 个；放开任一组与其余组同雷数的条件，第一组都可只有一雷。把 D 的下界从 4 降为 3，三组各一雷也可行。这是改变组数与组长且每组确实参与的数学推广；没有宣称生产 Cases 已找到其证书。

## 本轮实施：复用奇偶与已有计数原子

比增加整套均衡专用推导器更小的方案，是扩展已有奇偶原子的前提类型：

**两个不相交格组的雷数差为 d，它们合起来的雷数与 d 同奇偶。**

从减去一组雷改为加上这一组雷，只多加了一个偶数。两组大小与差值可变，来源只需真实已发表的 exact `color-difference`，不要求数字、B 或本关坐标。

`proof_group_parity.js` 的 `factSource` 现在读取真实已发表 exact `color-difference`，经既有规范化检查两个格组互不重叠。正负两边模 2 同号；已有雷先按原来的正负号扣除，再求剩余未知格的奇偶。只引用作用域内实际出版的 prop/bound，不信任外部传入的读数，也不把 B 或数字来源当必要前提。

`group-parity.tight` 现在允许仅一个奇偶前提，没有 bounds 时用未知格的自然范围 0..格数。两格奇数只能是一雷；两格偶数、三格奇数都不能因此定值。不添加额外上界原子。

`GroupParity.canGenerate(ctx,snapshot)` 是生成门，不改变 checker：L 继续使用原有线索奇偶；非 L 只有实际已发表、经 factSource 规范化与扣已知雷后仍可读取的 exact 差分或 parity 才触发生成。普通 count 或 `balance:true` 单独都不触发；普通盘上实际已发表的 exact 差分可以触发，不按规则字母判断该数学事实的适用性。父移除外层 liarOnly 后由这道事实门控制生成。

原盘实际证书：

1. `count.source`：A 与蓝区恰有两雷。
2. `b.line-difference`：第二行比 A 多一雷。
3. `group-parity.combine`：上述差值与计数合成两端的奇数雷数。
4. `group-parity.tight`：两格自然范围内的奇数只能是一雷；仅引用第 3 步。
5. `count.compare`：消去两端的一雷，蓝区与 A 雷数相同。
6. `n.difference-upper-bound`：蓝区至多一雷。
7. `count.remainder`：A 至少一雷。
8. `count.fill`：A 是雷。

三张事实卡为“橙区恰有1颗雷”“蓝区与 A 雷数相同”“A 是雷”。第一卡逐一解释：两条同雷数的横行合计为偶数，旗与数字看到的两雷合计三雷，尚未计入的橙区两格因此恰一雷。第二卡两行各去掉一雷；第三卡蓝区至多一雷，数字还要两雷，余下一雷在 A。正文不用算式，也不隐藏原子依赖。

## 真正推广

```js
rows = ['F.3?F', '.....', '?....', '.....', '.....']
target = {cell: 1, value: 1}
evidence = [{kind:'clue',cell:2,value:3}, {kind:'balance'}]
```

这是合成推广，不称作下载关卡或 IHS #1。它改变已知旗数（1→2）、授权数字（2→3）、线差（1→2）及最终关系（同雷→蓝区多一雷），同一八步候选入口自动处理。两行中已经指出五雷，所以两端仍恰一雷；去掉两端一雷后，蓝区比 A 多一雷，因而至多两雷，数字需要三雷，A 是雷。

独立穷举所有完整 B 布局有 66 个，全部满足每个已发表结论。保持两旗而把授权 clue3 改为 clue2 后有 A 空的 B 布局；授权数字的改变实际参与，而非无关装饰。未宣称两面旗各自对目标都逻辑必要。

## 生产接入接口与预算

`proof_balance_parity_recipes.js` 只依赖既有 GroupParity、CountDiff、ColorDifference；不依赖 Source、Cases、runtime 或 registry。入口：

```js
Recipes.generate(ctx, snapshot, objective, {
  lineCandidates, // Source 内部的纯 b.line-difference 迭代器
  stats,          // 可选；单列发现工作量
  budgets         // 可选；不改变数学接受条件
})
```

输入包括授权 `ctx.clues`、真实已发表 exact count/difference、legacy bound 和 parity。先提出一次奇偶组合与自然收紧，再提出已有比较/上界/余量/定格；虚拟事实只记录所需原子的来源图，最终编译连续公共 prop ID，不做虚拟定格、不注入未证明事实、不建立私人组合闭包。已发表 count 与 B 线差的续接也通过公开重放。

默认发现预算是 seeds=128、parities=512、comparisons=2048、candidates=2。预算与组长、旗数、差值的数学范围分开，组长和坐标不是布局匹配条件。`stats.stopReason` 区分预算停止和正常完成。

实际接入：`Source.generate` 在已有 B 普通数字 guard 下，对雷目标首先 `yield* Recipes.generate(...,{lineCandidates})`，传内部纯 lineCandidates，不递归调用 Source.generate，也不传更大的预算。其后保留原有 groupCover/count/line 来源；空目标的既有差分 recipe 路径不变。

`support.find` 仅构造精确 `inputOf(fixture.board)` 并调用一次 `P.proveHint(input)`，不传 options、不私有调用 Recipes、不配置 runtime/registry；随即公共 verifyProof、逐步 inspect 与必要性校验。已发表来源续接专项通过生产 `Source.generate`，不是私有 recipe 服务。

父已在 `Composition.registry` 直接注册 `GroupParity.extension.operators`，仅 LiarCountSource 保留 liarOnly。本轮没有改 Composition/Operators/Search/Algebra/audit。独立 `proof_balance_parity_view.render(proof, verified.trace)` 返回三卡与 HTML；共享 render dispatch 与浏览器加载新模块仍由父处理，无需新增 checker。

## 精确验收与当前边界

唯一专项：

```bash
node hint-tool/test_b_balance_parity.js
```

专项包含：

- 原例、推广各调用一次无 options 默认 P.proveHint，经 check_pattern 与公共完整 verify；全部八步均在目标依赖链上。
- 原例 94 个、推广 66 个完整 B 布局，逐一核对每个已发表 count、difference、parity、bool。
- 原例下载 normal[B] 真值独立核对；无 total，改未授权数字读数后同一证书仍成立。
- 从完整有效前序移除 combine 的 B 差分引用后拒绝；移除 tight 的唯一奇偶前提后拒绝。tight 原证书只有奇偶一个前提。
- 真实 count 前序生成正、负 exact 差分，再由公共 fill 定雷；扣已知雷后的奇偶通过，未扣除的旧奇偶被拒绝。
- 两格偶数、三格奇数的自然范围收紧都被拒绝。
- 非 L 普通 count/B 标志单独不触发生成；公开前序 count.compare 发布 exact 差分后，同一普通盘可以生成。生成前提由真实已发表事实决定。
- 原例先由公共前序发布 count 和 B 差分，再由生产候选入口自动续接其余六步，公共 replay 和完整 verify 通过。
- 保留并执行原 `l-group-parity-original`、`l-group-parity-promoted` 专项。
- 三卡使用实际 replay，目标保持 A、多格组完整着色，标题直接写事实，八个原子均被解释。

HTML：`../14msv-proof-scan-data/b-parity-r1-readable.html`。

最终专项退出 0：父的新 registry 下，原例无 options 默认发现 870 ms、推广 773 ms；两例各八步三卡，以上所有校验与既有 L 两例通过。正负差分分别从同一个有效前序检查，避免重复发表相同 prop。未运行 broad 回归、浏览器或冻结扫描。

历史默认阻断已解决：接入前原例约 1506 ms 返回预算内 no-proof（root 展开 214，depth-limit/deadline）；现在由 BalanceSource 及时提供可公开校验的完整 candidate，并使用原来的默认搜索预算成功。没有改变 proof_search 的预算或队列实现。

先前 `test_b_balance_uniform_floor.js` 是 e57ed28 研究断点脚本，其中“奇偶来源拒绝”的断言已被本次接受变更取代，不属于当前验收命令；未在本轮扩大写集修改该历史脚本。没有实现 equal-group-floor。

## 精确写集

修改 `hint-tool/proof_group_parity.js`、`hint-tool/proof_balance_count_source.js`、`hint-tool/pattern_cases/b5-7172-r1.js`、本篇 docs。

新增 `hint-tool/proof_balance_parity_recipes.js`、`hint-tool/proof_balance_parity_view.js`、`hint-tool/pattern_cases/b5-7172-r1-promoted.js`、`hint-tool/pattern_cases/b-parity-support.js`、`hint-tool/test_b_balance_parity.js`。

BalanceCountSource 本轮由用户明确授权独占。未写现有 B view、shared registry/Operators/Search/Algebra/audit、扫描、UI、Wiki、其他 agent 文件，未 stage 或提交。父负责的 GroupParity 注册已完成，共享 render dispatch 仍由父处理。

## 第一卡整线框与雷数量图展示稿

针对 Ampere 指出的“整行未框出、互不重叠的覆盖不可见、仍需读者心算”问题，本轮仅扩展展示。
`ProofWriter.api.boardLine({kind:'row'|'col',index})` 严格要求两个字段、合法种类和范围内整数；
同内容引用合并，未使用的引用不画图。第一条整线为绿框，第二条为紫框。
整线轮廓沿网格外围绘制，不穿过格中字，蓝 G、橙 H 的背景保留；
原来的三格 `api.line` 独立保留。未使用新接口时，默认图 HTML 逐字相同。

BParityView 的 `analysis.targetLine/otherLine` 来自真实 `b.line-difference` 步骤的线参数。
第一卡直接指出绿框线只剩旗与 A，紫框线只剩蓝区与橙区，已知空格不计雷；
授权线索所数的 A、蓝区与绿框线上的旗互不重叠。下方“已数出的雷”用同一份
`analysis.countedMines` 数据生成 HTML 与文本：原例为 `（⚑ 💣）（💣）`，
两旗推广为 `（⚑ ⚑）（💣 💣）（💣）`。每两颗画一个框，末尾单颗画独立虚线框。
图例说明旗与线索所数的雷各来自哪里，并明确符号只表示数量，不标雷的位置。
正文只让读者看末尾单颗，不写旗数与线索数相加的算式。完整证书／trace guard 未改。

本轮唯一专项：

```bash
node hint-tool/test_proof_writer.js && node hint-tool/check_pattern.js b5-7172-r1 b5-7172-r1-promoted
```

退出 0。Writer 专项覆盖整行、整列、非法字段／类型／整数范围、引用去重、
图下 HTML／文本同源及旧三格 line、默认图不变。原例默认无 options 发现 831 ms，
推广 760 ms；均为八个公开原子、三卡，公共 inspect/replay/verify 通过，
分别核对 94／66 个 B 模型，各 63 项完整 view 边界拒绝检查保留。
生产搜索预算、证据和数学判断未变，未额外重复搜索。

实际 HTML：

- 全部三卡：`../14msv-proof-scan-data/b-parity-r1-readable.html`
- 原例／推广第一卡集中审图：`../14msv-proof-scan-data/b-parity-first-cards.html`

已在实际浏览器核看原例与推广：完整线框、蓝橙色区、配对数量图可见，边框不穿格中字。
审图页已保留给父代理；仍待父／Ampere 的可读性审核，不能宣称已通过反审计。

本轮精确写集：`hint-tool/proof_view.js`、`hint-tool/test_proof_writer.js`、
`hint-tool/proof_balance_parity_view.js`、`hint-tool/pattern_cases/b-parity-support.js`、
本篇文档；另保存外部 HTML。未改 Algebra/audit/UI/共享接线，未 stage 或 commit。
