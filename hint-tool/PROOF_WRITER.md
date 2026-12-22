# 公共证明图卡工具

## 计数引理

`count-refutation` 是可回传格组雷数的 v2 引理：`bound` 声明结论，`rule.proof` 以互补的 `min/max` 计数假设推导真实矛盾。独立回放负责建立 bound，假设和分支赋值不向外泄漏；费用只取必要论证并集，包装零费。公共 writer 展示引理开始、子证明及计数结论，HTML 与文本同源。

普通搜索从精确线索及互不相交的非平凡上界提出两格饱和目标；`generateBoundProof` 支持显式上下界目标。快通道复用比较、交集和整组补集饱和，保留完整原子证书；候选进入回放时仅允许一次有界的服务延长。搜索截断仍不保证全局最短。

## 按卡数搜索

枚举分支内部统一使用“整组饱和”：区域需 k 雷，格组 G 外的容量不超过 k−|G| 时，一次推出 G 全为雷；单格只是其特例。零容量区同步发布为空的事实，不藏在界限中。
先生成可校验的完整路径作为上界，再用一致代价队列比较到目标或矛盾的完整路径。状态包含盘面赋值和已建立的区域界限，去重不能只看盘面。分支成本先比较实际推导与容量引用数，同长时比较传播的格数；不是按最终一张图卡的固定页数比较。每个分支的 `search` 记录预算是否耗尽、展开数和是否改善原路径；截断保留已验证上界，不声称全局最短。

雷数/单格枚举允许分支以已校验的线索、真实三连或此前区域界限矛盾收束。矛盾分支即使先推出目标的相反值，也继续推导到矛盾，不能当成搜索失败。每个分支独立重放、独立计时；至少保留一个非矛盾分支，且所有保留分支须推出目标。图卡分别标出矛盾与目标结论，汇总只合并保留分支，不把不可能分支中的赋值当成全局事实。
单格枚举允许选择目标自身。此时只展示相反取值的矛盾证据并直接收束，不生成同义的目标分支或额外汇总卡；分页计为一张，方法偏好将其识别为反证，并保留其他格的枚举备选。

一个单格下界只被紧接着的一条三连排空引用时，可以把其一次扣减及原始无三连容量内联到同一正向卡。计数被复用、有显式赋值、包含多轮扣减或外部计数依赖时保留独立边界。图卡的初始盘面仍使用推导前状态，不提前显示刚推出的雷。

默认比较各类候选的公共分页卡数，不按模板顺序提前保留结果。
同卡数时比较完整证书中的推导与分类负担，包含折叠的排除链、冲突容量及其来源，不以折叠后的长度冒充简单。
两条线索消去公共邻格后，若一侧独有区的无三连上界恰等于雷数差额，另一侧独有区必为空；`clue-difference-capacity` 用一张公共 writer 图卡呈现这一直接作差。校验器重算邻格、已知雷、差额及真实三连，不信任搜索器提供的数值。
`proof_shortest.js` 按累计卡数探索局部单卡推导状态，以已校验的模板证明作为终点转移；同一盘面事实状态只保留最低代价路径。
该状态图不枚举模板内部所有计数界限、分类及反证构造，因此搜索完成仅代表此状态图中没有更短路径。预算耗尽时保留已验证结果，以 `stats.shortestSearch.complete` 记录截断；只有一张卡达到绝对下限时标记 `optimal`。

## 逻辑语句函数

这些方法在 `writer.card({ describe: r => ... })` 的 `r` 上直接调用；实现集中在 `proof_view.js` 的 `logicWriting`，不再由各证明范式重复拼接文案。

| 方法 | 输入与用途 |
| --- | --- |
| `citeCount({source, fact})` | 引用线索、连线或已有结论，陈述雷数关系 |
| `clueDebit({clue, value, known, derived, assumed, unknown, items})` | 明确列出盘面已知雷、此前推导雷和当前分支条件，逐类扣除后写出剩余雷数与结论；不虚构不存在的来源 |
| `deductCount({source, whole, parts, result, formula})` | 从整体计数扣除其他格组，写出剩余界限 |
| `countForces({source, fact, conditions, items})` | 从精确计数及明确的雷/空条件推出格子状态；校验条件是否足够 |
| `concludeCells({items, prefix})` | 陈述单格或多格有雷/为空；不把单格写成“全为雷” |
| `addBounds({parts, result, formula})` | 合并互不重叠区域的上下界 |
| `combineUniform({parts, result})` | 合并重复计数，检查各格计入次数相同 |
| `integerUpper({cells, budget, multiplicity, value})` | 写出并核对整数上界取整 |
| `sharedDeficit({groups, cap, result, formula})` | 区域需求减独有部分容量，得到共有区需求 |
| `assumeCells({items})` | 明确提出单格或联合雷/空假设 |
| `mergeCases({cells, single})` | 合并单格雷/空或集合雷数分类的共同结论 |
| `tripleEmpty({line, mines, empty, known})` | 三连排空，检查实际来源格在该线上 |

`fact/whole/parts/result` 使用 `{ cells, side: 'min'|'max'|'exact', value }`。`conditions/items` 使用 `{ cell, val: 0|1 }` 数组。`source` 使用 `r.clue(...) / r.line(...)` 或已有结论引用。工具根据实际引用生成标记；不会用“结合已确定的格子”替代具体条件。

已迁移计数分类、共有区域补雷、均匀容量合并与联合假设的相关语句。函数提供写作和局部一致性检查，完整逻辑仍由证书校验器负责。

“三连接力排空”使用 `tripleForwardCard` 和公共 writer，线索扣数调用 `clueDebit`，从实际分支状态计算三类雷来源，HTML 与文本共用图卡。测试 `test_triple_forward_sources.js` 和网页 `--forward-sources`。

“局部雷位枚举”使用 `clue-layout-cases`：对线索剩余至多 8 个未知邻格枚举全部满足雷数的配置；每种配置必须有单位传播矛盾证据，或有推出目标的直接推导。只有剩余 2–4 种配置且枚举全部完成时才输出证书，预算为 400 毫秒。校验器重建组合全集，检查无遗漏、无重复、全部排除矛盾及所有分支结论；不使用 SAT 结果充当证明步骤。

“独有区雷数枚举”使用 `clue-exclusive-counts`。对两条相交线索，扣去当前已知雷后，将未知邻格分成公共区 S、第一条独有区 A、第二条独有区 B。若剩余需求为 p、q，则 A 的雷数 k 决定 S 有 p−k 雷、B 有 k−(p−q) 雷；只枚举这三个计数均在各自格数范围内的 k，不枚举具体雷位。每个被排除的 k 必须给出精确子集扣减、单位传播和实际矛盾证书。仅当唯一剩余 k 使 B 的雷数为 0 或占满 B 时输出结论；目标须在 B 中。展示换回包含已知雷的独有区雷数，保留原始线索数值，便于直接理解“5 减掉独有区雷数”。域卡之后仅展示排除档位，最后一次排除后直接扣减得出结论，不为唯一保留档位追加分类卡。搜索支持普通精确线索，无三连仅在给定时使用；500 毫秒预算、最多 160 个精确事实、3 轮子集闭包，不保证完备。网页回归 `--exclusive-counts`。

该搜索适用于普通数字线索，不要求启用无三连；仅在证据包含 `[T]` 时使用三连约束。线索容量矛盾通过 `clueConflict` 明确写出已有雷数、剩余格数和最大容量。普通三线索样例测试 `test_plain_clue_layouts.js`，网页 `--plain-layouts`。

“总雷数容量扣减”允许没有任何数字线索：由已知旗和无三连约束覆盖目标之外的未知格，得到雷数容量上界；总雷数扣掉已知雷后与该容量相差一雷时，目标必为雷。证书 `total-triple-capacity` 独立校验所有区域上界及覆盖，公共 writer 输出容量和总量扣减两张图。当前补集最多 8 格。测试 `test_total_triple_capacity.js`，网页 `--total-capacity`。

“分组全雷覆盖”先以补集容量扣减线索，得到剩余候选组的雷数下界，再将候选格分成 2–4 个互不重叠的组。下界超过每组留一空位的总容量时，至少一组全雷；各组都沿无三连排空同一目标。复用 `triple-pack-exclusion` 的校验，前置计数由 `triple-partition-pack` 验证，公共 `partitionPackCards` 和 `fullGroupCover` 展示两张图。该候选进入偏好评分并在长接力之前搜索。测试 `test_partition_pack.js`，网页 `--partition-pack`。

“区域缺额”使用 `deficitCoverCards` 将 `triple-deficit-cover` 证书转为公共 writer 的两张图卡：区域上界与饱和传播、整体计数与补集候选覆盖。所有线索经 `clue(cell)` 注册，单格、雷数组和无三连分别经 `cell/group/count/line` 注册；HTML 与文本共用这些图卡。饱和部分使用 `saturationPartition`，缺额恒等关系使用 `deficitAlternatives`。旧坐标文案函数已移除。测试 `test_deficit_cover.js`；截图盘面浏览器回归 `--deficit-writer`。

“格组正向覆盖”使用 `triple-forward-exclusion`：自动收集“该格有雷时可正向排空目标”的候选格，以线索扣除其余区域容量得到候选组雷数下界，再由 `tripleForwardCard` 展示各候选的排空关系。方法名称从规则类型确定。浏览器回归 `--forward-demand`。

“两组共同格覆盖”使用 `triple-pair-cover`。嵌套接力里两对格各至少一雷、共用一格时，尝试把内部计数提到原分支；提取后必须在未添加分支假设的原状态下逐步重新校验。若共同格有雷，通过它与盘面旗的三连排空目标；若共同格为空，两边独有格必有雷，通过另一条三连排空目标。证书完整保留两组的容量和扣减，校验器独立重建两条三连，不使用原分支路线作正确性依据。`pairCoverCards` 输出两张独立计数卡和一张共同格覆盖卡，HTML 与文本同源，目标仅在最后一张出现。当前限定两对、每对下界一雷、共同格一格；无法提取的条件计数保留原接力。浏览器回归 `--pair-cover`。

普通算术计数由证书层的 `planCountCards` 统一规划：沿当前分支的引用依赖，将只被下一步消费的 `source/sum` 内联至一次 `sum/remainder` 运算。被多个步骤使用的事实保留独立卡；另一次扣减、雷空赋值（包括零雷或占满格组的隐含赋值）、引理和其他规则均保留推理边界。独立且不产生赋值的计数可以交错，不影响依赖合并；分类内部的计数引用属于独立作用域。精确分区等旧复合图卡沿用自身规划；若局部合并仍需引用复合卡隐藏的前提，整段交给旧适配器，不提升内部隐藏步骤或产生自引用。证书步骤及 ID 完整保留，搜索评分、HTML 和文本使用同一规划；`countDerivationCard` 通过公共 writer 展示内联的算术，外部事实引用真实卡号，区分盘面雷、分支假设及此前推出的雷。不再使用 `forwardDemand` 展示标记，也不为某种证明设置排序保护。

图卡使用 `layoutCaseCards`、公共 writer 和 `layoutSummary / layoutCase / clueDebit / tripleEmpty`。第一张列出剩余组合并折叠展示其他组合的排除证据，每种剩余组合一张推导图，最后合并。目标只在分支推导完成后显示雷/空，组合假设不会跨分支传播。测试 `test_clue_layout_cases.js`，网页 `--clue-layouts`；SAT 仅在测试中用于交叉验证枚举结果。

测试：`node hint-tool/test_logic_writing.js`。

入口：`HintProofView.createProofWriter({ N, clues, target })`。同一份证明使用一个 writer，保证字母和线索序号跨卡一致。

搜索负责生成证书；校验器负责检查证书；展示适配器读取已校验证书，通过下述接口生成图卡。工具不推断未证明的事实。

```js
const writer = View.createProofWriter(ctx);
const card = writer.card({
  number: 1,
  before: currentState,
  conclusions: [{ cell: goal, val: 1 }],
  describe: r => ({
    title: `${r.cell(goal)}有雷`,
    text: `由${r.clue(clue)}，${r.group(group)}至少有一颗雷。`,
  }),
});
const html = writer.html(proof, [card]);
const text = writer.text([card]);
```

`group(cells)` 自动登记集合，并在完整正文形成后生成互不重叠的色区。重叠集合表达成色区的并集，每格只用一种颜色。无法归入多格色区的单格直接使用字母；单格引用不专门染色。

`cell(cell)` 标记当前卡单独提到的格子。仅作为色区成员出现的格子不标字母，其他卡提过但本卡未提到的格子也不标。字母编号在 writer 内稳定。

`clue(cell)` 同时生成正文“线索 ①”和盘面圆圈序号，不重复坐标；仅当前正文实际引用的线索有编号。编号按证据顺序固定。

`line(cells)` 同时生成正文颜色指代和盘面三连线，重复引用同一条线只画一次。角标位置由公共 CSS 管理，避免相邻格的字母和线索编号遮挡。

`count({ cells, side, value })` 根据当前卡所有计数涉及的不同格子数自动选写法：少于 6 格用区域文字，6 格及以上用字母和 `= / ≤ / ≥` 算式。算式涉及的格子同时标字母。旧的区域计数图卡也复用 `countNotation` 的判断，复杂相加、扣减和共有格重复计数展开为算式。阈值位于公共工具，不由各证明范式分别设定。

`before` 提供此前已经建立的事实，`conclusions` 只应用本卡的结论。工具不读取 `proof.displayFacts` 的未来或分支结论。HTML 与文本共享已解析的 `title/text/after/opts`，不分别维护文案。

可选 `reserved: [{ cells, color }]` 用于跨卡保留核心区域颜色，区域必须互不重叠；未引用的固定区域不染色。不要用固定区域给单格染色。

`sum(cells)` 在明确需要展开运算时生成字母和式，同步登记染色和本卡字母。

已迁移“小集合雷数分类”“交集雷数分类”和“共有区域补雷”。前两者使用 `countStepText`，后者使用 `sharedCountCard`；全部通过公共 writer 生成图卡，HTML 和文本共用数据。其他旧范式仍使用既有展示代码，后续改写时迁移。

通用单格雷空分类 `cell-count-cases` 也使用 `countStepText` 和公共 writer；覆盖有雷、为空两个分支，独立校验每个分支，不要求先找到特定雷数组。输出两张分支图和一张合并图。搜索最多枚举邻域内 24 个单格候选，沿用 750 毫秒总预算及 80 毫秒单候选预算；搜索不完备。

单格分类适用于目标为雷或为空；分支计数允许先确定其他单格，再继续线索/三连接力。安全目标最多保留两种不同讨论格，证法名称标出讨论格坐标，避免同名去重。测试 `test_safe_cell_cases.js` 和网页 `--adjacent-relay`。

“区域容量合并”搜索三条局部上界，按需加入单格容量上界，使每格计入相同次数，再用整数取整得到整个区域的容量。使用既有 `source-cover` 证书独立校验，`sharedCountCard` 和公共 writer 展示来源、相加及扣减；不依赖固定坐标或本盘雷数。搜索限制为线索剩余邻域至多 7 格、2000 个组合与 150 毫秒预算。

“局部格组接力”也使用公共 writer 和语句函数。线索邻域可以包含目标，但必含雷候选组不能包含目标；通过补集容量扣减发现小候选组，再在某候选有雷的正向前提下发现下一层必含雷格组。候选全覆盖和各层计数由独立校验器检查，矛盾的候选假设不作为推出目标的证据。搜索有 500 毫秒和 2500 个候选组合预算。测试：`test_adjacent_local_relay.js`，网页参数 `--adjacent-relay`。

验证：`node hint-tool/test_proof_writer.js`；`node hint-tool/test_small_group_cases.js`；网页测试 `node hint-tool/test_triple_counts_ui.js --small-group-cases` 和 `--overlap-cases`。

共有区域补雷：`node hint-tool/test_shared_count_writer.js`；网页测试 `node hint-tool/test_triple_counts_ui.js --shared-capacity`。测试直接检查每张图卡调用公共工具，并核对 HTML 与文本的数据相同。
