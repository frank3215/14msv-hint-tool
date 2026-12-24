# 可组合证明算子

组合契约在 `proof_composition.js`。它不持有棋盘、不搜索、不渲染；现有状态、原子数学检查、搜索和公共 writer 复用同一契约。

## 数据接口

`bool.outside-neighbor-cover`：内部格的每个四邻必须已知安全，或与目标同属一个剩余雷数至多为一的计数区域。这样没有四邻能接出雷路，按 [O] 直接判空。搜索从现有计数来源中选择覆盖所有未知四邻所需的最少引用；该覆盖搜索不枚举棋盘雷位。边界目标可直接通板外，不适用。可接普通线索填充继续定雷。

`bool.outside-mine-edge-cut`（雷路封边）：一条四邻边只有两端同为雷才能传递雷路。线索或已证计数的剩余上界为一时，区域内两个未定格不能同雷；上界为零时，每个剩余格的所有雷路边都不可用。已证的“这格有雷 ⇒ 邻格为空”也能直接封边。搜索从所有尚未判空的板边格出发，沿仍可能通雷的边遍历，将到不了的相邻未定格一次判空。“能到达”不表示一定有雷。证书只记录区域内各格的空结论和封住边界所需的引用；校验器独立检查整个区域不触边、不含已知雷、每一条四邻出口都有已知空格或封边证据。图卡在相应边上画 ×。10241 中盘的 A、B 同卡判空，右侧 1 随即可确定底边的雷；验证：`node hint-tool/test_outside_mine_edge_cut.js`。

`bool.outside-mine-gate`（雷路唯一出口）：不触板边的区域内已有雷，所有未被阻断的四邻出边都通向同一个未定格，因此该格必为雷。出口格可以在板边或板内，多条边通向同一格也算一个出口。搜索复用上述封边图，以板外为根做一次 DFS 找必经格；没有额外封边前提时也适用。证书只存区域、实际用到的封边前提和出口格结论；独立校验重建所有出边，并核对已知雷、边界空格和出口可达性，不依赖 DFS 或反设。回归：`node hint-tool/test_outside_mine_gate.js`。

`implication.outside-mine-gate`（雷路必经格）：同样的区域不需要已有雷。若区域只能经 A 通向板外，则任一未定格 B 在其中，都可推出“B 有雷 ⇒ A 有雷”。这一步只写入条件命题，不给 B 或 A 插旗。证书允许同一区域内多个起点共享一张卡；校验器逐一确认起点属于区域，并从盘面和引用的前提重查完整边界。计数或其他已证条件可封边；若有第二个未封出口或区域触边，证书不能通过。统一搜索可单独发布条件，也可只生成计数算子会用到的起点。例如数字 4 旁已有两旗，余下 A、B、C 三格有两雷；A、B 必占至少一雷，再由 B 的雷路必经 A，`bool.anchored-cover` 直接定 A 为雷。回归：`node hint-tool/test_outside_mine_gate_link.js`；网页验证：`node hint-tool/test_outside_mine_edge_cut_ui.js --gate-link "/原图路径"`。

`bool.outside-corner-cover` 消费两个计数前提：候选区至少一雷、含目标的容量区至多一雷。取一颗候选雷，它与目标是一个 2×2 的对角。若两个转角都已知为空或属于容量区，则剩余三格构成的 L 中至少两格为空。按 [O]，这些空格在方块内沿边相连，两条边都经过 L 的拐角，故目标为空。检查器重建每个候选的转角，无需确定是哪颗雷。若原计数区域还含不符合转角条件的格子，只要它们装不下全部所需的雷，搜索就用 `count.project` 单独证明候选区的雷数下界；需要时先用 `count.reduce-known` 处理已知格。容量可以直接引用，也可以来自 `count.remainder`。例如 [O] 10241 的首条提示分别由相邻的 3、2 得到容量和候选，总计三步。

绕行证法的组合入口：`countRefs` 按线索、总数、已建立计数的顺序返回引用；`projectedEntries` 同时保留原始事实和当前投影。`countPremises` 惰性地产生“投影、原引用、必要前缀、下一个可用声明 ID”，先直接引用已有事实，再逐对尝试精确差集。需要投影的原事实不能直接充当差集前提。`safeGoalTails` 从目标反向列出需要证明的空格和对应收束步骤；连通性检查不依赖计数来源或目标类型。队列和直接搜索仍共享完整候选，不要求中间结论分三次抢占预算。这里优先的是已知事实的**增量**步数，不承诺全局最短证明。验证：`node test_detour_composition.js`。

`bool.outside-detour` 接收一个已证雷数下界或精确雷数，换算区域中未定格的空位上限。把区域内未定格的通行代价设为 1，其他可通行格设为 0，雷格不可通行。绕开目标的最便宜路线若超过空位上限，而允许经过目标时不超过上限，则两端已知空格的合法路径必经目标。证书只引用计数前提、两端和结论，不信任搜索给出的距离；检查器在当前状态重新求最短路。目标导向搜索与统一队列共享候选生成器，既可直接使用线索或已证计数，也可先生成 `count.remainder`，再按需要追加普通线索填充。回归：`node test_outside_detour.js`。

`bool.outside-exit-quota`（出口与空路容量）：从母区域雷数下界得到空位上限，从其中一个子区的雷数上界得到必须保留的空位。其余未定格至多一个为空时，若目标和它所有可能通行的四邻都在这些格中，则没有空间同时容纳空路起点与第一步。此结论需要 [O] 和另一已知空格；有区外旁路或已知空邻居时不能使用。搜索可将线索未知邻格作为分隔集合来发现小区域，再通过独立的 `count.outside-safe-cut` 证书建立出口前提，全程不写入假设。

**小线索枚举与无三连占位。** 探索未定邻格不超过四格、仅一雷或仅一空的线索。各排法从自身的确定格出发向前传播。`layout-pack` 在一个线索的当前未定邻格中寻找若干不重叠的三连分组；当各组容量加其余格数恰好达到线索余量时，其余格必全为雷。证书记录线索和直线，重放时重新检查无三连、已知格、分组不重叠和容量。每种排法都必须直接推出原目标；镜像仅用于合并展示，两份推导仍逐步独立校验。回归：`node test_small_layout_pack.js`。

`bool.unique-intersection`：一个区域的未定格中恰有一个空格（或雷格），且若干子区分别至少含一个同类格，则它必在这些子区的交集中。交集外的母区域格子均取相反值；交集为单格时同时确定该格。非单点交集内部不赋值，空交集不作为定格证明。母区域和子区可来自总数、普通线索或已证计数命题。证书按当前盘面重验所有引用。

**对角转角 → 雷位容量。** `implication.outside-corner` 读取一个 2×2 方块中相邻的一雷一空。对角同色的路径不能与另一色的路径交叉，因此未知对角格取锚点颜色时，剩余转角也必须取该颜色。输出是标准 implication Prop，可以成批建立。独立的 `bool.implication-cap` 读取区域上界和任意来源的“此格有雷 ⇒ 另一格有雷”命题：某格有雷所要求的不同区内雷位（包括自身在区内时）超过剩余容量，就直接判空。区外格不计费，重复终点只计一次；第二步无需 [O]。此过程不枚举雷位，也不创建反设分支。

```js
// 命题；默认理论为 bool、count、implication。
const prop = { theory: 'count', body: { cells: [11, 25], side: 'exact', value: 2 } };
// 命题引用。scope/id 对应 State 中的 prop 事实，所有理论共享 prop ID 空间。
const ref = { scope: 'root', id: 1 };
// 原子步骤；premises 声明引用，args 是算子的数学参数。
const step = {
  kind: 'operator', op: 'count.source',
  premises: [{ kind: 'clue', cell: 18 }], args: {},
  claims: [{ id: 1, prop }], children: []
};
```

默认计数原子算子是 `count.source/source-cover/project/sum/remainder/reduce-known/tight/partition-tight/intersection/clique/fill` 和 `bool.clue-unit/triple-unit/triple-batch`。它们调用现有纯数学检查，不信任步骤携带的效果或搜索评分。

`[O]` 增加 `count.outside-safe-cut` 与 `count.outside-mine-cut`。参数仅为排序后的 `region`，检查器重建四邻边界：空区内外各有一个已知空格时，边界至少一个空格；不触边的区域内有已知雷时，边界至少一个雷。已知边界格参与扣减；结果为标准 count Prop，可接 `bool.count-combination`、扣减、填充、反证或分类。全封闭边界产生 `outside-conflict`，独立重验隔离的锚点与全部边界。短证和传播闭包都只提交检查器认可的步骤；图卡通过公共 writer 的 `outsideCut` 同源生成文字与标记。测试 `test_outside_rule.js` 包含原始关卡四轮全部 22 格，以及必须用 `[O]` 的五个步骤。

`count.project` 从区域 `S` 的界提取子集 `A` 的界：上界为 `min(|A|, upper(S))`，下界为 `max(0, lower(S)−|S\A|)`。它只读取显式计数前提，可以接在线索、普通 count Prop 或此前的扣减之后。

## 条件与存在性覆盖

条件是独立命题，表示单格状态之间的蕴含，不对棋盘提前赋值：

```js
const implication = {
  theory: 'implication',
  body: { when: { cell: 11, val: 1 }, then: { cell: 25, val: 0 } }
};
```

| 算子 | 显式前提 | 结论及检查 |
| --- | --- | --- |
| `bool.count-implication` | 一个计数界 | 区域至多 1 雷时，某格有雷推出另一格为空；区域至少 `n−1` 雷时，某格为空推出另一格有雷。两格均须在该区域。 |
| `bool.transitive` | 两个条件命题 | `a→b` 与 `b→c` 推出 `a→c`；中间格及状态必须完全相同。 |
| `bool.apply` | 一个条件命题 | 当前状态实际满足前件时推出后件；返回真实读取的格状态，保留来源依赖。 |
| `bool.cover` | 区域下界 `k≥1`，随后是条件命题 | 若每条条件均由区域中的某格有雷推出同一结论，且未覆盖格数小于 `k`，则至少一条前件成立，推出该结论。 |
| `bool.anchored-cover`（候选格连带定格） | 区域计数与若干已证的同色蕴含 | 目标本身就是一个候选。其余候选取该颜色均会使目标取同色；候选之外的位置容不下区域所需的该色格，故目标取该色。雷用雷数下界，空用雷数上界，精确计数两者皆可。 |
| `bool.count-combination` | 普通 count 前提、`args.signs` | 正系数使用下界、负系数使用上界，按格子的出现次数抵消；利用每格 0/1 容量推出全部确定格。可引用线索或此前的 count Prop。 |

这些算子只消费已有事实，不调用搜索器或隐含整盘求解。条件可导入子证明、反证建立、跨步骤复用；其否定是“前件成立且后件不成立”。因此它们能与 `refute/cases/sequence`、局部排法及已有计数算子交叉组合。

`bool.count-combination` 的搜索生成器 `combinationCandidates` 会从当前快照的局部线索、三连和已有计数上界中搜索有界带系数组合；组合是否成立只由 `combineCounts` 判定。必要时它先用现有 `comparisonBounds` 生成中间上界前缀，并迭代推出局部强制的中间格，再把用到的前缀与组合步骤合成一个自包含候选提交。双计覆盖组合在 `combinationStyle` 中识别为 `double-cover`，图卡用雷位与容量合计说明目标必有雷或为空；不新增校验算子，也不改动 `count.local-layout` 的 8 格上限。

例如在 `[O]7x7-20-10057`，3 下方三格至少要放两雷，因此左边两格至少有一雷；`implication.outside-corner` 证明中间一格有雷会带上左格，`bool.anchored-cover` 即可直接确定左格有雷。后一个算子不依赖 [O]、相邻关系或固定数字；可复用线索、总雷数及已证区域计数，优先引用已有蕴含。回归：`node hint-tool/test_anchored_cover.js`（在仓库根目录执行）。

第一类短证是 `remainder → count-implication（各候选格）→ cover`：先扣除其余区域的上界，得到某区域至少一雷；每个候选有雷时都排空目标，存在性覆盖即可收束。条件链较长时插入 `transitive`；已有确定前件时改接 `apply`。不需要把每个候选包装成反证分支。

第二类短证是 `remainder → local-layout → triple-unit`：1 周围至多 1 雷，因此 5 不与它共享的五格至少 4 雷；局部无三连约束使这五格只有一种排法，再由确定的两雷排空目标。这条链不依赖某个固定数字、坐标或图案名称。

自动发现复用现有原子队列：已有条件可自动串联、应用和覆盖；局部目标排空时，还会从有效上界生成条件，结合区域扣减寻找存在性覆盖。局部扣减至多扫描 512 个上界组合、最多选 4 个互不重叠的扣除区域，仍受共享工作与检查预算限制。数学检查器不受这些发现策略的限制，支持任意合法计数前提与 `k` 的部分覆盖。

图卡与原子数分别计算：只被紧邻 `cover` 消费的条件生成步骤可折叠到同一张卡；被后续步骤复用或被子证明导入的条件保留生产卡。折叠由公共 `Certificate.planProofCards` 决定，HTML 与文本使用相同计划，费用仍按必要论证集合计算。旧复合覆盖也计入内部路径、饱和推导及收束，避免用一张卡的包装掩盖多次推理。

## 局部排法与组合控制

`count.local-layout` 接收 `args.cells`（至多 8 个未定格）和显式计数前提，独立检查至多 256 个局部排法，只有存在合法排法且每一种都支持所列 bool claim 时才接受。前提可以来自线索、无三连、普通 count Prop 或此前的扣减；可继续接 `fill`、单格推导或组合算子。只有一个合法排法时展示“唯一排法”；多个排法共有某格状态时准确展示排法数及共同结论。下界 `remainder` 允许减去包含外部格的上界，只要结果区域与扣除区域不相交，二者覆盖原区域即可。发现只复用原算子搜索队列，不枚举整盘。

普通 [V] 的多线索组合从目标邻接的线索出发，按共享未定格扩展连通线索集，依次尝试 3–8 条线索和 ±1 系数。每层最多保留 256 个集合，每次发现最多消耗 30000 个扩展/组合工作单位；在原算子队列中逐步让出控制，不调用 SAT 或枚举整盘。证书保留抵消后的完整形式及全部确定格，由独立 `bool.count-combination` 检查器验证；使用公共 writer 生成一张图卡，以真实论证费用参与现有排序。发现有预算限制，不声称穷尽所有线性证明。[M] 继续使用原加权发现器，[L]/[W] 禁用此普通计数算子。

`{ kind: 'total' }` 可作为 `count.source` 或其他计数算子的前提，在普通雷数模式下读取全盘剩余未知格的**精确**雷数；扣除已知雷时保留其证明依赖。总雷数容量证明复用 `source-cover → sum → bound-pair-conflict`，也可放入 `refute/cases/sequence`。局部发现枚举至多 4 个相连上界、最多 8 格，按实际出现次数计算整数上界；全局合计只拼接互不重叠的区域并为未覆盖格补 `capacity` 格数上界。局部覆盖与每个整体的拼接各至多扫描 4096 次，同时受共享预算限制，不承诺搜索完备性。

三个组合算子：

- `refute`：单个命题作为 claim，理论的 `negate` 返回全部相反情况，每种情况都必须有真实矛盾的子证明。
- `cases`：`args.split` 是分类命题，理论的 `split` 返回完整分类；每支必须推出共同 claim 或真实矛盾，至少一支推出 claim。
- `sequence`：`children` 是步骤序列，回放前展开；不引入假设、不重置事实、不额外计费。子证明路径的步骤序号按展开后的序列计算。

子证明仍用 `{ scope, imports, assumptions, steps, finish }`。反证路径为 `parent/refute:stepIndex`；多个相反情况追加 `/alternative:i`。分类路径为 `parent/step:stepIndex/case:i`。父事实必须显式导入，兄弟分支事实不可导入。只有 claim 回传父作用域。

`count exact k` 在内部值处的否定是“至多 k−1”与“至少 k+1”两种情况，在边界处只有一支。旧 `lemma`、`count-refutation`、`cases` 格式适配到同一组合回放，v1 的特殊规则仍保留兼容入口。

## 扩展一个理论

应用启动时调用 `Composition.createRegistry({ theories, operators })`，再用 `Certificate.createRuntime(registry)` 获得对应回放和搜索服务。注册表冻结，证明数据不能注册检查器。

理论提供 `normalize(body, snapshot, ctx)`、`negate(body, snapshot, ctx)`；需要分类时提供 `split`，需要从已知赋值判断目标时提供 `holds`。`negate/split` 返回 `Prop[][]`：外层是所有可选情况，内层是该情况中同时成立的假设。新增原子算子提供 `check(ctx, snapshot, { step, claims, premises })`；可选 `generate(ctx, snapshot, objective)` 生成候选，复用原搜索队列、工作预算、回放和费用比较。读取已知格的检查器应返回实际依赖的 `reads`。

`Cases.generatePropProof(ctx, initial, prop, options, runtime)` 搜索任意已注册理论的反证。`generateBoundProof` 是计数适配器。参考 `test_proof_composition.js` 的奇偶理论：新增理论与原子算子后，可直接自动反证、生成中间事实、参与分类，不增加专用搜索或回放引擎。

费用仍是必要论证集合的并集。来源、引用和组合包装零费；真实数学推导与矛盾计费；依赖不同分支假设的论证不能直接合并。费用标签同时保留命题内容、理论、必要假设和论证集合。

搜索受时间、work、checks、深度等预算约束；发现完整候选不代表已经穷尽全部证明。新接口没有全局最短保证。传播有具体目标格时，首个通过检查且给出目标赋值的步骤便结束该候选；只得到条件命题时仍继续传播。

## 专项回归（按需）

```sh
node hint-tool/test_proof_composition.js
node hint-tool/test_proof_count_lemmas.js
node hint-tool/test_unified_certificate.js
node hint-tool/test_unified_proof_operators.js
node hint-tool/test_proof_cost.js
node hint-tool/test_proof_writer.js
node hint-tool/test_unique_local_layout.js
node hint-tool/test_conditional_composition.js
node hint-tool/test_unified_proof_compatibility.js
node hint-tool/test_proof_scheduling_ui.js
```

计数引理回归覆盖原图八种变换、自动发现、8 费引理、12 费普通提示、SAT、伪造拒绝和图文同源。组合回归覆盖旧/新事实互操作、两种否定分支、顺序拼接、共同计数结论、新理论自动搜索、费用和假设隔离。条件回归覆盖任意 count Prop、逐项真值表、自动串联/应用、下界 `k` 的部分覆盖、条件反证，以及复用/跨分支导入时的图卡保护；两类短证均验证八种旋转与镜像。

旧统一搜索回归中的 `saturation_nested_cases` 在原 `work=1500000` 下会耗尽预算；关闭新增条件发现及旧覆盖费用修正的对照也如此。本次用 `UNIFIED_PROOF_WORK=6000000 node hint-tool/test_unified_proof_search.js` 完成七个案例验证，未修改实际应用的搜索预算。找到可校验证明仍不意味着已穷尽搜索空间。
