# B 格组差相消侧车

## 通用命题

已发表的若干格组关系可以反复比较，消去共同格子。如果最后得到“甲组比乙组多的雷，恰好等于甲组的格子数”，甲组全是雷，乙组全是空。组数、组大小、比较次数均可变；前提可以是任意已发表的精确格组计数或格组差，不要求来自数字线索。

`proof_balance_difference_recipes.js` 只生成已有原子的证书候选。空组使用 `n.difference-upper-bound` 和 `count.fill` 建立；若当前另有整组计数，可以继续用该空组的上界和 `count.remainder`、`count.fill` 建立满组。没有现有原子能建立的雷结论，不作为未经校验的目标输出。

## 真实推广盘的七步链

输入沿用已保存的 normal `[B]5x5-10-10250`；其 fixture 已改为真实默认七步断言：

```js
rows = ['.....', '...3.', '...4.', '....2', '?....']
target = { cell: 2, value: 0 }
evidence = [
  { kind: 'clue', cell: 13, value: 4 },
  { kind: 'clue', cell: 19, value: 2 },
  { kind: 'balance' }
]
```

只读取上述两个读数；格 8 的数字 3 只作为已知空格，不读取其读数。没有 `total`。

1. `count.source`：`{7,9,12,14,17,18}` 恰有 4 颗雷。
2. `count.source`：`{14,18,23,24}` 恰有 2 颗雷。
3. `count.compare`：消去 `{14,18}`，`{7,9,12,17}` 比 `{23,24}` 多 2 颗雷。
4. `b.line-difference`：比较第 3 列与第 5 行，消去共同格 22，`{2,7,12,17}` 与 `{21,23,24}` 雷数相同。
5. `count.compare`：消去两侧共有的格组，`{9,21}` 比 `{2}` 多 2 颗雷。
6. `n.difference-upper-bound`：`{2}` 至多 0 颗雷。
7. `count.fill`：格 2 为空。

生成器允许比较方向反转；例如“`{2}` 比 `{9,21}` 少 2 颗雷”是同一关系。实际证书只使用一条 B 线差，旧九步链的两条 B 线差不是必需条件。

## 三条计数都必要的变长例

这是一个构造的 8×8 数学推广例，不宣称是下载关卡或原始 IHS #1：

```js
rows = [
  '........', '........', '........', '.6.2.6..',
  '...?....', '........', '........', '........'
]
target = { cell: 19, value: 0 }
evidence = [
  { kind: 'clue', cell: 25, value: 6 },
  { kind: 'clue', cell: 27, value: 2 },
  { kind: 'clue', cell: 29, value: 6 },
  { kind: 'balance' }
]
```

三个线索的未知邻格分别有 8、7、8 格。先比较 25 与 27，再把所得差值与 29 的计数比较，得到十格组比 `{19}` 多 10 颗雷，因此 19 为空。同一入口自行选择这两个比较；证书共七步，包含三个 `count.source`、两个 `count.compare`、上界和定格。

此证书不需要 B 线差。独立 CNF 仅在专项测试中核对：全部授权前提与 B 有解，目标为雷无解；逐一删除任一线索，保留 B 和全部已知空格后，目标为雷均有解。删除任一线索也会让旧证书被公共 `verifyProof` 拒绝。

## 生产接入接口

模块只有 `CountDiff`、`ColorDifference` 两个依赖，不导入 Source、Operators、Composition 或 Certificate，因此父 source 可以加载它而不形成循环。

```js
Recipes.generate(ctx, snapshot, { target }, {
  lineCandidates: pureLineDifferenceIterator,
  budgets: { seeds: 128, nodes: 256, pairs: 2048, candidates: 2 },
  stats: {}
})
```

`lineCandidates` 接受原子候选迭代器，或 `(ctx, snapshot, objective) => iterator`。它只读取单步 `b.line-difference` 候选。父已接入 Source.generate；应传入 source 的纯线差枚举器，不能在 Source.generate 已接入本模块后再把整个 Source.generate 作为回调，避免递归。

父已在 Source.generate 的目标为空路径接入 Recipes。输出是 `steps` 数组，由公共 Cases 逐原子 inspect，再由公共 replay 重放；不要覆盖 `services.generateOperators`，也不需要新的 checker。

当前作用域已发表的精确 `count` / `color-difference` 先作为种子，保留真实 `kind/scope/id`。授权 `ctx.clues` 只补尚未发表的 `count.source`。没有对来源 operator 的判断；清空当轮原始 clues 后，已经发表的格组关系仍能生成同一续接证书。

虚拟节点只保存候选表达式及其来源 DAG，不提交 ProofState、不改变任何雷空状态、不运行整套计数传播。每次比较调用已有 `CountDiff.generateCompare`，候选先经过 `CountDiff.checkCompare`；末尾上界由 `ColorDifference.derivedUpperBounds` 生成。输出前只保留目标所依赖的 DAG，并从当前公开事实编号继续连续分配，删除所有未被使用的虚拟节点。

排序优先共同格子较多、包含计数事实的比较；它没有坐标、朝向或关卡号分流。二元比较的结果可继续参加比较，因此并未把可用线索数固定成两条。预算是独立的候选搜索限制，不能解读为数学命题的格组数上限。

基础 guard 为 `balance === true`、v2 正方棋盘，并拒绝与 P/E/S/M/L/W/N/X 等其它当前独立规则混合；不读取 `ctx.total`。本侧车不自建 registry 或 runtime；通过父 Source.generate 接入真实默认 P.proveHint。

## 独立专项与生产 Source 续接

Recipes 的 `require.main` 自检已完整迁到 `hint-tool/test_proof_balance_difference_recipes.js`。生产文件只导出 Recipes，不再在主模块尚未 loaded 时回读 Source；保留冻结 exports 合约，消除 Node 循环加载对冻结对象附加属性引起的 TypeError。

本轮唯一验收命令：

```bash
node hint-tool/test_proof_balance_difference_recipes.js
```

独立测试保留真实推广七步、已发表格组四步续接、三必要来源七步候选、删除前提拒绝、未授权数字改值与预算检查。三来源七步是 Recipes 候选，不冒称默认搜索选择。

新增原盘生产续接：先从 `Source.generate` 自行选择并公共重放完整候选，再取其真实已发表前缀，分别停在 `count.source`、第一条 `b.line-difference`、`n.difference-upper-bound`。每个状态的目标仍未知，随后重新从生产 `Source.generate` 取候选；第一条候选必须公共重放成功。检查同内容 prop 不重复发表、编号沿共享分配器递增、引用真实旧事实；前缀与续接合并后经公共 `verifyProof`，并核对前缀全在目标依赖链上。既不手填目标结论，也不指定线对、格组或中间读数。

后续扩大输入检查到已发表 legacy `bound`：将生产原盘链中的 `count.source` 与 `count.project` 转成公共 `bound/source`、`bound/project` 前序步骤，读数、格组和依赖全部沿用真实候选。它们先逐步 inspect，再从初始 state 公共重放；不直接向 snapshot 注入 bound。两种输入分别为已发表 bound 来源、已发表 bound 来源及子组上界。后者由真实 B 线差的 prop 上界投影出 bound 上界，因此每个上界都有可重放来源。生产 `Source.generate` 必须引用这两个真实 bound，不重新发表同内容 prop；单步候选也检查 `hasProp` 去重。

同一专项最后调用公共 `checkPattern`，原盘与真实推广各走一次默认 finder；不传 options，不修改生产搜索预算。这一轮不重复扫描其它 fixture。

本轮上述专项仅运行一次，退出 0，`ok / publicReplay / productionSourceContinuation` 均为 true：

| 已发表原盘前缀 | 前缀步数 | 生产续接步数 | 首条候选公共重放 |
| --- | ---: | ---: | --- |
| source | 1 | 7 | 通过 |
| source、Bline | 2 | 6 | 通过 |
| source、Bline、upper | 3 | 5 | 通过 |
| bound 来源 | 1 | 7 | 通过 |
| bound 来源及子组上界 | 4 | 4 | 通过 |

最新 bound 专项仅运行一次，`publicBoundInputs / defaultFixturesOnce` 也为 true。两种 bound 输入分别复用 1、2 个真实 bound 引用，首条生产候选通过；同内容 count 不重复发表为 prop，单步候选去重检查通过。原盘、推广各一次默认 `checkPattern` 均通过，分别八步、七步，默认搜索单次为 1192、837 ms；公共重放、删除 B 拒绝和三卡渲染通过。生产预算未修改。

迁移保留的真实推广七步、已发表格组四步续接和三必要来源七步候选均通过。旧事实复用、事实编号隔离、前缀目标依赖与必要前提删除拒绝通过。最新单次真实推广的侧车生成与重放为 13 ms，仅是候选专项耗时。

## 已记录的默认 fixture 验收

B fixtures 的 support 已删除私有闭包、定制 runtime、generateProduction 和自定义搜索入口。三个样例调用一次不带 options 的真实 `P.proveHint`，使用精确 `board.evidence`，然后由公共 `P.verifyProof` 重放。

最初命令为 `node hint-tool/check_pattern.js b5-7172-r0 b-balance-promoted b-balance-three-counts`。当前 bound 专项把原盘与推广的公共 `checkPattern` 纳入独立测试，各默认搜索一次；三来源仍检查 Recipes 候选及数学必要性，不额外运行默认 finder。

三来源例已有独立 fixture，不再只在侧车 CLI 里硬编码七步。当前真实默认选择已有 `bool.count-combination` 单步，而非 Recipes 七步候选；这一点如实保留，不用定制 options 强迫搜索改选。验收检查三条来源均参与目标依赖、删除任一来源允许目标相反雷空且原证书被拒绝。搜索成功与渲染分开报告；三来源链若当前 B view 尚未识别，明确标为 `pending-view`。

最初完整三 fixture 命令曾全部通过：原盘默认八步、推广默认七步，均公共重放且三卡渲染通过；三来源默认单步公共重放、三前提必要性与删除拒绝通过，B view 为 `pending-view`。最新 bound 专项只再次默认验收原盘与推广，各一次；合并 HTML 由这两次公共 fixture 验收更新。

原 Recipes 生产文件不再承载 CLI 自检；独立测试只报告实际验证的候选和生产 Source 续接，不用侧车耗时冒充默认搜索耗时。最新 bound 轮仅修改独立测试与 B docs；父 source/view/共享文件未修改。数学与精确推广输入见 `research-b5-7172-r0.md`。
