# normal:Q:6x6/[Q]6x6-14-7175@r17 研究记录

## 结论

目标格 `5` 必为空。最小证据只需要 `quad` 与 `total=14`：`parseRows` 计得 10 面已知旗、11 个未知格，所以未知格中恰有 `14 - 10 = 4` 颗雷。四个两两不重叠的 `2×2` 方块各至少有一颗雷，已经用完这 4 颗雷，因此不在四个方块里的目标格 `5` 为空。

这条结论可以由现有 v2 `bound` 原子 `remainder` 一步表达，并由现有公共校验器与 `proof_algebra_view.js` 的单卡规则直接呈现。同一命题也适用于当前 scope 已发表的 `exact` / `max` 计数格组，不要求格组覆盖全盘，也不排除只用一组或没有 `total` 的情形。当前缺口只在“收集整体格组并发现不交下界覆盖”的搜索入口，不需要新增算子、checker 或图卡模块。

## 精确盘面与证据

目标记录：

`/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/997dac7b048c077d.json`

- `id`：`normal:Q:6x6/[Q]6x6-14-7175@r17`
- `rows`：`['FF?FF.','34F4..','3F?3..','FF4F3.','.4F33.','1.2..?']`
- `target`：`{ cell: 5, value: 0 }`
- `evidence`：`[{ kind: 'quad' }, { kind: 'total', value: 14 }]`
- `parseRows` 后的旗：`[0,1,3,4,8,13,18,19,21,26]`，共 **10** 面。
- `parseRows` 后的未知格：`[5,10,11,16,17,23,24,29,31,33,34]`，共 **11** 格。
- 未知格中的剩余雷数：`14 - 10 = 4`。

盘面数字格只作已知安全格，不读取数字值。证明入口的 `clues` 为空，证书只读取 `total` 与 `quad`。完整雷布局
`[0,1,3,4,8,13,16,18,19,21,23,26,31,34]` 只用于确认样例的旗、总数和 `[Q]` 方块相互一致，不传给证明搜索。

## 当前默认入口的实测

在未接入新发现入口的当前代码上：

```bash
node hint-tool/first_proof.js /home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/997dac7b048c077d.json
```

命令以状态 1 退出，原因是默认最优结果仍是 v1 反证/分类结构：首步为 `lemma`，共 5 步，入口以 `conflict` 结束，实际使用了 6 条假设。直接调用 `proveHint` 的同配置也得到 `method: 分类讨论`。`atomicOnly: true` 则返回“统一算子搜索在本次预算内未找到完整证明”。因此当前默认 `proveHint` 确实漏掉了这条一步直证。

## 通用命题

设 `W` 是当前 scope 的一个计数格组，已有事实给出其中至多有 `k` 颗雷，或恰有 `k` 颗雷。`W` 可以来自整数总数，也可以来自当前 scope 已发表的 `exact` / `max` 计数事实；它不必是全盘未知格。若能在 `W` 中找到 `k` 个两两不重叠的非空子格组 `G1,…,Gk`，且每组都至少需要一颗雷，则 `W \ (G1 ∪ … ∪ Gk)` 中的格全为空。

这个命题不依赖棋盘尺寸、`k` 的值、组数上限、每组大小、固定朝向、整体是否全盘或信息来源。本盘是 `k=4`；推广盘是 `k=5`；无总量小例从线索发布的整体使用 `k=2`。发现器允许 `k=1`，单组覆盖也走同一个生成过程；它还只收集“至少一颗雷”的单位下界，因为公共 writer 已对“`k` 组各至少一颗，恰好用完 `k` 颗”提供单卡直述。更大的下界需要另一层算术说明，不在这条简单图卡路径的承诺内。

## 现有原子为何足够

公共校验器当前已接受下面这条普通 v2 步骤：

```js
{
  kind: 'bound',
  id: 1,
  bound: { cells: [5], side: 'max', value: 0 },
  rule: {
    type: 'remainder',
    from: [
      { kind: 'total' },
      { kind: 'quad', top: 10 },
      { kind: 'quad', top: 22 },
      { kind: 'quad', top: 24 },
      { kind: 'quad', top: 27 },
    ],
  },
  conclusions: [{ cell: 5, val: 0 }],
}
```

`proof_operators.js` 的 `read` 与 `verifyV2Bound` 接受 `total`、`quad`、已发表的 `bound` / `prop` 计数事实和 `remainder`；`proof_certificate.js` 能重放；`proof_algebra_view.js` 的共享 writer 已把总数整体和已发布的计数整体都写为结论卡：

> 绿框 A为空。全盘未知格只剩 4 颗雷。蓝区、橙区、紫区、青区各至少有一颗雷，且互不重叠。这些雷全在这 4 组中，所以绿框 A是空。

因此没有新增 checker、算子注册项、`proof_composition.js` 节点或 `_view.js`。新增的 `hint-tool/proof_quad_group_cover.js` 只做组合发现：收集当前 scope 已发表的 `exact` / `max` 整体格组（有 `ctx.total` 时也收集总数整体），收集单位下界，枚举两两不交的恰好 `k` 组、按组外未知格较少者排序，然后产出上述普通 `remainder` 候选。`k=1` 不受排除。预算 `WORK=4096`、`MAX_PACKINGS=32`、`MAX_CANDIDATES=8` 是发现预算，不是棋盘或样例上限；发现器没有关卡号、绝对坐标或原盘布局分支。

## 已做的不同尝试

以下尝试都只使用 `quad` 与 `total=14`，没有把盘面数字读数加入证据。

1. **当前完整入口与纯 v2 算子搜索。** `first_proof.js` 默认仍给出旧的反证分类；`proveHint({atomicOnly:true})` 在统一算子搜索中返回未找到完整证明。默认 `Cases.generateProof` 的算子记录也显示未产出目标直证，并进入状态/深度上限。
2. **现有中间计数、总量与覆盖族。** 对这盘分别调用 `Count.prove`、`proveSimpleRemainder`、`proveExclusiveCounts`、`proveTotalCapacity`、`provePartitionPack`、`proveExactGroupCover`、`proveDifferenceCapacity`、`proveLayoutCases`，结果全部为 `null`。这些入口都要求线索、局部重排或已有上界，不能直接组合“全盘 4 雷 + 四个全盘方块”。
3. **2×2 packing 与配额比较。** `Core.findQuadPacking` 若直接拿全盘 11 个未知格调用，确实能给出四组 `tops=[9,22,24,27]`、组外 `[5,11,17]`；但生产入口的 `quadQuota` / `quadPackingInfo` 只按单条数字线索的未知邻格调用。本盘证据没有 `clue`，所以 `Rules.createLocalRules(ctx).next` 连续返回 `null`，不能用盘面现成数字来补调用。`quadOverlapInfo`、`quadJointInfo` 也需要两条线索才能启用。
4. **全盘算子组合重排。** `proof_operators.js` 的 `arithmetic` 把 `MAX_GROUP=8` 也用于整体计数，当前全盘未知格有 11 格，因而总数被过滤；其 `primary` 只收已有引用、投影或 `clue` 来源，原始 `quad` 来源不会进入求和；`countRefs` / `projectedEntries` 也没有纳入原始 `quad`。所以现有 `sum/remainder` 发现层没有生成“总数减四组下界”。这就是本次确认的最小接入缺口。
5. **线性界与精确覆盖。** `Linear.prove` 为 `null`；`source-cover` 依赖有效上界，而本盘没有任何上界前提；`count.fill` 也要先有把目标纳入的界才能定值。直接 `remainder` 本身即可携带 `max 0` 结论，故无需再串多余步骤。
6. **少量枚举只作后端核对。** 没有把枚举写成证明卡。枚举只用于确认原盘、推广盘和无总量小例的完整雷布局、目标必空及推广盘五组的关键性，详见下节；正式证明仍走公共 `remainder` 与现有 `source` 步骤。

## 原盘与真实变难推广

三个样例都走 `pattern_cases/q6-7175-r17-support.js` 中同一个默认 `Prover.proveHint` 搜索入口，随后由公共 `Prover.verifyProof` 重放；搜索器只收到盘面、目标和证据开关，不收到组索引或证书模板。

| 样例 | 旗 | 未知格 | 未知格剩余雷 | 搜索得到的不交组（`quad.top`） | 组外结论 |
|---|---:|---:|---:|---|---|
| 原盘 | 10 | 11 | 4 | `[10,22,24,27]` | `[5]` |
| 推广盘 | 4 | 21 | 5 | `[0,12,14,2,4]`（即五组 `0,2,4,12,14`） | `[23]` |

原盘四组实际覆盖的未知格为 `[10,11,16,17]`、`[23,29]`、`[24,31]`、`[33,34]`，恰好 10 格；目标 `5` 是第 11 个未知格。发现器也枚举到另一组 `[9,22,24,27]`（组外 `[5,11,17]`），搜索按组外更短先产出单格结论。

推广盘使用：

```text
rows = ['......','......','....F1','....2.','F2F2F1','121211']
total = 9
target = { cell: 23, value: 0 }
evidence = [{kind:'quad'},{kind:'total',value:9}]
```

它有 4 面旗、21 个未知格，故未知格中剩 `9 - 4 = 5` 颗雷，比原盘多了 10 个未知格，并需要 5 组而非 4 组。样例自检用完整布局 `[0,2,4,12,14,16,24,26,28]` 核对旗、总数和每个 `2×2` 方块，不读取任何数字格数值，也不把这个布局传给证明搜索。同一生产搜索从全部 `[Q]` 方块中自动选出唯一的五组不交覆盖 `[0,2,4,12,14]`，覆盖 20 个未知格，组外只剩目标 `23`。

推广盘另外验证了五组都不可少：

- 从全部合法 `[Q]` 未知组中枚举五组不交覆盖，只有 `[0,2,4,12,14]` 这一组；删去任一所选组后，没有其它五组覆盖可替代。
- 对任一被删的组，保留其余四组“至少一雷”和总雷数 5，可以构造一个目标 `23` 为雷的计数反模型：让目标加其余每组一格共 5 格为雷，被删组为零。因而该组被删后，单靠剩余前提推不出目标为空。
- 在公共 `inspectOperator` 中，从原步骤的 `rule.from` 删去 `total`、删去 `quad` 证据或删去任一个组引用，该 `remainder` 都被拒绝；同一生产搜索删去 `total` 或 `quad` 后也不再给出目标为空直证。

两盘生成的图卡均只有一张，标题为“绿框 A为空”，目标以字母 A 标出；原盘四组/推广盘五组分别使用互异染色。两盘证据都没有 `clue`，因此图卡不伪造线索序号，盘面数字也不进入读取链。卡片没有出现“名额”“容量”“份雷”“联立”“反证”“分类”“枚举”“假设”或算式。

## 发布格组的 N=4 小例（无总量、无 R）

最初建议的 N=4 盘 `['....','.2??','..??','????']` 不可满足：第 1 行的 `6,7` 与第 2 行的 `10,11` 都是已知安全的 `?`，右下 `2×2` 方块 `[6,7,10,11]` 全是安全格，不可能满足 `[Q]` 的“每个 `2×2` 至少一雷”。另外目标 `2` 与线索 `5` 相邻，处在“线索 5 的未知邻格整体”内；正确关系是目标 `2` 位于整体内、两条 `[Q]` 下界组之外，并由整体余数推出为空。

把第 2 行第 3 列改回未知格后得到有效盘：

```text
rows = ['....','.2??','..?.','????']
clues = [{ cell: 5, value: 2 }]
quad = true
target = { cell: 2, value: 0 }
total = 无
```

`parseRows` 的未知格为 `[0,1,2,3,4,8,9,11]`。唯一授权线索 `5` 读数为 `2`，它的未知邻格整体是 `[0,1,2,4,8,9]`；其中两条互不相交的 `[Q]` 下界组为 `top=0` 的 `[0,1,4]` 和 `top=8` 的 `[8,9]`。两组各至少一雷，恰好用完线索整体中的 2 颗雷，所以整体中组外的目标 `2` 必为空。对全部未知格枚举并施加 `[Q]` 与线索 5 后，唯一完整布局是 `[1,3,9,11]`；该布局只用于样例自检，不进入证明搜索。

这条小例在同一个生产入口上验证了两条实际链路：

1. 默认 `Prover.proveHint` 的最终证书是 4 步：第 1 步由普通线索 `5` 经 `source` 发布整体 `exact 2`（`bound id=1`）；第 2、3 步分别发布 `top=0`、`top=8` 的单位下界；第 4 步用 `remainder` 从 `bound id=1` 和两个单位下界得到目标 `2` 为空。公共 `directGoalSteps` 的实际目标依赖包含第 1 步与第 4 步；最终 `remainder` 的第一个引用是 `{kind:'bound',scope:'root',id:1}`，公共 trace 的读链也读取了该整体的每个未知格。
2. 单独核对已发布整体的生产快照时，`QuadGroupCover.propose` 确实自然产出了候选：`remainder` 直接以 `{kind:'bound',scope:'root',id:1}` 为第一个前提，再引用 `top=0`、`top=8` 两个原始 `[Q]` 下界，结论为目标 `2` 为空。将该普通 `source` 步骤公共提交后，再取 `propose` 的首个候选，公共 `runtime.replayNode` 与 `runtime.verifyProof` 均接受 `source → remainder` 的两步直证，trace 的最终引用仍是该已发布整体。完整生产搜索在等价分解的代价相同时保留了 4 步 incumbent，但它的目标读链同样经过 `bound id=1`，因此不是绕开整体直接构造结论。

支持代码还直接检查 `propose` 的整体收集边界：在无 `ctx.total` 的合成快照中，分别发布格组 `[2,8,9]` 的 `exact 1` 与 `max 1`，同一 `propose` 都会以已发表事实为整体，与包含其中的单位下界 `[8,9]` 组合，得到 `[2]` 为空。这验证了 `k=1` 和 `max` 整体没有被特殊排除，且没有全盘总量依赖。

该小例生成的图卡仍只有一张，标题为“绿框 A为空”：目标以字母 `A` 标出，线索 `5` 带 `①` 序号，两个 `[Q]` 下界组使用互异染色并保留 `quadTops` 标记；正文只谈雷、空、线索读数和 `[Q]`，没有“名额”“容量”“份雷”“联立”、反证、分类、枚举、假设或算式。共享 writer 未改动。

## 给父代理的最小接入

只需把发现器接到现有算子队列，不动校验器、注册表、组合节点或视图：

1. 在 `hint-tool/proof_operators.js` 的 UMD 依赖中加入 `proof_quad_group_cover.js`：CommonJS 用 `require('./proof_quad_group_cover.js')`，浏览器用 `root.HintQuadGroupCover`，并把模块作为工厂参数传入。浏览器页面需在 `proof_operators.js` 之前加载该脚本。
2. 在 `generation()` 的 `proposals()` 的 `iterators` 列表中增加一个普通生产者：

   ```js
   ...(!onlyPartitions && c.quad
     ? [QuadGroupCover.propose(c, snap, objective?.target)] : []),
   ```

   接入条件不要求 `Number.isInteger(c.total)`：`propose` 会读取当前快照里同 scope 已发表的 `exact` / `max` 计数事实作为整体；有 `ctx.total` 时也同时收集总数整体。`k=1` 在同一个 packing 生成过程中自然处理。
3. 无需新增校验器或图卡。`propose` 返回普通 `bound` / `rule.type: 'remainder'` 候选。已在 `proof_operators.js` 的生产队列登记，并移除 `proof_search.js` 中 `preferQuadDirect` 的总量限制；否则无总量原例仍会默认选择旧反证。默认入口的三个样例均选择直接证明。
4. 本次没有修改上述共享文件，也没有提交。新增与修改仅限：
   - `hint-tool/proof_quad_group_cover.js`
   - `hint-tool/pattern_cases/q6-7175-r17-support.js`
   - `hint-tool/pattern_cases/q6-7175-r17-original.js`
   - `hint-tool/pattern_cases/q6-7175-r17-promoted.js`
   - `hint-tool/pattern_cases/q6-7175-r17-derived-whole.js`
   - `docs/research-q6-7175-r17.md`

## 唯一验收命令

```bash
node hint-tool/check_pattern.js q6-7175-r17-original q6-7175-r17-promoted q6-7175-r17-derived-whole
```

该命令同时验收三个样例：原盘和变难推广盘保留单步目标依赖、单卡 writer、染色/字母、删前提拒绝及推广盘五组关键性；无总量小例检查发布整体、`propose` 实际产出、公共 replay/read 链、单卡图卡，以及 `exact` / `max` 的 `k=1` 收集。
