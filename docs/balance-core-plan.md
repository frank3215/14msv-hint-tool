# `[B]` 均衡后端实现与接口说明

本阶段只完成基础 `[B]` 的独立数学核心、CNF 编码、Engine/IHS 接入和解码标记。
证明、搜索、组合、扫描清单、网页和 Wiki 尚未接入 `[B]`。

## 规则语义

Steam 讨论原话为 “number of mines in each column and row is the same”
（<https://steamcommunity.com/app/1865060/discussions/0/592896116589074141/>）。
对 `N×N` 盘面，存在同一个 `k∈[0,N]`，使每一行和每一列的实际雷数都等于 `k`。
盘面数字仍是普通八邻雷数，`[B]` 不改变数字读法。

`k` 是约束内部的未知量。只在证据选中独立 `[R]` 候选时，才用总雷数进一步收紧盘面；
不能把关卡元数据里的 `total/N` 直接写进 `[B]`。

## 数学核心与 CNF

新增 `hint-tool/balance_core.js`，不依赖 Engine、证明或 DOM。

- `check(board, N)` 在完整赋值的盘面上逐行、逐列数雷，并要求所有计数相同。
- `commonCount(board, N)` 返回共同雷数，不平衡时返回 `null`。
- `rowCounts(board, N)`、`columnCounts(board, N)` 提供独立核对入口。
- `addClauses(cls, N, newVar)` 把一条 `{kind:'balance'}` 全局约束编码进 `cls`，
  同时返回选择器和各线的辅助变量元数据供专项测试检查隔离。

编码为每个 `k=0..N` 建立一个共享的一位选择变量，并强制恰有一个为真。
每一行、每一列各自建立前缀“至少 `j` 颗雷”变量；前缀递推对每个变量给出正反两个方向，
保证它确实等价于该前缀至少含 `j` 颗雷。选中 `k=t` 时，每条线同时被要求至少 `t` 颗、
至多 `t` 颗，所以所有行列共同等于同一个 `t`。

所有辅助变量都调用传入的 `newVar()`。共享的只有 `k` 选择器；每一行和每一列的单线
辅助变量互不重叠。`addClauses` 还检查分配器返回的新变量大于 `N*N` 且本次没有重复，
防止错误实现复用辅助变量。

## Engine / IHS / 解码入口

- `engine.js` 的 `encodeConstraints` 新增 `balance` 分支，调用 `Balance.addClauses`，
  继续使用 Engine 的同一个 `newVar` 分配器推进变量编号。
- `engine.js` 的 `checkConstraint` 新增完整盘面 `balance` 检查；`ruleFlags` 加入
  `balance`。`solveMax` 和通用 `computeHint` 可通过原有编码入口接收该约束。
- `ihs.js` 的 `buildCtx` 在 `opts.balance === true` 时加入一个独立的
  `{kind:'balance'}` 候选，位置在普通线索、其他全局规则之后、`total` 候选之前。
- `ihs.js` 的 `checkCandidate` 将 `balance` 交给完整盘面核心检查。
- `computeHintsJs` 只对当前证据掩码选中的候选加入子句。没有选 `total` 时，编码中的
  `k` 仍可在 `0..N` 之间选择；同时传入 `opts.total` 时，`total` 仍是单独的候选，
  只有它进入某条提示的 evidence 才参与约束。
- `game_clue_decoder.js` 接受 `[B]`，返回 `options.balance: true`。

P/E/S 与数字读法的原有互斥检查保持原样；新增 `balance` 不绕过这些检查。
由于证明和扫描尚未接入，`game_clue_decoder.js` 的
`RUNNER_UNSUPPORTED_FLAGS` 仍明确包含 `balance`。因此解码可以得到
`balance:true`，但 `validateRunnerOptions` 不会宣称当前扫描器已经支持 `[B]`。

## 真实 normalB 数据核对

读取只读数据：
`/home/cgf/文档/GitHub/14msv-proof-scan-data/all_puzzles_dedup.txt`。
用现有权威 `scan_levels.js` 的 normal 档选择条件筛选 `[B]`：

| 尺寸 | 原始 `[B]` 可用 | 无叹号 normal | 选出 |
| ---: | ---: | ---: | ---: |
| 5×5 | 300 | 100 | 100 |
| 6×6 | 300 | 100 | 100 |
| 7×7 | 300 | 100 | 100 |
| 8×8 | 300 | 100 | 100 |

四种尺寸都恰有 100 个无叹号关卡，选择没有缺额。

专项测试逐关从原始字符独立统计真雷位置，核对每关所有行列雷数相等且
`共同雷数 × N = 关卡总雷数`；再用 `decodeLevel` 重新解码并逐格比对真值。
共核对 4×100 个 normal `[B]` 关卡，解码结果与原数据一致。

## 真实 5×5 起始 IHS #1

权威 normal 选择下第一个 5×5 关卡为 `[B]5x5-10-7172`。解码后的起始盘面为：

```text
..22?
.....
2....
.....
.....
```

不把关卡总雷数作为证据时，`buildCtx` 的候选依次为：

| 索引 | 候选 |
| ---: | --- |
| 0 | `clue:2:2` |
| 1 | `clue:3:2` |
| 2 | `clue:10:2` |
| 3 | `balance` |

`computeHintsJs` 的 `#1` 为 `cell=0, value=1, cost=2`，精确 evidence 索引是 `[2,3]`，
对应 `clue:10:2` 和 `balance`，协议行是：

```text
H 2 0 1 clue:10:2 balance
```

默认 Solver 与 `propagator:true` 得到相同结果。另把 `total:10` 作为索引 4 的独立候选
加入后，`#1` 仍是上述目标、代价和 `[2,3]`，没有把 `total` 偷加进证据。

## 专项验收

唯一专项命令：

```bash
node hint-tool/test_balance_engine.js
```

测试覆盖：

1. 2×2 和 3×3 的全部盘面赋值，数学定义、`Balance.check`、`Engine.checkConstraint`、
   IHS `checkCandidate` 与 CNF 可满足性逐项一致。
2. 4×4 编码中共享 `k` 选择器只有一份，所有行和所有列的辅助变量分别来自分配器且彼此不重叠；
   同一分配器连续编码也不复用变量。
3. 不加总雷数时 `k=0..N` 都可满足；固定两旗的示例在只看 `balance` 时目标格可雷可空，
   加入独立的 `total:6` 候选后才由 `[balance,total]` 共同推出目标格安全。
4. `[B]` 不会绕过 P/E/S 与普通、加权、墙等数字读法的原有互斥检查。
5. 下载的 normalB 真值、N=5..8 的无叹号数量、解码选项和真实 5×5 `#1` 精确 evidence。

## 后续 proof / scanner 接口

- 证明上下文和请求需要保留 `balance: boolean`，证据对象使用 `{kind:'balance'}`。
- 证明搜索不能把 `[B]` 当成普通数字线索、总雷数或普通线性格组约束。
  没有获得足够可读的局部推理前，只能报告当前证据下没有简单证法。
- 扫描器的规则注册、请求字段和证据序列化需要显式传 `balance`；本阶段没有修改
  `scan_levels.js`、`scan_simple_direct.js` 或 `scan_worker.js`，也没有把 `[B]`
  加入扫描清单。
- 浏览器若直接加载 Engine 并尝试 `[B]`，还需按现有 UMD 顺序先加载
  `balance_core.js`；本阶段按要求没有修改 HTML/UI。
