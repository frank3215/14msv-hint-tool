# 逐 hint 扫描与网页提示语义核对

本文核对 `hint-tool/scan_worker.js` 的逐轮提示含义与当前网页 `hint-tool/index.html`、公共求解器 `hint-tool/ihs.js` 是否一致，并给出 runner 必须落实的两种状态转移。核对范围是一个固定 5×5 盘面；不包含游戏数据解码、全量关卡或随机回放。游戏 reveal 的规则依据取自仓库已有分析文档，执行 reveal 的数据解码由独立任务负责。

## 结论

runner 不能用一个隐含的 SAFE 更新方式覆盖两种任务。按当前 runner 的字段，应显式记录 `safeApply`，不要复用证明本身的 `mode` 字段（后者表示 `direct/refutation`），并逐轮执行“重算 → 取列表 #1 的首个 target → 执行一次该模式的状态转移 → 再重算”。

- **`safeApply: "reveal"`（游戏 playthrough 默认）：** 选中 `SAFE` 后，只把该 target 格替换为 `clueRows[cell]` 的真实字符。若该格是数字，它在下一轮作为新线索参与提示；若该格是 `?`，下一轮只得到这个已知安全格。其他 `clueRows` 与当前 rows 的差异不在本轮一起填入。
- **`safeApply: "blank"`（网页工具行为对照）：** `SAFE` 只写成 `?`，无论 `clueRows[cell]` 是否是数字。`MINE` 在两种模式中都写成 `F`。
- 两种模式的一次选择都只能取一个 target。即使一条提示带有多个 target，也不能把整组 targets 批量写入。
- 扫描器固定选择 #1 是用户指定的确定性策略。网页默认也选中 #1，但允许用户点任意行后再应用；这项自由选择能力不改变扫描器的逐轮 #1 规则。
- 两种模式必须使用独立成绩。它们的下一步图可能不同，不能混在一个命中率或步数里。

游戏必须揭示并非猜测。仓库的 `docs/14MSV_C_八连通_提示机制分析.md` §6 示例 3 记录了 `[C]5x5-10-10034` 的逐步轨迹：初始只有两个 `O`，第 3 步使用了刚揭示的 `(0,2)=1`，第 4 步又使用刚揭示的 `(0,3)=1`。如果 SAFE 只标成 `?`，这两步所需的数字不会出现，轨迹便无法按原游戏复现。因此游戏题扫描不能用网页的 `?` 行为排除 reveal，当前 CLI 默认 `reveal` 是正确的。

当前 `scan_worker.js` 的 `runRound` 对传入的 rows 求解，不关心 rows 是网页标记还是游戏揭示后的 `clueRows`。它在提示排序、#1 选择、H/U 解析后的 fallback 追加、证据标识和证明输入边界上未发现可证明的不一致。runner 必须完成所选 mode 的单次转移，再把新 rows 传给下一轮；`runRound` 本身不会修改或返回推进后的 rows。

## SAFE 与 MINE 如何更新盘面

网页的 `applyMineHint` 只设置目标格：

1. `t.value === 0` 时写 `S.marks[cell] = 2`。
2. `t.value === 1` 时写 `S.marks[cell] = 1`。
3. `buildProofRows` 把 `marks=2` 输出为 `?`，把 `marks=1` 输出为 `F`。
4. 随后调用 `recomputeAsync()` 和 `runAutoHint()`，重新计算下一轮提示。

因此网页的“安全（问号）”与游戏点击后的“安全并揭示数字”是两种状态。零线索展开、数字更新、自动连锁揭示都不属于 `applyMineHint`。

网页自动计算结束时的 `applyEvidence` 也只高亮证据和 target，不提交 board fact。只有点击某行的“应用”才调用 `applyMineHint` 写入目标格。`applyHintEntry` 只切换当前列表项、高亮证据并重算面板，同样不会写入目标格。

游戏模式采用同一轮次边界，但单格内容取自 `clueRows`：`applyTargetToRows` 只替换当前 target 一个字符。新出现的数字从下一轮开始作为证据；它不会把当轮尚未选的 `clueRows` 格一起写入。这样既使用真实显示内容，也保持“一次一格、不批量”。

## 为什么必须逐格重算

网页的 `applyMineHint` 每次只读取 `entry.targets[0]`，把它写入盘面后重新计算全部提示。当前 `/hint` 的 `H` 协议每行也只产生一个 target，所以常规列表天然是一行一个目标。若以后出现一个 entry 含多个 targets：

- UI 的“应用”按钮只在 `targets.length === 1` 时显示。
- 直接从代码调用 `applyMineHint` 时也只应用 `targets[0]`。
- 不存在“一次应用整组 targets”的网页语义。

逐格重算会真实改变后续 #1 及其证据；在 `safeApply=reveal` 下，目标格若揭示成数字，还会增加下一轮可用的线索。批量应用初始列表会跳过这些状态转移。`check_scan_parity.js` 用仓库现有的 5×5 `5+6−2−3` fixture 加一条测试用 `[R]=10` 规则验证网页 `blank` 路径，四轮目标为：

| 轮次 | 目标格 | 值 | 写出字符 | 最小证据 |
| --- | --- | --- | --- | --- |
| 1 | 0 | 安全 | `?` | `clue:8:5`、`clue:16:6`、`total:10` |
| 2 | 1 | 安全 | `?` | `clue:8:5`、`clue:16:6`、`total:10` |
| 3 | 5 | 安全 | `?` | `clue:8:5`、`clue:16:6`、`total:10` |
| 4 | 12 | 雷 | `F` | `clue:8:5`、`clue:16:6`、`total:10` |

这张盘面来自 `hint-tool/test_v_clue_combinations.js` 已有 fixture；额外的 `[R]=10` 只用于覆盖规则证据，不是当前分配的游戏扫描目标。

## H、U 与 fallback 的顺序

公共 IHS 在 `computeHintsJs` 中先按 `cost` 升序、同代价按 `cell` 升序排列已找到的 H，再按 backbone 遍历顺序输出 U。网页解析时：

1. 按响应行顺序加入全部 H。
2. 对每个 U 构造一份“完整原证据”作为 fallback，并追加在全部 H 之后。
3. 不再次按 fallback 的数值 `cost` 或 target cell 排序。

fallback entry 的语义是：

- `fallback: true`；
- `cost` 等于完整原证据的条目数；
- evidence 是盘面已翻开线索，加上启用的 `[C][O][Q][T][D]`，最后是启用时的 `[R]`；
- 它与普通最小代价证据一样可以被选为 #1，也可以被 runner 应用。

`scan_worker.js` 保留 `computed.hints` 的原顺序，然后才追加 `computed.unfound` 的 fallback，且不做第二次排序；这一点与网页一致。

## 证据标识、规则与读数模式

扫描器不能用显示标签决定证据身份。稳定标识如下：

| IHS 候选 | 证据对象 | 文本标识 |
| --- | --- | --- |
| 线索 | `{kind:"clue", cell, value}` | `clue:<cell>:<value>` |
| 总雷数 | `{kind:"total", value}` | `total:<value>` |
| 其他规则 | `{kind:"conn"}` 等 | `conn`、`outside`、`quad`、`triple`、`domino` |

`cell` 是行优先的 0-based 值。`label` 只用于网页展示。

需要区分三类信息。

1. **读数模式 `[M]`、`[L]`、`[W]`**：它们决定同一显示数字怎样解释为约束。它们附加在每条 clue 候选上，不是独立候选，不出现在 evidence 列表中，不计 cost。`proveHint` 必须通过顶层 `multi`、`liar` 或 `wall` 收到该模式。
2. **规则候选 `[C]`、`[O]`、`[Q]`、`[T]`、`[D]`、`[R]`**：每条启用规则各是一个候选，可被最小证据选中；选中后占 1 个 cost，并作为对应 evidence entry 交给证明。
3. **相消/十字线模式 `[N]`、`[X]`**：它们改变 clue 的读法，不另设候选。网页给选中的 clue 附加 `cancellation` 或 `cross` 元数据；`candidateToEvidence` 走相同映射。`proveTarget` 另把全局模式放入顶层字段。

总雷数 `[R]` 既存放在盘面规则中，也作为 IHS 候选参与全盘求解。网页 `syncHintBoard` 从规则取得 `board.total`，JS worker 收到 `total`；`scan_worker.runRound` 用整数 `request.total` 覆盖 `options.total`。因此 runner 应显式传入：

```js
{
  N,
  rows,
  total: totalRule ? totalRule.value : null,
  options: {
    conn, outside, quad, triple, domino,
    multi, liar, wall,
    cancellation, coloring: 'checker', cross, reach: 2,
  },
}
```

`[R]` 是否进入某条提示的证明，只能看这条提示的 `evidence` 是否含 `{kind:"total", value}`。盘面上存在总雷数，不代表每条最小提示都引用了它。`scan_worker.proveTarget` 只在选中证据含 total 时给 `proofInput` 写 `total`；`check_scan_parity.js` 同时检查了无 `[R]` 的盘面，以及盘面有 `[R]` 但某个最小 entry 的证据不含 `[R]` 的情况。

`[R]` 若出现在 evidence 中，cost 就包含这一个候选，不能把它当免费全局事实。`M/L/W` 则是读数模式，不是 evidence，也不能写成 `{kind:"multi"}` 之类候选。

## IHS 默认参数注意点

`ihs.js` 的 `buildCtx` 使用 `opts.conn !== false`，所以省略 `options.conn` 会默认启用 `[C]`。网页始终显式传入布尔值。runner 构造 options 时必须为所有规则填写明确的 `true/false`，不能只传启用的规则。

网页 JS worker 的完整 options 形状是：

```js
{
  conn, outside, quad, triple, domino,
  multi, liar, wall,
  cancellation, coloring: 'checker', cross, reach: 2,
  ...(total != null ? { total } : {}),
  propagator: true,
}
```

`scan_worker.runRound` 会设置 `propagator: true`，但不会补全缺失的 `conn` 等布尔项。这是 runner 的调用责任，不应依靠求解器默认值。

## 不能把隐藏总量注入证明

提示计算可以使用完整盘面规则来找最小证据，证明阶段只能使用该条提示的 evidence，加上盘面本身的已知事实和读数模式。

- 规则 `[R]` 已启用且仍保存在盘面规则里，但本条 evidence 没有 total 时，`proofInput` 不得带 total。
- 证明器不应从 `rules`、棋盘元数据或全盘最大雷数中另行补回 total。
- `M/L/W` 是解释线索所必需的读数模式，可以放顶层字段；这不等同于新增一条雷数证据。

现行 `scan_worker.js` 满足上述边界。`check_scan_parity.js` 检查无 R 配置的 `proofInput`/证明结果均无 total，也检查带 R 盘面中未引用 R 的 entry 仍以 `proof.total=null` 证明；在逐轮 #1 选用 `[R]` 时，再确认 total 被传递，并验证删去该 evidence 后证明失败。

## 对 runner 的准确要求

- 建议把当前字段 `safeApply` 同时写入运行、关卡、每轮记录顶层，取值为 `"reveal"` 或 `"blank"`。证明结果的 `mode` 表示 `direct/refutation`，必须与盘面转移模式分开命名或分字段保存。
- 游戏 playthrough 使用 `reveal`，也是当前 CLI 的默认值。每轮只取 #1 的首个 target：`MINE` 写 `F`；`SAFE` 只把该格写为 `clueRows[cell]` 的字符。
- 网页行为对照使用 `blank`（`--safe-apply blank`）。每轮只取 #1 的首个 target，`SAFE` 写 `?`、`MINE` 写 `F`。
- 两种模式都在一次转移后重新运行下一轮；不要缓存初始 entries 后连续应用多项，也不要一次把 `clueRows` 的多个差异格写入。
- 规则解码后保存完整 `rules`；调用 `scan_worker` 时按上述形状显式构造全部布尔 options，并单独传 `total`。
- 记录每轮的选择：序号、`safeApply`、target、cost、原始 evidence 标识、fallback 标志、推出证明和转移结果。
- `reveal` 与 `blank` 的盘面转移、完成步数和命中率分别汇总，不放进同一个总分。

## 当前 runner 核对与最小建议

当前 `hint-tool/scan_simple_direct.js` 已做到：

- CLI 默认 `safeApply: "reveal"`，可用 `--safe-apply blank` 切到网页标记语义；
- 一次只替换当前 target 一个字符，不把 `clueRows` 的其余差异批量写入；
- 每次运行的所有关卡被统一设为同一个 `safeApply`，避免 manifest 逐项覆盖造成混算；
- `summary.json` 顶层和 `config` 都记录 `safeApply`，显式 resume 模式冲突会被拒绝，未显式指定时沿用 checkpoint 的旧模式；
- 成功应用的那一轮在 `apply.mode` 中记录相同值。

仍有一个小的可追溯性建议：每轮 `hintRecord` 顶层没有 `safeApply`，而 `proof.mode` 表示 `direct/refutation`；失败或未成功应用的一轮只能从 summary/checkpoint 反推转移模式。最小修复是在构造 `hintRecord` 和 `levelResults[]` 时都写 `safeApply: level.safeApply`，同时保留 `proof.mode` 的原含义。这不影响已达成的一轮一格行为，也不改变算法。

## 专项验证

运行：

```bash
node hint-tool/check_scan_parity.js
```

脚本只使用公共 `ihs.js`、实际 `index.html` 中的页面解析/应用函数、`scan_worker.js`、runner 的单格转移函数和一张仓库已有的固定普通 5×5 fixture。它通过 Playwright 路由和页面桥接验证网页 mark 路径；游戏 reveal 的盘面解码按任务边界留给独立实现。检查内容为：

- 公共 IHS 与网页实际 H/U 解析出的 target、cost、fallback 和 evidence 一致；
- 网页 `safeApply=blank` 逐格应用得到 `? / ? / ? / F`，并且每轮重算；
- runner 默认 `safeApply=reveal`；`reveal` 只把目标格写成对应 `clueRows` 字符，`blank` 只写 `?`，两者都不批量复制其他 `clueRows` 格；
- `[R]` 是独立候选，选中时占 cost，未选中时不进入 `proofInput`；
- fallback 保持追加顺序并使用完整证据，且 fallback target 也可以单格应用；
- `[M]/[L]/[W]` 是附着在线索上的读数模式，不是独立 evidence 候选。
