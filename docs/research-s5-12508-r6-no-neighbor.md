# S r6 无雷邻接入研究

## 冻结行与证据边界

原始记录取自
`/home/cgf/文档/GitHub/14msv-proof-scan-data/supplemental-5439f06/S-5/hints.jsonl`
第 7 行，id 为 `normal:S:5x5/[S]5x5-10-12508@r6`，`round: 6`。

- 盘面：N=5，`rows = ['??1..','?.1..','11...','.....','.....']`。
- 目标：`target = {cell: 6, value: 0}`，即目标格为空。
- 证据：`evidence = [{kind: 'snake'}]`，`evidenceIndices = [4]`，没有授权任何数字线索，也没有授权总雷数。
- 该 JSON 行内有题库元数据 `total: 10`；生产输入与样例均不把它写入 `total`，证明只能使用盘面已知事实和 `[S]` 本身。
- 冻结时 `proofStatus` 为 `proof_failed`，`error` 是“统一算子搜索在本次预算内未找到完整证明”。

样例 `hint-tool/pattern_cases/s5-12508-r6.js` 只保留上述盘面、目标和 `snake` 证据。`clues` 为空，`total` 不出现。

## 数学命题

`[D]` 规定每颗雷在上下左右恰有一颗雷。`[S]` 规定每颗雷在上下左右有一颗或两颗雷；`snake_proof.js` 还要求在完整盘面中恰好有两个端点并连成一条路径，但这里只用前一条必要条件：

> `[D]` 与 `[S]` 中，每颗雷至少有一个正交雷邻。

因此，若一个尚未翻开的格 A 的上下左右四格都已经是已知安全格，那么 A 不可能是雷，只能是空。

证明只用四邻几何和已经确定的安全事实，不用枚举、反证、分类讨论、数字线索或总雷数。它也不使用 `[S]` 的两端点、连通性或单雷不合法等额外性质。相反，`[D]` 的“恰有一个雷搭档”、共享搭档覆盖等更强结论仍然只供 `[D]` 使用。

## 生产规则接入

改动仅在 `hint-tool/proof_rules.js`：

1. `dominoCapacitySteps(st)` 的入口由只允许 `ctx.domino` 放宽为 `ctx.domino || ctx.snake`。
2. 函数先统一生成基础规则 `domino-no-partner-safe`；随后若 `!ctx.domino` 就立即返回。因此 `[S]` 只拿到“目标四邻全安全则目标空”这一条共同必要条件，不进入任何其余 `[D]` 生成段。
3. `dominoCapacity(st, conflictsOnly)` 的自身入口也同步放宽为 `ctx.domino || ctx.snake`。这是 `next()` 上游真正调用生成器时需要的第二处守卫，单独改 `dominoCapacitySteps` 不够。
4. `verifyDerive` 的 `[D]` 规则组中，只有 `domino-no-partner-safe` 允许 `ctx.domino || ctx.snake`；其他所有 `[D]` type 仍严格要求 `ctx.domino`。
5. `verifyDerive` 顶部针对 N/X 普通线索读法的原总守卫保持不变，不加入 `domino-no-partner-safe` 白名单。因此 N/X 下的原始 legacy no-partner 仍按原 reader guard 拒绝；普通 D/S 上下文的 legacy 无雷邻继续按四邻安全事实校验。

没有为 `[S]` 设置 `ctx.domino = true`，没有改动 `ctx.adj`，也没有为无雷邻规则增加数字 reader guard。父接线后的 v2 公共 atom 只读当前盘面状态，独立核对目标与四邻安全事实，不经过普通线索 checker；因此混合读法状态接力无需放宽原 N/X reader guard。

## View 与图卡

新增 `hint-tool/proof_no_mine_neighbor_view.js`，浏览器全局名为 `HintProofNoMineNeighborView`，接口为：

- `verify(proof, trace)`：完整核对证明、公共 `Certificate.verifyProof` 整链、给定 trace 与公共重放一致性、每步状态连续性、目标依赖链、末步为推出目标的 `domino-no-partner-safe`，并逐 step 找到可解释的图卡归属。省略或篡改步骤均拒绝。
- `render(proof, trace)`：返回 `{writer, items, cards, html, text}`；`cards` 是共享 `View.createProofWriter` 实际生成的卡。
- `inspect`、`inspectStep`、`card`、`handles`、`html`、`text` 作为辅助公开接口。

该 View 默认接受 v1 和 v2 的完整直接链。原盘 `[S]` 是 v2 的一步链，输出一张实际 Writer 卡，标题为 `A为空`，正文说明 `[S]` 每颗雷上下左右必须紧挨着另一颗雷、A 的四个正交邻格都已知为空，因此 A 为空。`[D]` 走同一入口时保留“每颗雷有一个正交雷搭档”的朴实说法；v1 `[D]` 也由专项直接复核。

推广链中每个公共 trace 步骤都必须进入自己的卡，不能只画最后一步。当前 View 能独立解释的前置步骤是：

- `clue-unit`（v2 实际生成所用 `derive/clue-unit`，也兼容参数带线索的 `bool.clue-unit`）；
- `[S]` 的 `bool.snake-degree-safe`，即某颗雷已有两个正交雷邻，其余未知正交邻为空。

若公共重放中出现其他无法由本 View 朴实解释的前置步骤，View 选择明确拒绝，而不是静默跳过或把未解释的链算作可读。父的 v2 atom 可以只读盘面状态独立核对混合读法中的安全四邻；若后续需要本 View 为这类前链直接出卡，再由父决定是否补对应前置卡解释。

## Wiki 示意

首图使用完整的 5×5 原生小棋盘：中心 A 未定，上、下、左、右四个正交邻格已空，其余 20 格都是未定问号；推理后只有中心变成单个“空”，四正邻与其余 20 格保持原状。这样不会用“除中心外全空”的不可满足 `[S]` 盘面讲现象。图下注明其余未定格中可以取正交相邻的两格作为雷、其余为空，得到有两个端点的合法两雷蛇（`[D]` 下相邻两雷也满足搭档要求），所以图示前提可以满足。首图和正文不引入数字读法，也不强调未定斜角为空。

## 推广样例

`hint-tool/pattern_cases/s5-12508-r6-promoted.js` 改变关键条件，目标格 12 的四个正交邻格是 7、11、13、17：

- 初始时 11、13、17 已知为空，7 未定；
- 唯一授权线索是格 2 的数字 0；
- 格 2 看得到 7，但看不到目标 12，因此先由 `clue-unit` 得到 7 空；
- 7 空之后，目标 12 的四个正交邻格才全部为空，再由 `domino-no-partner-safe` 得到 12 空。

反例把格 13 从已知空改回未知：线索 2 仍推出 7 空，所以前一步继续成立；但目标 12 的正交邻格 13 不再安全，末步必须被拒绝。

原盘反例把目标 6 的一个已知安全正交邻格 1 改回未知，无雷邻步骤必须拒绝。

推广盘的未定格为 7、12、23、24。线索 2 推得 7 空之后，取 23、24 为雷、其余为空，仍构成一条有两个端点的合法两雷蛇；最终 12 也推为空时，23、24 仍是相邻未知格并保持同一合法完成。support 用 `SnakeProof.checkClues` 与 `SnakeProof.inspectSnake` 同时核对线索和蛇形，确认前提与结论阶段都仍有合法 `[S]` 完成盘面。

## 已执行检查

以下命令均按仓库约定运行：

```bash
node --check hint-tool/proof_rules.js
node --check hint-tool/proof_no_mine_neighbor_view.js
node --check hint-tool/pattern_cases/s5-12508-r6.js
node --check hint-tool/pattern_cases/s5-12508-r6-promoted.js
node --check hint-tool/pattern_cases/s5-12508-r6-support.js
```

全部通过。

```bash
node -e "const S=require('./hint-tool/pattern_cases/s5-12508-r6-support.js'); console.log(JSON.stringify(S.checkLocalRules(),null,2));"
```

通过。`[S]` 本地 `capacityCandidates` 与 `next` 上游均给出 target 6、neighbors `[1,5,7,11]` 的 `domino-no-partner-safe`；普通 `[S]`、`[D]` 上下文的 legacy 无雷邻接受；移除安全邻 1 后独立 checker 和生成器都拒绝；伪造 `domino-shared-partner-safe` 被拒绝；关闭 S/D 被拒绝；N/X 下原始 legacy 无雷邻仍被原 reader guard 拒绝。v2 公共 atom 的混合状态核对由父接线实现和测试。

```bash
node -e "const S=require('./hint-tool/pattern_cases/s5-12508-r6-support.js'); console.log(S.checkV1DView());"
```

通过。v1 `[D]` 证书经公共重放后由 View 完整核对并输出一张 `A为空` 卡，正文保留雷搭档说法。

```bash
node hint-tool/pattern_cases/s5-12508-r6-support.js
```

通过。正式输出为：本地规则 `originalTarget: 6`、`dOnlyRejected: true`、`removedRejected: true`、`legacyNxRejected: true`；v1 `[D]` 为 1 张 `A为空`；推广合法蛇检查为 `afterClueSnake: true`、`afterGoalSnake: true`；原盘生产算子为 `['bool.domino-no-partner-safe']`、1 张 `A为空`；推广生产算子为 `['clue-unit','bool.domino-no-partner-safe']`、2 张卡，依次为 `B为空`、`A为空`。两例均经真实无 options `P.proveHint`、公共重放和 View 完整核对。

## 生产接线状态

父已在共享层接入 Composition 独立 `bool.domino-no-partner-safe`（只读状态并记录目标与四邻 `reads`，不经过普通线索 checker）和 Operators 的 D/S 共享无雷邻包装。正式标准两例已经通过：

```bash
node hint-tool/check_pattern.js s5-12508-r6 s5-12508-r6-promoted
```

原盘与推广盘均真实经无 options `P.proveHint` 找到完整证书并通过公共重放；移除关键安全邻的原盘与推广反例均命中末步并拒绝，推广前置 `clue-unit` 仍成立。support、样例和 View 中没有内存 patch 或强迫 public 搜索的代码；正式 `find` 只调用无 options 的 `P.proveHint`。

父已将共享 Render/Audit/页面接入 `HintProofNoMineNeighborView.render(proof, trace)`，按实际步骤生成图卡；当前生产链与共享展示已接通。

## 当前限制

- 本 View 当前只独立解释 `clue-unit` 与 `bool.snake-degree-safe` 两类前置步骤。N/X/L 或其他公开 reader 即使已经过自身校验得到安全 fact，只要本 View 尚未提供对应前置图卡解释，就会保守拒绝整链，不静默跳过或把未解释的前置步骤算作可读。
- 后续若要让这些 reader 的事实直接接在本 View 前面成卡，需要先为对应前置步骤补朴实图卡解释。
