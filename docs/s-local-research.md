# S 局部直接推理原型

**当前接入状态：** 已进入默认 `proveHint`、公共 v2 校验和 proofwriter；原例、关键条件变化的推广例及默认图卡已通过父代理验收。下文的 custom registry 验收保留为独立数学测试。


本次只新增 `hint-tool/proof_snake_local.js`、`hint-tool/pattern_cases/s-local-*` 和本文。Engine/IHS 的 S 核心由父代理接入；这里交付两个无分支 v2 局部算子及可重放样例，供后续注册到共享证明入口。

## 两个通用命题

`bool.snake-degree-safe` 的前提是启用了 `[S]`，某格已知为雷，且它恰有两个已知正交雷邻。它其余还未定的正交邻格全为空。格的位置、盘面大小、两个雷邻的方向和未定邻格数量均可变化。两个已知雷邻恰好填满蛇格最多能有的两个雷邻，这是数学前提，不是搜索预算。

`bool.snake-only-partner` 的前提是启用了 `[S]`，某格已知为雷，它没有已知正交雷邻，正交邻格中只剩一个未定格。这个未定格是雷。该格之外的正交邻格都已经为空，而蛇上的每颗雷至少要有一个正交雷邻，所以剩下的格必须是雷。

只看正交邻格，斜角相邻不影响这两个命题。已知雷和已知空均来自当前已校验状态，可以是原旗、数字格、`?`，也可以是前一步已经推出的雷或空。算子不限制已知格的来源，不把未知格提前当空，也不读取 `ctx.total`。

## 生产模块

文件是 UMD 模块，CommonJS 只依赖 `engine.js` 和 `snake_proof.js`，浏览器导出 `HintProofSnakeLocal`。

- `operators` 包含两个 `{check, generate}` 记录，`extension` 可以直接传给 `Composition.createRegistry`。
- 两个步骤均使用 `kind: 'operator'`、`args: {mine}`、空 `premises` 和空 `children`，结论全是 `bool`。degree 算子发布该雷所有未定正交邻格为空，only-partner 发布唯一候选为雷。
- generator 调用已有 `SnakeProof.findDirectSteps` 提案。传入的线索数组恒为空，所以不会生成 `snake-clue-fill`。普通数字由已有普通计数步骤处理。
- 数学 checker 使用 `Engine.orthNeighbors` 独立重算前提，再核对实际 claims。它要求 `ctx.snake === true`、v2 当前状态和恰好满足各自条件的雷邻、未定邻格，不依赖 generator 提供的邻域或结论。
- 不调用 `SnakeProof.verifyStep` 或事后的完整 `inspectSnake`。局部盘面中，另一面未配对的旗还可能通过未定格接上雷蛇；不能因为它目前没有已知雷邻就拒绝当前局部结论。
- `explain(info, api)` 使用注入的公共图卡 API 引用格子和格组，生产模块没有 UI 依赖。标题直接写“全为空”或“是雷”，正文只讲雷、空和正交邻格。

### 搜索预算

现有局部提案入口先扫描一次当前盘面。每次 generator 最多检查 256 个提案，候选优先包含目标，再按雷格编号排序。support 中的 `Cases.generateProof` 使用 `work=12000`、`checks=1200`、`maxStates=16`、`ms=3000`、`maxDepth=0` 和 `avoidRefutation=true`。

这些预算只限制发现过程。数学 checker 不限制盘面大小、雷格编号、朝向或已定格数量，不把搜索停止当成结论。

## 原例与实际推广链

| 样例 | rows | 授权线索 | 目标 | 生产目标依赖链 |
| --- | --- | --- | --- | --- |
| `s-local-degree-original` | `['?F?','FF.','?.?']` | 无 | 5 为空 | `bool.snake-degree-safe` |
| `s-local-degree-promoted` | `['3F?','.F.','?.?']` | 只有 `clue 0=3` | 5 为空 | `clue-unit → bool.snake-degree-safe` |
| `s-local-partner-original` | `['F.','??']` | 无 | 1 是雷 | `bool.snake-only-partner` |
| `s-local-partner-promoted` | `['F.?','.??','0??']` | 只有 `clue 6=0` | 1 是雷 | `clue-unit → bool.snake-only-partner` |

所有格号都是行优先、0-based。样例不传入证书、步骤模板、指定 source 或手选组合；同一个 custom runtime 调用生产 `Cases.generateProof`，随后由公共 `replayNode` 重放其返回节点。

degree 推广例中，0 格的线索 3 已经看到 1、4 两颗雷，剩下的 3 格必须是雷。随后 4 格的两个已知正交雷邻是 1、3，因此 5、7 全为空。实际 S 步骤的 `reads` 含 `{cell:3,val:1}`，公共目标依赖链保留了先推出 3 的普通步骤。

only-partner 推广例中，6 格的线索 0 先推出 3 格为空。0 格的正交邻格只有 1、3，3 已为空，所以 1 是雷。实际 S 步骤的 `reads` 含 `{cell:3,val:0}`，普通步骤也保留在目标依赖链中。这一步原本不能在初始状态执行，因为 1、3 都还未定。

两条推广链各自删除唯一授权线索后，原证书在公共重放中被拒绝，同一生产搜索也不能完成目标。不能只把线索摆进盘面而不让它参与证明。

## 校验与定位结果

在 `14msv-hint-tool-proof-scan` 工作树运行一条专项命令。

```bash
node hint-tool/pattern_cases/s-local-support.js
```

结果如下。

```text
PASS s-local-degree-original · bool.snake-degree-safe · 蓝区全为空
PASS s-local-degree-promoted · clue-unit → bool.snake-degree-safe · 蓝区全为空
PASS s-local-partner-original · bool.snake-only-partner · 绿框 A是雷
PASS s-local-partner-promoted · clue-unit → bool.snake-only-partner · 绿框 A是雷
PASS S 局部拒绝检查、partial degree 0、UMD 与边界
```

同一命令还检查撤掉蛇规则、撤掉关键已知雷、缺少推广中的已推导邻格、错误或缺失 claims、额外 claims、错误雷格和伪造显式前提均被拒绝。删除前提时，待测步骤以前仍适用的普通步骤会先独立检查。棋盘 `N=1` 不能产生这两个关系，已有三个雷邻不满足 degree 的“恰两个”前提，v1 状态也不接受。

补充 partial 样例为 `['F..','??.','..F']`，目标 1 是雷。0 格旁边的 3 格为空，因此 1 必须是雷；8 格的旗暂时没有已知雷邻，但 5、7 还未定。现有 `SnakeProof.verifyStep` 会因为后者的 degree 0 返回 `produces-bad-degree`，新 checker 正确接受局部关系，生产搜索与公共重放都通过。测试还给 `ctx.total` 设置读取即失败的代理，两个新算子的 checker 和 generator 均通过。

图卡由实际重放步骤的 `before` 和结论交给 `View.createProofWriter`，没有提前显示最终事实。原型文案例如“按 [S]，每颗雷最多只能有两个正交雷邻。某格是雷，这两格是它的两个正交雷邻，所以其余未定邻格全为空”，实际格名与色区由 writer 产生。

## 父代理接入边界

独立原型首先用 custom registry 和公共 `replayNode` 验收数学关系。随后默认 `Composition.registry` 已注册这两个算子，`Certificate.verifyProof` 已保留 `snake` 上下文；默认证明、公共校验和图卡均由 `test_remaining_rule_proof.js` 验收。

定位已完成，两条关系均可由纯局部 checker 验证，生产 Cases 能自动接上普通步骤，无需增加普通线索算子或修改多米诺。父代理后续只需注册扩展、保留 `snake` 校验上下文并接图卡解释入口。本次没有修改共享文件。
