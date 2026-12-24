# `[S]` 蛇形变体独立 CNF 核心

本文记录并行 sidecar `hint-tool/snake_core.js` 的语义、接口和验证。该文件只服务后续父代理接入 engine、IHS 与证明栈，不改共享入口，也不新增人类证明卡或隐藏枚举算子。

## 1. 规则与复用边界

`[S]` 的雷必须组成一条四邻连通的简单路径。每一颗雷有 1 或 2 个正交雷邻，其中恰有两颗雷只有 1 个正交雷邻，这两颗是路径端点。斜角相邻不计入正交雷邻。

sidecar 直接加载 `hint-tool/snake_proof.js`：

- `check(board, N, total = null)` 把完整雷面转成 0/1 状态后调用现有 `inspectSnake`，不再另写完整检查器。
- CNF 的正交邻域直接调用现有 `SnakeProof.orthNeighbors(N, v)`。
- 四邻连通编码不复制到 sidecar，由父代理从 `engine.js` 现有 `addConnected8` 的分层可达性骨架提供 `addConnected4(cls, N, newVar)`。

## 2. 完整盘面检查

| API | 输入 | 结果 |
| --- | --- | --- |
| `check(board, N, total = null)` | `board` 是长度 `N*N` 的数组或 typed array，每格为 `false/0`（空）或 `true/1`（雷）；`N` 是正整数且 `N*N` 为安全整数；`total` 为 `null`、`undefined` 或 `0..N*N` 的整数 | 原样返回 `inspectSnake` 的检查结果 |

`total` 缺省时不附加端点颜色条件。只有证据明确给出总雷数时，调用方才传入 `total`，由 `inspectSnake` 检查总雷数及端点颜色。合法连通路径的黑白格交替已经蕴含端点颜色与真实雷数奇偶的关系，所以 CNF 编码不暗含题面总雷数，也不另加颜色奇偶子句。

边界 `N=1` 没有任何正交邻，不能形成满足条件的蛇。角落和边缘只使用盘内正交邻格，盘外位置不会产生变量或重复文字。

## 3. 局部 CNF

变量沿用 `engine.js` 约定：格 `v` 的变量为 `x_v = v+1`，变量为真表示该格是雷，为假表示为空。函数签名为：

```js
addLocalClauses(cls, N, newVar, addEqualsKCard)
```

所有辅助变量都通过注入的 `newVar` 分配，并且要求返回 `1..Number.MAX_SAFE_INTEGER` 内的整数。函数会检查 `cls`、`N`、`newVar` 与 `addEqualsKCard`，静态参数无效时不会先写入子句。

对每个格 `v`，`neighbors` 是它的盘内正交邻格：

1. 每颗雷至少有一个正交雷邻，加入 `[-x_v, ...neighbors]`。
2. 每颗雷至多有两个正交雷邻。对邻格中的每一组三格 `a,b,c`，加入 `[-x_v, -x_a, -x_b, -x_c]`。条件前件是 `v` 为雷，因此安全的格不会被远处三个雷误伤。
3. 为每格分配一个端点辅助变量 `e_v`，使 `e_v` 当且仅当“`v` 是雷且恰有一个正交雷邻”：
   - `e_v -> x_v`，即 `[-e_v, x_v]`。
   - `e_v` 要求至少一个雷邻：`[-e_v, ...neighbors]`。
   - `e_v` 要求至多一个雷邻：每对邻格 `a,b` 加入 `[-e_v, -x_a, -x_b]`。
   - 反向：对每个邻格 `u`，若 `v` 与 `u` 都是雷且其他邻格都为空，则 `e_v` 必须为真，加入 `[-x_v, -x_u, ...其他邻格, e_v]`。其中“其他邻格”是正文字，表示其余邻格为空。
4. 用注入的 `addEqualsKCard(cls, endpoints, 2, newVar)` 要求所有 `e_v` 中恰好两个为真。

`N=1` 时邻格为空，第一条成为 `[-x_v]`，端点的“至少一个雷邻”成为 `[-e_v]`，再结合恰两个端点，整组子句不可满足。

## 4. 完整 CNF 只增加四邻连通

完整入口的签名为：

```js
addClauses(cls, N, newVar, addEqualsKCard, addConnected4)
```

它先调用 `addLocalClauses`，再以相同变量分配器调用注入的 `addConnected4(cls, N, newVar)`。注释和测试会把它明确标成注入的 helper；本 sidecar 没有复制 `engine.js` 的连通编码，也没有宣称 engine 已接通。

局部度数与“恰两个端点”仍不足以表达蛇。两种现象必须区分：

- 两条互不相连的短蛇各有自己的两个端点，合起来有四个端点，局部编码的“恰两个端点”会拒绝它。这不能说明其余断开形状都已排除。
- 一条短路径加一个独立环只有短路径的两个端点；路径内部和环上每颗雷的正交雷邻数都为 1 或 2。它会通过局部度数、端点等价和“恰两个端点”的全部局部子句，但整体并不连通。必须再调用四邻连通编码才会被拒绝。

因此文档、测试与引擎检查都把四邻连通视为独立且不可缺少的条件。环本身有零个端点，由“恰有两个端点”拒绝；分叉或蛇身正交贴回自己会产生度数为 3 或 4 的雷，由“每颗雷的正交雷邻数只能是 1 或 2”拒绝。

## 5. 验证

专项测试：

```bash
node hint-tool/test_snake_core.js
```

测试覆盖：

- UMD 在 CommonJS 和浏览器全局下都能加载 `snake_proof.js` 并导出 `HintSnakeCore`。
- 合法短蛇、对角接触、奇偶两种长度的路径，以及 `total` 缺省、正确和错误的情况。
- 正交贴到自己、分叉、独立环、两条断开小蛇。
- “短路径加独立环”通过局部 CNF、被 `inspectSnake` 判为不连通、并被注入的四邻连通编码拒绝。
- `N=3` 全部 512 个盘面的局部 CNF 与 `inspectSnake` 连通检查之前的判断一致。
- `N=1` 边界，以及 `N=2` 全部 16 个盘面上，局部编码加测试内独立小型 `addConnected4` 与 `check` 完全一致；该 `addConnected4` 只属于测试，不代表 engine 已完成接入。
- `addClauses` 的调用顺序、变量分配范围、授权总雷数由外部普通约束加入，以及参数拒绝路径。

## 6. 待父代理接入

父代理仍需在共享代码中完成：

1. 基于现有 `addConnected8` 的分层可达性方式提供 `addConnected4`，传给 `snake_core.addClauses`。
2. 在 `engine.js` 接入 `snake` 约束候选、编码、`checkConstraint` 与 `ruleFlags`，并保证只在证据授权时加入普通总雷数约束。
3. 按 `docs/remaining-rules-plan.md` 接入 IHS、`proof_search`、统一校验器、网页传参与回归样例。

本次只新增 `hint-tool/snake_core.js`、`hint-tool/test_snake_core.js` 和本文，没有修改共享文件。
