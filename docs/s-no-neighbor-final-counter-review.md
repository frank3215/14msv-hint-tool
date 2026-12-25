# [S] 无正交雷邻最终接入反审核

审核对象为当前开发树中的三处接入：

- `hint-tool/proof_composition.js` 的 `bool.domino-no-partner-safe`；
- `hint-tool/proof_operators.js` 的 D/S 容量候选包装；
- `hint-tool/proof_rules.js` 的 D/S 生成与校验守卫。

结论：**没有发现具体正确性问题。** 当前实现只让 `[S]` 共用 `[D]` 的必要性质“每颗雷至少有一个正交雷邻”，没有把 `[D]` 的唯一搭档或其余专属定理借给 `[S]`；v2 checker 完整复核所需盘面前提，读取记录也能接上先前推导出的空格。

## 数学与参与范围

`[D]` 中每颗雷恰有一个正交雷邻，`[S]` 中每颗雷有一个或两个正交雷邻，所以两者都满足同一必要性质：每颗雷至少有一个正交雷邻。因而，当一个未知格的全部盘内正交邻格都已确定为空时，该格不可能是雷，只能为空。这个结论只使用 `[D]`/`[S]` 开关、目标状态和四邻状态，不读取数字线索、总雷数或其他规则。

## 分模块核对

### 1. v2 atom 的前提和读取链完整

`hint-tool/proof_composition.js:291` 至 `305` 的 `bool.domino-no-partner-safe`：

- 要求 `ctx.domino || ctx.snake`，并检查 `ctx.N`、状态数组长度和目标格有效；
- 按 `N` 与行优先编号直接重建目标格的四个盘内正交邻格，不依赖 `ctx.adj`，也不接受对角邻格；
- 要求目标在步骤前仍为未知，且重建出的全部正交邻格均为已知安全；
- 要求步骤声明恰好等于重建出的四邻集合，只有一个“目标为空”的布尔结论，没有前提引证、没有子证明；
- checker 只取 `[D]`/`[S]` 约束和当前 `s.st`，没有读取线索表、总雷数或 `ctx.adj`。

它返回的 `reads` 是目标格的未知状态和全部正交邻格的当前安全状态。`hint-tool/proof_certificate.js:497` 至 `507` 的依赖追踪会沿 `reads` 中所有非未知格回溯，因此某个邻格若由前一步推出为空，前一步不会从目标依赖链中丢失，也不会被 `pruneDirect` 剪掉。v2 证书本身会逐步提交并更新 `s.st`，所以后续该 atom 可以消费先前步骤已经写定的空格；它不需要把这些格伪装成引用前提。

只读探针对以下篡改均得到拒绝：

- 关闭 D/S；
- 把任一正交邻格改回未知或改成雷；
- 删除、增加或改写声明的四邻清单；
- 附加引用前提；
- 把结论改成雷；
- 让目标在步骤前已非未知。

同一探针确认：把 `ctx.adj` 改成空数组不改变该 atom 的接受和重算结果，因为其几何完全由 `N` 和目标格重建。

### 2. D/S 包装没有扩散 D 专属规则

`hint-tool/proof_rules.js:2368` 至 `2381` 只放宽 `dominoCapacitySteps` 的总入口。函数先统一生成 `domino-no-partner-safe`；随后立即执行 `if (!ctx.domino) return`。因此在仅有 `ctx.snake` 时，不会进入 `domino-shared-partner-safe` 以及其后的任何 D 专属生成段。`hint-tool/proof_rules.js:2688` 至 `2697` 的 `dominoCapacity` 同样只在 D/S 任一启用时调用该生成器；`next` 因此能为 `[S]` 返回基础无雷邻步骤。

D 的其余上层入口仍单独受 `ctx.domino` 限制，例如 `dominoClosure`（`1720` 行）、`dominoPartnerExclusionRecipes` 的接入（`proof_operators.js:1790` 行）、`dominoClueCap`（`2701` 行）和 `dominoPartnerCap`（`2713` 行）。只构造 `ctx.snake=true, ctx.domino=false` 且存在未配对已知雷与未知邻格的盘面时，容量候选只有 `domino-no-partner-safe`，`next` 不产生 `domino-partner-mine`、`domino-partner-safe` 或其他 D 专属步骤；伪造这些 D 旧步骤也会被规则 checker 拒绝。若证书显式同时启用 D 和 S，则 D 规则成立是同时声明 D 结果，并非从 S 偷渡唯一搭档。

`hint-tool/proof_operators.js:2693` 至 `2715` 的包装仍由旧 `Rules.createLocalRules(ctx).capacityCandidates` 产出候选，再把 `domino-no-partner-safe` 包装成 v2 atom。虽然包装器后两个 `else if` 分支自身没有重复写 `ctx.domino`，上游 `dominoCapacitySteps` 的提前返回保证 S-only 根本得不到这两类候选；实际行为与注释一致。生成的 `args` 原样保留 `type`、`target` 和排序后的 `neighbors`，结论固定为目标安全，分配的新事实编号不与当前作用域重号。

### 3. 旧规则守卫与 N/X 边界

`hint-tool/proof_rules.js:3279` 至 `3303` 的旧 derive 校验组只对 `domino-no-partner-safe` 接受 `ctx.domino || ctx.snake`，同组其他 D 规则仍严格要求 `ctx.domino`；其他 D 分支的 `ctx.domino` 守卫也没有放宽。

N/X 的旧数字线索守卫仍位于 `hint-tool/proof_rules.js:3155` 至 `3158`，并在进入上述 D/S 校验组之前执行。因此 `[N]` 或 `[X]` 上下文中的旧式 `domino-no-partner-safe` 仍按原样被拒绝，不受本次 D/S 放行影响。

新 v2 atom 是独立的状态算子，不经过旧的数字线索 reader。若证书同时启用 `snake` 与 N/X 标志，当目标四邻都已由经检步骤写为安全时，该 atom 仍可仅凭 S 约束和当前盘面状态接受；它并未读取 N/X 的数字线索。这是状态算子的有效使用，不是旧 guard 被穿透。

### 4. 实际读取链复核

标准推广例 `s5-12508-r6-promoted` 中，第一步先推出格 7 为空，第二步目标格 12 的四个正交邻格 `[7,11,13,17]` 才全为空。公共重放的末步 `reads` 实际记录了目标和这四个邻格，且 `directGoalSteps` 保留了 `clue-unit → bool.domino-no-partner-safe` 两步，没有只留下末步。这直接验证了“先前空格由当前盘面状态被消费，并由 reads 保留依赖”的生产路径。

## 验证记录

- `node hint-tool/check_pattern.js s5-12508-r6 s5-12508-r6-promoted`：两例通过；推广例依赖链为 `clue-unit → bool.domino-no-partner-safe`，移除末步关键安全邻格后拒绝。
- `node hint-tool/pattern_cases/s5-12508-r6-support.js`：通过；覆盖 D 专属规则在 S 下拒绝、关闭 D/S 拒绝、旧 N/X guard 拒绝、v1 D 图卡和 v2 混合读取链。
- 只读内存探针：确认 atom 的 `reads` 内容、先前空白格的依赖保留、`ctx.adj` 不参与新 atom 判定、S-only `next` 不借用 D 唯一搭档，以及目标状态、邻格、前提和结论篡改均被拒绝。
- `git diff --check`：三处目标改动无空白或补丁格式问题。

未修改任何生产 JS、pattern case 或共享文件；本次只新增本审查文档。
