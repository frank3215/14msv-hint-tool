# conn-gate-quota 通用性与可组合性问题记录

日期：2026-12-24

分支：`feat/conn-gate-quota`

## 1. 结论摘要

本文记录反例驱动循环中发现的通用性、可组合性问题，以及后续扩展结果。

第一轮时，`conn-gate-quota` 只覆盖：

- 一个单格公共核 `C = {goal}`；
- 一条配额线索；
- 每个 gate 都包含目标格；
- gate 的残组两两不交；
- 所有残组都位于同一条配额线索的未知邻格中。

经过四轮“反例 subagent → 实现 subagent → 独立复跑”后，当前已扩展支持：

- 多条配额线索与联合容量；
- 多格公共核 `C`；
- 初始即饱和的线索 pin，用于把 `C \\ {goal}` 钉空；
- 只有一颗已知旗时的 clue 见证；
- 零已知旗时的 clue-clue 双线索锚点见证；
- 配额线索 U 重叠时的保守联合容量；
- 旧单配额 schema 与新 general schema 并存；
- finder 产物在返回前经过同一公共校验器强复核；
- 渲染层对缺失计数自报字段的重算兜底。

第五轮独立反例搜索未找到新的可入库红例；其覆盖包括 148,784 个 4×4 揭示画像盘、1,026,739 个目标、38,496 个产物、1,440 个演化链盘和 20,000 组容量对拍，Cert 失败数为 0。

仍未解决的是架构级扩展：命题级 count 复用、部分共享/嵌套 gate、gate 串联、以及把 `[R]/[T]` 等非饱和线索性质直接作为 pin/容量来源。这些不是已接受的伪证书，而是当前 schema/搜索器尚不表达的能力。

注意：某些复杂盘面可能仍能被 `proveHint` 的嵌套反证或其他算子证明。这只能说明“整盘可证”，不能说明 `conn-gate-quota` 已具备相应的通用生成能力。

## 2. 已支持的结构

当前实现已验证支持：

| 能力 | 状态 | 说明 |
| --- | --- | --- |
| 单格公共核 | 支持 | `core = [goal]` |
| 单条配额线索 | 支持 | 使用该线索当前未知邻格和剩余雷数 |
| 不同大小的不交残组 | 支持 | 残组可以是 1 格或多格 |
| `k > cap` 的容量缺口 | 支持 | 默认样例为 `k=4, cap=3` |
| `k=3, cap=2` | 支持 | 已有 pattern case 和渲染回归 |
| 已知雷见证 | 支持 | 两侧都是已知旗，删除 gate 后断开 |
| clue 容量见证 | 支持 | 一侧是候选区，由线索容量证明雷可能落入候选区或 gate |
| 已知雷/clue 见证混合 | 支持 | 默认盘前三个 gate 为 clue 见证，第四个为 known 见证 |
| 更大棋盘上的小规模 motif | 支持 | 普通线索最多 8 邻，掩码枚举有界 |
| 前序单格结论 | 可组合 | 前序算子把格值写入 `st` 后，finder 会基于新状态重算 |

核心不等式为：

```text
k ≤ k·x + cap
```

其中：

- `k`：gate 数量；
- `x ∈ {0,1}`：单格公共核是否为雷；
- `cap`：所有不交残组所在配额区域最多能提供的雷数。

当 `k > cap` 时，必有 `x = 1`。

## 3. 第一轮反例测试

新增测试文件：

```text
hint-tool/test_conn_gate_generalization.js
```

该文件包含独立于 `proof_rules/search` 的 `[C]` 模型求解器，先用穷举/剪枝验证盘面合法且目标在所有合法模型中为雷，再断言通用化 finder 应生成可校验证书。

红测命令：

```bash
node hint-tool/test_conn_gate_generalization.js
```

在第一轮通用化实现前，两个缺口均为预期失败。

### T1：跨两条配额线索的混合残组扇形

- 棋盘：`9×9`
- 目标：`cell 43 = (4,7)`
- 配额线索：
  - `Q1 = cell 38 = (4,2) = 1`
  - `Q2 = cell 41 = (4,5) = 1`
- 已知旗：
  - `A = cell 13 = (1,4)`
  - `B = cell 67 = (7,4)`
- 三个 gate 分别为：

```text
G_i = { t, a_i, b_i }
```

其中：

- `a_i` 属于 `Q1` 的未知邻格；
- `b_i` 属于 `Q2` 的未知邻格；
- 每个 gate 都是删除后切断 `A/B` 的分隔组；
- 单独的 `{t}`、`{t,a_i}`、`{t,b_i}`、`{a_i,b_i}` 都不是合格切口。

联合容量为：

```text
cap1 + cap2 = 1 + 1 = 2
```

但 gate 数为 `3`，所以目标 `t` 必雷。

当前缺口：

- finder 只遍历单条 `quotaClue`；
- 每个残组必须全部属于该线索的 `U`；
- `rule.quotas` 多线索 schema 尚不存在。

独立 oracle 验证：

- 所有合法 `[C]` 模型中目标均为雷；
- 目标为空的模型数为 0；
- 去掉 `[C]` 后存在大量目标为空模型，说明连通条件是关键。

### T2：多格公共核先计 `C ≥ 1`，再钉住其余核格

在 T1 结构上扩展：

- 公共核变为 `C = {t, u}`；
- `u = cell 7 = (0,7)`；
- 每个 gate 都包含 `C`；
- 增加角线索 `S = cell 8 = (0,8) = 1`；
- `S` 已有相邻旗 `cell 16 = (1,7)`，因此饱和线索可直接推出 `u` 安全。

推理链应为：

1. 三个 gate 与联合容量 2 推出 `C` 中至少一雷；
2. 饱和线索推出 `u` 为空；
3. 因而 `t` 必雷。

当前缺口：

- validator 明确要求 `core.length === 1`；
- finder 硬编码 `core: [goal.cell]`；
- 当前规则不能先发布“多格核至少一雷”的中间计数，再结合其他性质缩小到目标。

## 4. 可组合性现状

### 4.1 已经支持：状态级串联

`conn-gate-quota` 位于共享 tactic 表中。搜索循环会：

1. 运行局部规则到不动点；
2. 把已确定的雷/空写入 `st`；
3. 再调用 `connGateQuota`；
4. finder 用最新 `st` 重算线索邻格、已知雷和连通分量。

因此，若前序规则已经确定某些格为雷或安全，本算子可以使用这些结果。

相关入口：

```text
hint-tool/proof_search.js
  tactics['connGateQuota']
  tryDirectProof(...)
  tryCombinedProof(...)

hint-tool/proof_certificate.js
  applyAssignments(...)
```

### 4.2 尚未支持：命题级复用

当前规则是自包含 derive，只输出最终目标格，没有发布以下可复用命题：

```text
count(G_i, min, 1)
count(C, min, q)
```

因此其他计数算子不能直接引用“某个窄口至少一雷”或“某个公共核至少一雷”。它们只能看到最终被赋值的格子。

这意味着当前组合方式是：

```text
前序算子 → 更新棋盘格值 → conn-gate-quota → 最终目标
```

还不是：

```text
conn-gate-quota → count 命题 → count-combination / implication cover → 其他结论
```

### 4.3 抽象性质消费限制

finder 当前接收的是具体 `st`，不会读取尚未落成格值的抽象计数事实。例如“某区域至少有两雷”若还没有确定任何具体格，当前 gate finder 不能直接使用。

要支持这种组合，需要把 gate 下界注册为统一的 count proposition，而不是只返回一个终端 derive。

## 5. 泛化设计方向

### 5.1 多配额线索

将单一：

```js
quota: { cell, value }
```

扩展为：

```js
quotas: [
  { cell: 38, value: 1, cap: 1 },
  { cell: 41, value: 1, cap: 1 }
]
```

残组可以跨线索，但容量必须保守计算：

- 若各配额区的残组互不相交，容量可相加；
- 若线索邻格重叠，不能直接相加各 clue 的 `value - known`；
- 应对重叠区域使用并集容量或带权 incidence，避免重复计算同一颗雷。

验证器必须独立重放每个线索的当前 `U/m/cap`，不能信任 finder 提供的总容量。

### 5.2 多格公共核

把：

```text
k ≤ k·x + cap
```

推广为：

```text
k ≤ k·m(C) + cap
```

其中 `m(C)` 是公共核中的雷数。

当 `k > cap` 时：

```text
m(C) ≥ ceil((k - cap) / k)
```

由于 `m(C)` 是整数，通常可先得到：

```text
count(C, min, 1)
```

若另有中间性质确定 `C \ {goal}` 全空，则定位目标。

T2 就是这个模式：

```text
gate family → count(C, min, 1)
saturated clue → u safe
→ goal mine
```

### 5.3 部分共享与嵌套通道

当 gate 不只是“同一目标 + 不交残组”，而是存在部分共享格时，简单打包会漏。

可选方案：

1. 带权 incidence 计数：每个共享格按它出现在多少 gate 中计权；
2. 先运行原子 cut 算子固定共享格为雷/空；
3. 再把剩余结构降成当前的不交残组星形；
4. 对嵌套通道分层建立 gate，逐层输出 count bound。

### 5.4 与统一证明组合器打通

更彻底的结构是拆成：

```text
count.conn-gate
  → count(G_i, min, 1)

count.source / count.sum / count.remainder
  → 配额区容量

bool.count-combination
  → 公共核下界

其他 implication / cover 算子
  → 缩小公共核或定位目标
```

这样 `conn-gate-quota` 就从一个终端规则变成可被其他算子引用的证明原子。

## 6. 反例循环与当前测试

新增的反例轮次测试：

```bash
node hint-tool/test_conn_gate_quota.js
node hint-tool/test_conn_gate_generalization.js
node hint-tool/test_conn_gate_generalization_round2.js
node hint-tool/test_conn_gate_generalization_round3.js
node hint-tool/test_conn_gate_generalization_round4.js
node hint-tool/check_pattern.js conn-gate-quota
node hint-tool/check_pattern.js conn-gate-three-shared-core
```

各轮结果：

| 轮次 | 红例 | 修复/扩展 | 当前状态 |
| --- | --- | --- | --- |
| Round 1 | T1 跨双配额；T2 多格核 + pin | `quotas`、联合容量、多格 core、饱和线索 pin | 通过 |
| Round 2 | 单已知旗无法走 clue 见证；文本缺桥接句 | 区分 known/clue 见证门槛，补渲染桥接 | 通过 |
| Round 3 | 零已知旗、两侧 clue 强迫区域 | 新增 `clue-clue` 见证与校验 | 通过 |
| Round 4 | 旧路径 cap=0/弱 witness 可能产出不可重放步骤；缺字段渲染 undefined | 对齐 cap>=1 与强复核；渲染按状态重算计数 | 通过 |
| Round 5 | 未发现新的可入库红例 | 加固 `jointQuotaCapacity` 对未覆盖格的平凡上界 | 收敛 |

Round 5 的覆盖证据：

- 148,784 个 `4×4` 揭示画像盘；
- 1,026,739 个强制目标检查；
- 38,496 个 finder 产物，Cert 失败 0；
- 1,440 个演化链盘、393 个演化态 gate；
- 20,000 组联合容量随机对拍；
- 容量函数与独立 0/1 穷举在覆盖不变量下 0 低估、0 不一致。

Round 4 后，`findConnGateQuotaStep` 在配额家族不成立时可能回退返回已有的 `clue-cut` 步骤；这不是 `conn-gate-quota` 类型，但所有返回步骤都必须通过同一公共校验器。该回退解决了“finder 返回不可重放步骤”的契约问题，后续若要求该函数严格只返回 quota 类型，需要另设入口或调整 round4 测试契约。

## 7. 不应误判为已解决的事项

以下情况不能因为 `proveHint` 最终有证明就标记为本算子已支持：

- `proveHint` 走嵌套反证；
- 其他 path/case 算子证明了同一目标；
- 测试只验证最终目标，没有验证 `conn-gate-quota` 证书形态；
- 文案能描述一般公式，但 finder 不能自动发现；
- 验证器能接受手工构造的一般证书，但搜索器不会生成。

验收泛化时必须同时满足：

1. 独立 oracle 确认盘面合法且目标强制；
2. `Rules.findConnGateQuotaStep` 能返回对应规则；
3. `Cert.verifyProof` 通过；
4. 文案不出现错误的固定数量；
5. 既有默认盘和三通道测试不回归。
