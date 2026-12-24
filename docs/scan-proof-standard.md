# 证明扫描审核标准与接口

本文件定义 `hint-tool/scan_proof_audit.js` 的单份证明审核口径。目标是在同一条提示的所有可用证明中，找出至少一份读者能直接核对、无需反证、分类讨论或列算式的候选。自动审核只能产生待人工审阅的候选，不能代替最终人工通过。

## 调用方式

```js
const { auditProof } = require('./hint-tool/scan_proof_audit');

const result = auditProof(input, proved);
```

- `input` 是传给 `P.proveHint(input, options)` 的实际输入，不包含真解。
- `result` 通常是一次 `P.proveHint` 的返回 `{ ok, proof, method, alternatives? }`。审核器只审核其中一个证明。
- 扫描器若要审核 `result.alternatives`，必须对默认 `result.proof` 和每一项 `{ method, proof }` 分别调用 `auditProof(input, item)`。每次调用无状态，不修改输入、证明、偏好或搜索器。
- 也接受直接传入证明对象或 `{ method, proof }`，便于 runner 遍历备选。

返回字段固定为：

```js
{
  reason,              // 具体、可执行的原因
  usedOperators,       // 实际目标依赖链上的算子/规则名
  unmet,               // 审核独立得到的未满足项，不读取 proof.selection.unmet 作结论
  assumptions,         // 实际遍历到的 v1/v2 假设、引理反设或分类假设
  needsHumanReview,    // 是否应写入单个 agent 人工任务
  verified,            // 公共回放与最小证据边界是否都通过
  classification,      // 固定七类之一
  flags,               // 机器可筛选的发现
  proofText,           // P.renderProofText(proof) 的文本；无效/无证明时为空串
}
```

`classification` 的取值及含义：

| classification | 含义 | needsHumanReview | verified |
| --- | --- | --- | --- |
| `no-proof` | 没有可审核证明 | `false` | `false` |
| `invalid-proof` | 公共校验失败、结果自相矛盾或越过最小证据边界 | `false` | `false` |
| `structural-refutation/cases` | 实际依赖含根反证、引理反证、分类分支，或正文内嵌条件反证 | `false` | 若通过回放和边界则为 `true` |
| `arithmetic` | 使用需连续加减、作差算式、联立或已被移除的无 focus 长传播 | `false` | 同上 |
| `implication/attention unmet` | 证书可为直接形式，但依赖条件蕴含中间结论或高观察负担结构 | `false` | 同上 |
| `unreviewed` | 规则未知、内部隐藏枚举、侧重网络、文本写出失败或不能可靠判读 | `true` | 形式校验通过时可为 `true` |
| `verified-simple-candidate` | 回放与边界通过，实际依赖仅含保守简单表且未检出反证/分类/算式 | `true` | `true` |

`verified` 只说明形式证据可回放且没有拿证据外线索，不表示人工审核通过。`needsHumanReview` 为 `true` 的两类都需要人工：`unreviewed` 要单个 agent 看正文，`verified-simple-candidate` 仍需最终人工审阅。

## runner 聚合口径

runner 应对同一条提示逐份审核默认证明和所有备选证明，并按下述语义聚合：

1. 任一份为 `verified-simple-candidate`：该提示“已找到可信简单直接证法候选，人工待审”，不能标为最终完成。
2. 没有候选但存在 `unreviewed`：该提示仍待人工判断，不能直接判成无简单证法。
3. 所有已返回证明都被明确归入拒绝类，且没有证明结果为 `no-proof`/`invalid-proof` 之外的可审项时，才把该提示记为缺口。
4. 人工审阅通过前，任何候选都不能记作“人工已通过”。

审核器不扩大 `evidence`、不继续搜索线索、不改偏好。它只判断收到的这一份证书。

## 实际依赖与最小证据

审核先调用公共 `P.verifyProof(proof)`，使用其 `checked.trace` 回放结果，再调用公共 `P.renderProofText(proof)` 取得正文。

对无分支的直接证明，沿用 `directGoalSteps(checked.trace, target)` 从目标和实际读写链反推依赖，避免无关备选步骤影响结论。随后递归遍历实际依赖中的：

- `trace.assumptions`，包括 v1 的反设、v2 根反证、引理反设与分类假设；
- `trace.steps`、步骤 `children` 与节点 `children`；
- `step.kind === 'lemma'`、`count-refutation`、`cases`、`refute`；
- 每个节点的 `imports` 及带作用域的引用，并补入产生被导入事实的实际步骤。

反证或分类证明没有单一目标写链，因此其全部分支都属于实际依赖，不能省略。

证据边界同时检查：

- `proof.clues` 的格与读数集合必须和当前 `input.evidence` 中的 `clue` 集合相等。漏用或额外引入线索都判定 `invalid-proof`。
- 盘面上已经翻开的其他数字格是已知安全格，可作为盘面事实；它们不能被当成未授权的数字线索读数。
- 证明若携带 `proof.total`，该值必须出现在当前 `evidence` 的 `total` 项中且相等；只传在输入顶层或盘面规则栏中的总数不算证据授权。
- `conn/outside/quad/triple/domino` 只有在当前 `evidence` 含同类项时才允许进入证明。
- `multi/liar/wall/cancellation/cross` 声明如何读取所选线索，必须和输入模式一致。IHS 将 `[N]`、`[X]` 附在 `kind: clue` 的元数据上，审核保留该授权及着色、十字范围，不要求人为补入独立规则候选；也接受原入口已有的独立解释项。数字仍只限当前最小证据，不因此授权其他线索或全盘约束。

## 反证、分类与正向措辞

以下信号判为 `structural-refutation/cases`：

- 根节点或任何实际依赖节点的模式、终端或假设为反证；
- 目标依赖含引理反设、`refute`、`cases`、`count-refutation` 或分支子证明；
- 实际算子为 `conn-gate-quota`。当前卡片先逐个说明窄口后有雷，再用“若公共核没有雷……这个分支马上矛盾”的条件反证收束，即使 `trace` 没有显式反证节点，`mode` 仍是 `direct`，也不能通过。

正文还检查正向措辞伪装的 refutation：若一个条件句（包括“先看它是否有雷”“令某格为空”等）在相邻语句中导出矛盾、冲突、不可能、找不到搭档、不连通、放不下或补不满，也判为条件反证。仅仅出现“若某格有雷，则某格一定也有雷”这类条件前提而没有矛盾收束时，不会仅凭“若”字判成反证；它可能按算子归入 `implication/attention unmet`。

## 算子分类口径

审核器维护保守表，未登记算子默认 `unreviewed`，不会因为校验通过就进入候选。

- 可作为候选的基础关系包括：直接数旗或线索占满、格组包含、两组共同区与独有区比较、容量极值、短容量交接、短的 [X]/[N] 单线索填格。实际还需正文不含算式、枚举措辞、条件反证或分类。
- `linear-bound`、加权计数、连续作差、`source-cover` 替换计算、三条以上符号计数的 `bool.count-combination`，以及显式出现相减、联立或算式的卡面，归入 `arithmetic`。
- 基础相邻作差本身是合格的简单范式。只有旧模板冗长算式造成拒绝时，标记 `gapCategory: presentation`，表示已有直接证书但图文需要简化；不将它统计为缺少数学性质，不因此开发新算子。检查的是呈现是否让人易读，不能仅凭“作差”“相减”两个词否定这一基础范式。
- 无 `focus` 的 `domino-local-network-fill` 是明确移除的长传播。当前公共校验器会先拒绝它并得到 `invalid-proof`；若历史或合成证书仍能通过公共回放，审核归入 `arithmetic`。有 `focus` 的同类网络仍标 `unreviewed`，交由单个 agent 阅读。
- `x-network`、`n-network-cancel`、`bool.one-mine-layouts`、`count.local-layout`、`clue-exclusive-counts` 等隐藏数值枚举算子归入 `unreviewed`，不永久拒绝，必须人工看短文是否已化为读者可核对的直接关系。
- 蕴含算子、把条件关系作为中间事实的依赖，以及 `[O]` 连通、四邻覆盖斜角、缺额覆盖、长路径等高观察负担结构，在不是反证时归入 `implication/attention unmet`。
- `proof.mode === 'direct'`、`proof.verified === true` 或 `proof.selection.unmet === []` 都不是放行条件。审核器独立计算 `unmet`；若证明自报的 `selection.unmet` 与独立结果不一致，会在 `flags` 记 `selection-unmet-mismatch`，但分类仍按实际依赖。

## 使用限度

这是一份扫描分流器，不是通用定理证明器或最终人工审核器。正文正则只能发现明确的“条件 → 矛盾/不可能”和分类/算式措辞，仍有漏读自然语言改写的可能；因此未覆盖算子一律 `unreviewed`。算子表和文本模式与当前证明渲染器版本绑定，渲染文案变化后应随对应样例复核，不能把 `verified-simple-candidate` 当成永久人工通过。单次调用也不做跨备选聚合或全盘线索补齐，跨备选存在性结论由 runner 依据上述聚合口径生成。
