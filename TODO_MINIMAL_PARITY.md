# TODO：补齐旧引擎与极简引擎的组合证明差距

**范围：** 以极简引擎已经成功、旧引擎完全失败或明显退化的最小证据样例为依据，给旧引擎列出可验证的改造项。本文只做差距记录和改法建议，尚未修改生产代码。

## 0. 冻结验收样例与硬约束

所有样例都使用极简引擎默认盘面，且**只使用** `firstHint.evidence` / `evidence` 中列出的线索和规则：

```js
const board = {
  N: 8,
  rows: [
    '2....2..',
    '........',
    '..5.....',
    '........',
    '........',
    '........',
    '........',
    '........',
  ],
  evidence: [
    { kind: 'clue', cell: 0, value: 2 },
    { kind: 'clue', cell: 18, value: 5 },
    { kind: 'triple' },
  ],
};
```

必须遵守以下几点：

- **不要把 `cell 5` 的数字 2 加进证据。** 盘面上能看见 `(1,6)=2`，但最小证据只有 `cell 0=2`、`cell 18=5` 和 `[T] 无三连`。旧引擎里有些测试（如 `test_proof_scheduling.js`）使用了额外 `cell5`，不能拿来作为本 TODO 的验收依据。
- **区域目标只按最小证据验收。** 不能为了提高证明命中率而注入全盘线索、总雷数或未列出的规则。
- **区分“完全失败”和“能证但退化”。** 旧引擎已能证明极简的 7 个单格 fixture；当前明确缺口是区域目标、跨事实作差/中间上界，以及部分目标的证明选择退化。
- 下面的耗时和文本长度是当前机器上的观测值，会随预算和机器变化；测试断言应优先看结构（方法名、步骤、依赖线索、证书校验），不要写死毫秒数。

### 复现方式

旧引擎（在旧仓库根目录）：

```sh
node - <<'NODE'
const P = require('./hint-tool/prover');
const rows = ['2....2..','........','..5.....','........','........','........','........','........'];
const board = { N: 8, rows, evidence: [
  { kind: 'clue', cell: 0, value: 2 },
  { kind: 'clue', cell: 18, value: 5 },
  { kind: 'triple' },
] };
const preferences = {
  avoidRefutation: true,
  avoidArithmetic: true,
  avoidCases: true,
  avoidImplications: true,
  avoidAttention: true,
};
for (const target of [
  { cells: [11, 25], value: 2 },
  { cell: 3, value: 0 },
  { cell: 11, value: 1 },
  { cell: 25, value: 1 },
]) {
  const r = P.proveHint({ ...board, target }, { alternatives: true, preferences });
  console.log(target, r.ok ? {
    method: r.method,
    mode: r.proof.mode,
    unmet: r.proof.selection?.unmet,
    textLen: P.renderProofText(r.proof).length,
    verified: P.verifyProof(r.proof).ok,
  } : r.error);
}
NODE
```

极简引擎（在 `14msv-hint-tool-minimal-standalone` 仓库根目录）：

```sh
node --input-type=module - <<'NODE'
import { solve } from './hint-tool/minimal/solve.mjs';
const board = {
  N: 8,
  rows: ['2....2..','........','..5.....','........','........','........','........','........'],
  evidence: [
    {kind:'clue',cell:0,value:2},
    {kind:'clue',cell:18,value:5},
    {kind:'triple'},
  ],
};
for (const target of [
  { cells: [11, 25], value: 2 },
  { cell: 3, value: 0 },
  { cell: 11, value: 1 },
  { cell: 25, value: 1 },
]) {
  const r = solve(board, target, { ms: 2500 });
  console.log(target, r.status, r.cost, r.reason?.op);
}
NODE
```

### 当前实测对照

| 目标 | 极简引擎 | 旧引擎 | 结论 |
| --- | --- | --- | --- |
| `{ cells:[11,25], value:2 }`（两格均为雷） | `proved`，cost 9；用假设“两格至多一雷”反证，内部链路是作差→三连→分区饱和→矛盾 | `{ ok:false, error:'目标格无效或越界' }`，约 1ms | 旧引擎完全失败：目标模型不支持区域目标 |
| `{ cell:3, value:0 }`（安全） | `proved`，cost 10；直接链：作差得蕴含→蕴含与三连→扣除上界→候选全雷组排空 | `ok:true`，方法 `局部雷位枚举`，约 5.2s，文本约 5787 字符，`selection.unmet=['avoidCases']` | 旧引擎能证但退化为 56 种局部排枚举，没有选到直接链 |
| `{ cell:11, value:1 }`（雷） | `proved`，cost 10 | `ok:true`，方法 `局部雷位枚举`，约 7.4s，文本约 757 字符，`selection.unmet=['avoidCases']` | 旧引擎能证但候选没有覆盖中间上界/雷目标直接推导 |
| `{ cell:25, value:1 }`（雷） | `proved`，cost 10 | `ok:true`，方法 `局部雷位枚举`，约 7.4s，文本约 757 字符，`selection.unmet=['avoidCases']` | 同上 |
| `saturation_nested_cases`（单格安全 fixture） | `proved`，cost 10，直接链 | `ok:true`，方法 `局部雷位枚举`，约 5.1s，文本约 5787 字符，`selection.unmet=['avoidCases']` | 极简成功的直接链，旧引擎只给出退化枚举 |

补充：旧引擎的 `atomicOnly:true`（走 `proveUnifiedHint`）在同一最小证据下也返回“本次预算内未找到完整证明”（约 300–410ms），区域目标则直接报目标格式无效。这说明问题不只是旧 `searchProof` 的偏好排序，统一算子队列也缺少对应候选。

另外，一条容易误读的细节：极简引擎对区域目标 `{cells:[11,25],value:2}` 的证明**使用了反证**（先反设两格不同时为雷，再推出矛盾），不是无假设的直接链。因此本 TODO 不应把目标写成“让旧引擎复刻极简的无反证证明”；目标应是“旧引擎能够表示并校验区域目标，并生成同样可读的作差/上界/分区链”。

## P0：把目标模型扩展到区域/格组目标

### 现状与缺口

旧引擎从公共入口到证书验证都把目标写死为单格：

- `hint-tool/proof_core.js:58` 的 `validTarget(target, n)` 只接受整数 `target.cell` 和 `target.value ∈ {0,1}`。
- `hint-tool/proof_search.js:252` 直接用 `validTarget(target, n)` 校验搜索目标；`searchProof` 后续多处只读 `target.cell` 和 `target.value`。
- `hint-tool/proof_certificate.js:547` 验证证明时同样要求 `validTarget(proof.target, n)`，并按单格处理目标反证和目标匹配。
- 因此 `{ cells:[11,25], value:2 }` 在进入搜索前就失败，不可能生成或重放证明。

### 建议改法

1. 在 `proof_core.js` 统一目标表示，保留旧单格目标：
   ```js
   // 旧格式保持兼容
   { cell: 3, value: 0 }
   { cell: 11, value: 1 }

   // 新增区域目标
   { cells: [11, 25], value: 2, side: 'exact' } // side 省略时按 exact
   { cells: [11, 25], value: 1, side: 'min' }   // 至少 1 雷
   { cells: [11, 25], value: 1, side: 'max' }   // 至多 1 雷
   ```
   `cells` 必须是非空、无重复、合法的未知格索引；`value` 必须在 `[0, cells.length]`；`side` 只允许 `exact / min / max`。单格目标仍走旧的 `cell/value` 语义，不要改变 `value=1` 表示雷、`value=0` 表示安全的约定。
2. 在 `proof_core.js` 提供公共 helper，例如 `targetCells(target)`、`targetKind(target)`、`targetProp(target)`、`targetHolds(facts,target)`、`negateTarget(target)`。区域目标的精确计数否定会分成“至多 `value-1`”和“至少 `value+1`”两支，边界处只有一支；不要在每个 tactic 里各写一份反证语义。
3. 修改目标消费点：
   - `proof_search.js` 的入口校验、直接证明匹配、反证分支生成、结果对象 `proof.target`；
   - `proof_certificate.js` 的目标校验、反证回放、最终结论匹配和 `directGoalSteps` 等依赖链检查；
   - `proof_render.js` 的目标文字和图卡渲染；
   - 所有只支持单格的旧 tactic：显式判断并返回 `null`，不要默默把区域目标当某个单格处理。
4. 建议第一阶段只让新的统一组合路径支持区域目标；旧的单格 tactic 保持原路径，避免为了兼容单格证明而大规模改写旧规则。

### 验收标准

- 默认盘面 + 最小证据下，`{ cells:[11,25], value:2 }` 能通过 `proveHint` 生成证明，且 `verifyProof` 返回成功、能重放。
- 区域目标的证明只引用 `evidence` 中的线索/规则；不允许把 `cell 5=2` 或全盘总雷数带入。
- 拒绝非法目标：空 `cells`、重复格、越界格、`value` 超出 `[0,cells.length]`、非法 `side`、目标格组包含盘面已确定格时按约定报错。
- 单格目标的现有回归和 7 个极简单格 fixture 不退化。

## P1：跨事实作差，并把中间上界/蕴含发布为可复用事实

### 现状与缺口

极简引擎在默认盘面上先做的事：

1. 用线索 `cell 0=2` 与三连 `[1,9,17] ≤ 2` 作差，得到“若 `17` 有雷则 `8` 有雷”的蕴含；
2. 把该蕴含与另一个三连 `[8,17,26] ≤ 2` 结合，得到二格上界 `[17,26] ≤ 1`；
3. 对称地得到另一个二格上界 `[10,19] ≤ 1`；
4. 把这两个上界作为**可引用事实**交给线索 `cell 18=5` 的分区饱和。

旧引擎已有计数命题和代数结构（`proof_composition.js` 的 `count` 命题支持任意 `cells/side/value`；`count.remainder`、`count.project`、`count.partition-tight` 等算子存在），但缺口在“生成并发布这类跨事实比较的中间结果”：

- `hint-tool/proof_composition.js:80` 的 `checkCountImplication` 只从**单个** count 事实内部推出蕴含，不能比较“线索的 exact 计数”和“三连的 at-most 上界”。
- 旧 `count_bounds_core.js` 里的 `proveCountExchange`（约 1621 行）和 `proveCountComparisonCover`（约 1573 行）是专用战术：开头有 `target.value !== 0` 限制，且匹配的几何/线索结构较窄；它们没有把“作差蕴含”和“二格上界”作为统一事实发布给后续队列。
- 因此即使目标改成安全格，旧引擎也可能退回到局部枚举；目标为雷或区域目标时更无法接上后续的分区/覆盖推理。

### 建议改法

1. 新增通用、可校验的“计数比较/作差”算子，作用于任意两个 count 事实（或由 `count.source` 从线索/三连生成的计数事实），不要按盘面或固定坐标特判。数学上至少覆盖：
   - 两个区域 `A`、`B`，差异格 `L=A\B`、`R=B\A`，公共格 `C=A∩B`；
   - 从 `count(A)` 的下界和 `count(B)` 的上界得到 `count(L)` 与 `count(R)` 的关系；
   - 当 `|L|=|R|=1` 且比较关系足以推出方向时，生成标准 `implication` 命题（例如“`high` 有雷 ⇒ `low` 有雷”）；
   - 作为单独可校验步骤发布中间 `count` 事实，而不是把结论藏在搜索器内部。
2. 新增“蕴含 + 计数上界”的通用化简算子（或扩展现有 implication 消费算子）：
   - 已知某个含 `low/high` 的三连 `≤2`，且 `high 有雷 ⇒ low 有雷`，推出其余二格上界 `≤1`；
   - 用一般规则表达“把蕴含代入计数容量”，不要写成只识别默认盘面 `(17,26)` 的专用函数。
3. 把新算子接入现有统一组合队列：
   - 新事实使用现有 `count` / `implication` 命题格式和 `proof_composition` 注册表（`proof_composition.js:192` 起）；
   - 通过 `Certificate` 的步骤记录前提和结论，使 `partition-tight`、`count.remainder`、`bool.count-combination`、`bool.cover` 等已有消费者可以直接读取；
   - 搜索发现只负责提出候选，是否成立由独立检查器重验。
4. 拒绝测试（必须和算子一起加）：删掉产生蕴含所需的线索或三连、修改上界数值、去掉蕴含前提，待测步骤必须无法通过校验。

### 验收标准

- 默认盘面 + 最小证据下，统一组合路径能生成并使用类似 `[17,26] ≤ 1`、`[10,19] ≤ 1` 的中间 count 事实，且这些事实的证书都能独立重放。
- 证明依赖追踪能显示这些中间事实确实来自 `cell 0=2` 和 `[T] 无三连`，而不是从盘面其他数字偷偷读取。
- 不把极简示例的固定坐标写进生产逻辑；把样例旋转/平移并保留相同前提关系时，算子仍能处理。

## P1：让容量/分区消费者支持雷目标和中间上界

### 现状与缺口

旧引擎大量 count 战术把目标预设为“安全格”：

- `count_bounds_core.js` 中 `proveCountExchange`、`proveCountComparisonCover`，以及其他 `target.value !== 0` 守卫（约 343、689、905、1153、1503、1986、2299、2393 行等）会在目标为雷时提前返回。
- 所以 `{ cell:11, value:1 }`、`{ cell:25, value:1 }` 只能落到局部雷位枚举/分类，尽管在拿到中间上界后完全可以用分区饱和或覆盖排空证明。
- 区域目标还需要“目标是一组格子的计数命题”，不能只靠单格最终赋值匹配。

### 建议改法

1. 把“目标判定”从“战术方向”中拆出来：引入 `targetHolds(state,target)`、`targetSteps(target)` 和通用的目标收束步骤，让通用算子可以证明单格安全、单格雷、区域 exact/min/max。
2. 对旧 `count_bounds_core.js` 的专用战术采用**平行新增路径**而非直接删除守卫：
   - 保留现有安全目标战术作为兼容路径；
   - 新增面向统一 count proposition 的通用消费者，用“分区饱和 / 扣除上界 / 覆盖排空 + 目标判定”证明雷目标或区域目标；
   - 等回归稳定后，再评估哪些旧战术可以委托给新路径。
3. 雷目标至少支持以下可解释路线：由精确分组/容量结果推出某组全雷或单格雷，再由 `fill`/`apply`/覆盖排空完成目标，避免退化为枚举所有局部雷位。
4. 明确不把“大范围名额连续扣减”重新包装成新卡：每一步都必须能用前提事实和可直接核对的格组容量解释。

### 验收标准

- `{ cell:11, value:1 }`、`{ cell:25, value:1 }` 在最小证据下不再以 `局部雷位枚举` 作为首选证明，且证明可重放。
- 区域目标 `{ cells:[11,25], value:2 }` 与雷目标共享同一套中间上界事实和证书机制，而不是各自写一套特判。
- 拒绝测试覆盖：把目标方向反过来（安全目标被当成雷目标）、删除关键上界前提、修改上界数值时，证明必须失败。
- 旧的安全目标证明测试全部保持通过。

## P1：把直接证明候选接入搜索选择

### 现状与缺口

旧搜索虽然接受 `avoidCases / avoidRefutation / avoidArithmetic / avoidImplications` 等偏好，但偏好只是对已经找到的候选排序：

- `proof_search.js:1196` 的 `methodTraits` 负责根据证明结构标记 `avoidCases` 等 unmet。
- `proof_search.js:1304`、`1339`、`1348` 附近会继续收集局部枚举/分类候选；当没有直接组合候选时，最终仍选中 `局部雷位枚举`。
- 当前默认盘面 `cell 3` 需要 56 种局部排位枚举，文本约 5787 字符；`saturation_nested_cases` 同样退化为 5787 字符的枚举。极简引擎则给出 10 步左右的直接链。

问题不在“偏好不够强”，而在**新直接候选还没有进入候选池**；只改排序无法凭空生成候选。

### 建议改法

1. 先把 P1 的通用算子接入 `searchProof` 和 `proveUnifiedHint` 共用的发现/队列机制，使作差蕴含、二格上界、分区饱和能作为普通候选参与证明组合。
2. 调整候选收集和排序时：
   - 让“无分支/少假设/少算术”的直接组合链优先于局部枚举；
   - 当 `avoidCases` 明确开启时，可把局部排位枚举作为后备而非常规首选；
   - 保留未命中偏好的记录 `selection.unmet`，不要为了消除字段而谎报。
3. 不要为了缩短文本直接删掉局部枚举路径；先保证新路径能通过证书校验，再根据回归结果决定是否降低其优先级。
4. 对证明文本做验收：直接链应能用“作差、蕴含、上界、分区饱和、扣减、覆盖排空”等读者可核对的步骤解释；不能把枚举结果重新包装成“联立必然”。

### 验收标准

- 默认盘面 `{ cell:3, value:0 }`：优先给出直接组合链，方法不再是 `局部雷位枚举`，且 `verifyProof` 通过。
- `saturation_nested_cases`：不再以 `局部雷位枚举` 或 `目标格雷空枚举` 作为最终证明。
- `saturation_nested_cases` 的证明长度显著下降（可记录旧约 5787 字符、新目标建议 <= 2000 字符，具体阈值按最终卡片粒度调整）。
- 如果当前预算内确实没有直接候选，仍可回退到已有枚举，但要在结果中保留 `selection.unmet`，不能把它显示成满足 `avoidCases` 的证明。

## P2：把新规则放进统一组合层并补回归

### 架构落点

- 新理论/算子优先注册到 `hint-tool/proof_composition.js` 的 `createRegistry`（`proof_composition.js:192` 起），用 `check(ctx,snapshot,...)` 独立验证；搜索只发现候选。
- 计数步骤继续使用 `count.source/source-cover/project/sum/remainder/reduce-known/tight/partition-tight/intersection/clique/fill` 等已有算子；如果确实需要新的原子关系，只新增能写成通用前提-结论形式的原子算子，不新增按固定图案命名的“默认盘面专用规则”。
- 如果新结论会成为用户可见的通用规则，按项目约定补公共 writer 的图卡文字/标记，以及在 `hint-tool/proof-wiki.html` 的条目；若只是中间事实，先用证书和现有渲染复用，不额外造前端。

### 建议新增测试

新增一个聚合回归文件（例如 `hint-tool/test_minimal_parity.js`），至少覆盖：

1. **区域目标成功**：默认盘面 + 最小证据，`{ cells:[11,25], value:2 }` 能证明并重放；证明中不出现 `cell 5` 作为证据线索。
2. **安全目标直接链**：`{ cell:3, value:0 }` 不再选中 `局部雷位枚举`；依赖链可追踪到作差、蕴含、上界和分区饱和。
3. **雷目标**：`{ cell:11, value:1 }`、`{ cell:25, value:1 }` 使用统一计数/覆盖路径证明，且不依赖 `cell 5`。
4. **退化样例回归**：`saturation_nested_cases` 不再退回局部枚举/目标格雷空枚举。
5. **目标拒绝**：空格组、重复格、越界格、非法 `side`、`value` 越界、已确定目标格等输入必须报错。
6. **证书拒绝**：手改一步前提（移除 `cell 0=2`、移除 `triple`、把三连上界 `≤2` 改成 `≤1`、删除中间蕴含）后校验必须失败。
7. **证据边界**：断言证明实际使用的 clue 集合 ⊆ 最小证据，防止搜索阶段偷偷用盘面其他数字。

相关旧回归至少运行：

```sh
node hint-tool/test_proof_composition.js
node hint-tool/test_unified_certificate.js
node hint-tool/test_unified_proof_operators.js
node hint-tool/test_unified_proof_search.js
node hint-tool/test_proof_scheduling.js
node hint-tool/test_count_triple_relay.js
node hint-tool/test_proof_count_lemmas.js
node hint-tool/test_conditional_composition.js
```

## 建议顺序

1. **P0 目标模型**：先让区域目标能进入搜索、能渲染、能通过证书验证；否则后面的组合证明没有合法载体。
2. **P1 中间事实与通用算子**：补跨事实作差/蕴含/上界，接入统一队列，并让分区消费者可用于雷目标和区域目标。
3. **P1 搜索选择**：把新候选接入 `searchProof` 与 `proveUnifiedHint`，让 `avoidCases` 有真实候选可选，而不是只排旧枚举。
4. **P2 回归整理**：用最小证据测试固定行为，再决定是否收敛旧专用战术；不要在新路径尚未有证书覆盖前删除旧回退。
