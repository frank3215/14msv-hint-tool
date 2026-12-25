# W compact-window-min-gap 图卡与反审计修复审核记录

本审核以作者稳定快照 `/tmp/14msv-w-compact-4484a48.hsWZlm`（Main `4484a48`）为基线，在私有精修副本中复核。旧原始窗口配对 A 有 30 个、B 有 32 个；新卡不生成也不展示这张配对表，而以单弧最小间距规则整支淘汰或缩减，两例各只保留 2 种完整方案。数学分析、候选生成和其余前提检查保持原快照内容；本轮只调整 W 紧凑呈现、必要的公共前言接线、展示测试、文档，并落实独立反审计指出的 F1/F2/F3 严格边界。

两例均从真实无 options 的 `prover.proveHint(input)` 入口取得单步 `wall-unit` 证书：A 为 `normal:W:5x5/[W]5x5-10-8181@r0`，B 为读数 33 推广。`P.verifyProof` 通过，公开 `P.renderProofHtml` / `P.renderProofText` 与 View 使用同一份 Writer 结果，`Audit.auditProof` 均返回 `small-enumeration-candidate`、`needsHumanReview=true`、`unmet=[]`。

## 三张原生 Writer 卡

全部卡片都调用公共 `View.createProofWriter` 的 `card` / `describe` API；文字、字母、线索编号、色区和方案圆点均由 writer 生成，不手写坐标。所有卡都从同一 `before` 状态起算，只有末卡写入根步骤的全部结论。

### 第一张卡：一段连续雷的全部候选位置

- **标题**：按该线索实际雷数和候选位置数动态写结论，如原例“线索 ②的两颗雷只可能在这两处”、推广“线索 ①的两颗雷只可能在这四处”，不写方法名，也不写“锚窗口”。
- **正文**：只用朴实雷空语言写该线索读数含义、实际安全格或棋盘外切口，先交代“同一串里的格在环上依次相连，两端都顶着切口，连续的雷不能跨过切口”，再说“先看一段连续的雷可能占哪些格”，列出每串相邻格中所有能连续放下 L 格的位置并逐一给出候选。实测原例 197 字、推广 198 字。
- **图/字母/颜色**：环切后各串相邻格用保留色区着色，候选位置用 writer 字母列出；线索编号用 `api.clue`，单格用 `api.letter`。无坐标字符串、无算式、无内部方法词。

### 第二张卡：逐候选位置核对最小间距与固定雷空

- **标题**：按最终存活方案数动态写本卡结论“只剩两种完整方案”（原例、推广均剩 2 种），不写全局目标结论，也不写“锚窗口”。
- **内容顺序**：
  1. 只说明一次接收读数含义、相邻两段雷至少隔一格空、整条读数至少要占多少格，并用 `api.wiki('w-exact-gap-single-arc', '雷段恰好排满时，雷位由段长次序确定')` 链接同锚点 Wiki 条目；之后每个候选独立成块，不再重复总规则。
  2. 每个首条线索候选是一个独立的 `pl-sub pwall-candidate` 文字块（仅本卡内联局部间距，不改公共 writer/CSS），块首有具体小标题“本处哪些格是雷，同时哪些格为空”，块内保留切后剩余相邻格、真实端点字母方向“沿弧从 A 到 D”“沿弧从 G 到 D”、最小所需格数、全部互异长度次序与去留原因；不用“从左到右”，也不写坐标。
  3. 长度不足时写“只有 6 格，而至少需要 7 格；这六格放不下两段各三格的雷和中间一格空，所以排除这一处”，按实际格数与段长动态生成。
  4. 长度恰等于所需跨度时，列出全部互异段长次序，并逐序写明留下的原因或排除的具体雷空冲突。原例每块列 `1格、3格` 与 `3格、1格` 两种，冲突写成“本处 C 是雷，这个排法却把 C 留为空，所以排除”，留下写成“本处规定的雷 C、D 都在雷段内，所以留下”；推广的 `3格、3格` 等长只算一种，明确写“两段同长，只有一种排法”。
  5. 连续多格雷段使用 `api.group(cells)` 引色组；单格或单格段使用 `api.letter`。保持统一 Writer 的色区和字母引用，不手写字号或位置。
- **状态与篇幅**：本卡 `conclusions` 为空，`after` 保持与 `before` 相同，不提前写目标或全局结论。实测原例 469 字、推广 504 字。

### 第三张卡：两种完整方案与全部结论

- **标题**：直接写全部根结论，覆盖所有 `step.conclusions` 而非只写目标格；原例为“A、H都是雷；G是空”，推广为“A、D、J、G都是雷；F、B都是空”。
- **正文**：只列最终 2 种完整方案，每种只写该方案全部雷位及“其余环格为空”，不重复第二张卡已经交代过的候选位置、接收雷段和段间空。随后核对全部结论在每种方案里都成立，最后用标题同一结论收束。
- **图/颜色**：使用 Writer 原生方案圆点，按红、绿、蓝的 RGB 方案色区分两种完整方案的雷位；固定结论按本卡结论显示。方案 `scenarioMines` 与正文列出的完整雷位一致。
- **状态与篇幅**：本卡是唯一写入全部 `conclusions` 的卡，`after` 包含全部根结论；实测原例 94 字、推广 115 字。两例三卡正文长度分别为 `[197, 469, 94]` 与 `[198, 504, 115]`，公共全文分别为 829 字与 899 字。

## Wiki 与可读性专项

Wiki 条目 `w-exact-gap-single-arc` 的目录、标题、锚点与三张原生 3×3 小盘保持；删去“呈现时用于少列候选的预算不是数学限制……”与总结中的“呈现所用的预算不是数学限制”等实现预算说明，保留适用前提、最小跨度完整推导、1/3 两种次序、2/2 等长去重与多串/无切口边界。本轮只改第二张卡的分块文字与本地内联间距，未改数学、证书、搜索、Audit、cache 或共享 writer/CSS；展示专项以 `node hint-tool/test_w_visible_window.js` 一条命令覆盖 A/B 两例。

## 公共前言窄修正

`proof_render.js` 仅在 View 返回的 `smallEnumeration.mode === 'compact-window-min-gap'` 时省略提示局面中的重复句“若有字母，按本步图中的标记读”和无用句“算式中有雷为 1，无雷为 0”，保留“字母按本步图中的标记读取，颜色区分需要比较的格组”的图例。其他算子及旧可读、`joint-models`、`visible-window-pairs` 分支保持原文；公开文本仍由同一 Writer 直接生成，不包旧定理或坐标尾注。

## R1–R4 严格 W Audit 分支与版本

独立反审计在原快照上给出 R1/R2/R3，又在复核报告中给出 R4；本轮均在私有副本修复，并用公共 `P.verifyProof` 返回的真实 trace 验证：

- **R1 未切接收环与禁止按算子名豁免**：`analyzeCompactRow` 在应用本行共有格赋值后，要求接收环至少有一格棋盘外或安全格作为真实切口。Audit 对 wall-unit 统一先做严格单步、完整 raw/root/trace、无 claims 与相关线索环切口检查：原最小证书、增加不参与该步的已授权线索后的未切接收环、两环都无切口三种情形均归 `unreviewed`，带 `compact-w-wall-strict-shape-required`，不是 `small-enumeration-candidate` 或 `verified-simple-candidate`。
- **R2 所有 claims 与 unmet 一致**：A 的真实单步 `wall-unit` 在 step/rule/root/proof/selection 或深层嵌套位置附加 implication claims 后，`P.verifyProof` 仍通过且公共 trace 保留该 claim。Audit 递归扫描并统一记 `implication:wall-unit` 与 `unmet=['avoidImplications']`，分类为 `implication/attention unmet`；非 implication claims 归 `unreviewed`。`unmet` 非空时旧 legacy View 分支不得返回少量枚举候选。
- **R3 完整 raw/root/trace 覆盖**：A 目标步后追加合法第二步、目标步前追加且被选中的合法第二步、旧 `joint-models` 隐藏第二步，以及这些步骤上的 claims，均不得按算子名或只选目标步放行；无 implication 时归 `unreviewed`，有 implication 时归 `implication/attention unmet`。
- **R4 移除 wall-unit 按名简单放行**：从 `SIMPLE_OPERATORS` 删除 `wall-unit`，不再按算子名进入 `verified-simple-candidate`。实际涉及 `wall-unit` 的证明只有在严格单步 raw/root/trace/claims、无额外步骤且 `WallEnumeration.inspect` 返回可完整校验 View（结论、目标、证据与步骤一致）且 `unmet=[]` 时，才可按 View 分别进入 compact 或 legacy `small-enumeration-candidate`；View 为 `null` 的真实默认 unsupported 证书（slack 默认 `[1]`、slack 两线索 `[1,5]`、F1 盘目标 6 默认 `[10]`）均归 `unreviewed`，未切环之外亦不再回退简单候选。算术/反证/蕴含等既有更严格失败分类保持，`tooManyOrders`/`emptyRing` 仍为 `arithmetic` 且后者保持 long 标记。
- **渲染版本与缓存**：`CARD_METRIC_RENDERER_VERSION` 由 35 升为 36，旧 35 版卡数缓存被拒绝并由当前 writer 重测；原盘 A 的 W 紧凑证明实际 3 卡，单步 11 卡旧 W 长证明仍测为 11 卡且 `longProof=true`，但分类按 R4 改为 `unreviewed`（待人工审核）。`scan_proof_audit.js` 保留 0f 唯一交集与 `CARD_METRIC_RENDERER_VERSION` 导出，不改数学、几何或自然语言。

## 保留项与验收

- 保留未解：锚点无切口、锚点多段读数或窗口超过 4、接收多弧/零弧、未切接收环、`S > M` 有额外空位、长度次序超过 2 种、最终方案超过 4 种、固定雷不覆盖或固定空冲突、联合 masks 与全部结论不全等。
- 入口两侧环不含预先插旗的雷；含预先旗子的更宽泛情形仍留待另审。旧可读、`joint-models` 分支与 W 布局/旗数等保护一并回归。
- 本紧凑模式仍属于少量枚举候选，需人工审核；不声称其他 W 记录已解决。本轮未执行浏览器检查，手机和桌面复查由父层完成。
- 本候选承接基准 `4ef7b90db4113f09856a02b4d3eb839206403010` 的私有副本，保留 0f 唯一交集、f0 M 图卡与 Q/X Wiki（另一新基准主仓库 f78e95e 的 X 代码与文档未改）。Audit 在 0f 的 Audit35 窄补丁基础上补齐 R1–R4 严格 W 边界（`strictWallUnitSingleStep` / `strictWallViewCoverage` / `wallUnitUncutAttempt` / `collectDeepClaims`），版本升为 36。R4 修复前独立脚本在新副本重放保存为 FAIL，修复后重放保存为 PASS；本实现不冒充独立审查，最终仍待父层与原独立 counter 复核。
- 实际通过的命令：
  - `node --check hint-tool/proof_wall_enumeration_view.js`
  - `node --check hint-tool/proof_render.js`
  - `node --check hint-tool/scan_proof_audit.js`
  - `node --check hint-tool/test_w_visible_window.js`
  - `node hint-tool/test_w_visible_window.js`
  - `node hint-tool/test_scan_card_count.js`
  - `node hint-tool/test_wall_layout_cases.js`
  - `node hint-tool/test_wall_flag_cases.js`
