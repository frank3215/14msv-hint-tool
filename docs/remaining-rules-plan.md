# 剩余规则 `[P]`、`[E]`、`[S]` 接入清单

当前进度：P/E/S 核心、Engine/IHS、解码、默认 v2 证明、公共校验、proofwriter、网页和逐轮扫描均已接入。真实 5×5 首条提示及原例/推广例通过专项验收；P/E 的特殊读数不会进入普通八邻计数。新增 normal 清单独立保存，共 1200 关。扫描后的全部提示仍需逐条审核。

以下保留接入前的缺口和实施计划；最终实现以当前代码和专项测试为准。

后续顺序按 **P → E → S**，放在当前数学覆盖之后。本文只记录现状和最小实现入口，不实施规则，也不改共享机制。证据复用现有外部提取文件：
`/home/cgf/文档/GitHub/14msv-proof-scan-data/external/` 下的 `analyzer-minesweeper-solver.json`、`analyzer-symbols-tapa.json`、`variants-puzzlegrid.json`、`game-clue-decoder-evidence.json`，以及同目录 `scan_manifest.json`；不重新解包或下载。

## 1. 原生规则与无叹号数量

| 规则 | 原生规则（IL 结论） | normal 5 / 6 / 7 / 8 可用 | normal 选中 | 原始合计 |
| --- | --- | --- | --- | ---: |
| `[P]` | **墙 2**：中心格周围八格按环排列，读数等于环上连续雷块的组数。越界格按非雷处理；全雷八格仍只有 **1 段**，无雷为 0 段。证明盘字符沿用 `0..4`。 | 257 / 300 / 260 / 284 | 每尺寸 100 | 1,101 |
| `[E]` | **山洞**：线索格自身计 1，再沿上下左右四个方向逐格前进到盘边；每方向只计遇到第一颗雷之前的连续非雷格，遇到雷即停止。证明盘值为 `1 + 四方向可见非雷数`，现有编码可容纳 normal 数据中的 `1..13`。 | 231 / 300 / 269 / 300 | 每尺寸 100 | 1,100 |
| `[S]` | **蛇**：所有雷组成一条四连通、不自接触的路径；每颗雷的正交雷邻数为 1 或 2，恰有两个度为 1 的端点。游戏元约束还按全盘雷数奇偶限制端点颜色。原盘普通线索仍是 `o/O` 八邻雷数。 | 300 / 300 / 276 / 300 | 每尺寸 100 | 1,176 |

上表 12 个 normal 组均为 `matchingBeforeTake = 100`、`selected = 100`。选中数量直接来自外部 manifest；不补造 nightmare 缺口（P：5/7/8 为 57/60/84；E：5/7 为 31/69；S：7 为 76）。

IL 锚点：

- **P**：`MinesweeperSolver.BuildConstraints`（token `0x06000042`，RVA `0x4e68`）原始字符 `S` 分支 IL `1440–1896`；`TapaTemplate..cctor`（`0x06000067`，RVA `0x6894`）定义八邻环与 `TapaNumberCount`；`PuzzleGrid.PaintCell`（`0x060001ca`，RVA `0x12058`）IL `1215–1269` 按 `TapaNumberCount` 绘制。`Symbols` 用户串 `0x700007b1` 写明“墙2：周围八格的连续雷组数”。原盘 `[P]` 的线索字形是 `s/S`，不是规则标签 `[S]`。
- **E**：`MinesweeperSolver.GetClueNumber`（`0x0600003d`，RVA `0x2ea4`）原始字符 `I` 分支 IL `176–261`：初值 1，按 `DIRX/DIRY` 四方向走到边界，遇雷即停，只加非雷格；`BuildConstraints` 的 `I` 分支 IL `2340–2543` 构造对应约束；`MinesweeperSolver..cctor`（`0x0600004e`，RVA `0x6414`）给出四方向表。`Symbols` 用户串 `0x70000851` 写明四方向可见连续非雷格总数（含自己）。原盘 `[E]` 线索字形为 `i/I`。`[E']`（山洞 2）是另一条规则，不混入本项。
- **S**：`MinesweeperSolver.BuildMetaConstraints`（`0x06000040`，RVA `0x3670`）`[S]` 分支 IL `3521–4330`：每颗雷的正交雷邻数限为 `1..2`（约 `3694–3769`）、全局恰有两颗度为 1 的雷（约 `3774–3867`）、雷图四连通（`CSPCore.Graph.ActiveVerticesConnected`，约 `3960–3969`）、按全盘 `MineCount` 奇偶限制端点颜色（约 `3994–4150`）。`Symbols` 用户串 `0x700005df` 写明连通和蛇身不能四方向接触自身。现有 `hint-tool/snake_proof.js` 与这些结论一致；其端点奇偶检查只在传入 `total` 时启用。

## 2. 现有支持与缺口

| 层 | 当前能力 | P / E / S 所缺入口 |
| --- | --- | --- |
| decoder | `game_clue_decoder.js` 的 `DECODED_RULES` 已含 `S`，normal `[S]` 可用普通 `o/O` 解码并返回 `snake:true`；P/E 标签直接报 `UNSUPPORTED_MODE`。 | `CLUE_GLYPHS`、`decodeDisplay`、`buildOptions` 和 `OPTION_KEYS` 缺 P 的 `s/S` 组段计算、E 的 `i/I` 四向可见计算及 `p`/`e` 选项；`RUNNER_UNSUPPORTED_FLAGS` 目前把 `snake` 拒绝。 |
| scan / worker | `SCAN_RULES` 只有 `V C D Q O T W L M N X`；manifest 已量过 P/E/S，但 `supportedForScan:false`，S 另有 `reservedRules`。`scan_simple_direct.js` 对 S 报 `integration-gap`，P/E 也未注册。 | `scan_levels.js` 的选项映射需传入 `p/e/snake`，P/E/S 才能入 normal 组；`scan_worker.js` 的候选、证据、`proveTarget` 需携带新规则字段。 |
| IHS | `ihs.js:buildCtx` 只按普通数或 `wall` 读线索，候选与 `checkCandidate` 无 P/E/S。 | P/E 线索候选必须标明 `p`/`e` 语义；S 需把 snake 作为独立全局候选/约束，不能当普通 `[C]`。 |
| engine / SAT | `encodeConstraints`、`checkConstraint`、`ruleFlags` 没有 P/E/S。已有 `orthNeighbors`、`addEqualsK`、`addCardinalityRange`、`addAtMostK/addAtLeastK`、`wallRing/wallDomain` 的掩码枚举模式，以及连通编码骨架。 | 增加 P 的环形雷段判定/掩码表与 CNF；E 的射线可见长度编码/检查；S 的正交度 `1..2`、恰两度 1 端点、四连通编码/检查。 |
| proof search / 算子 | `proof_search.js` 的 `specialClues`、SAT 预检查、`ctx` 和证明对象只识别现有特殊规则；`snake_proof.js` 是独立模块，未进统一队列。 | P/E 必须作为特殊线索解释分流，禁止落入普通数字 `clue-unit`；S 可在普通八邻线索上叠加 snake 约束。接入 `findDirectSteps`/`verifyStep` 的现三步，并让统一队列能发现。 |
| 校验 / 状态 | `proof_certificate.verifyProof`、`proof_rules.verifyDerive`、`proof_core.parseRows/clueEvidenceError`、`proof_state.State.key` 均无 P/E/S 上下文。 | 证书要独立重算 P/E 读数与 S 属性；`ctx` 和状态缓存键加入新标志；拒绝把 S 当 `[C]`、把 P 当 `[W]`、把 E 当普通八邻数。 |
| 网页 / 渲染 / Wiki | `replay.js:levelRules`、`index.html` 与 `index-friendly.html` 的 `ruleKind`/规则编辑器/规则条/OCR/证明传参只有现有字母；`proof_render.js`/`proof_view.js` 无新图卡；`proof-wiki.html` 无 P/E/S 条目。 | 两页的识别、手动增删、约束键、证明选项和规则条补 `[P]/[E]/[S]`；渲染器输出 P/E/S 来源与读数，不标成普通 `[V]`；Wiki 按字母建组。 |

## 3. 各规则最小实现

### `[P]`

1. **decoder / scan**：加入 `P`、字形 `s/S`、`pSegmentCount(truth, N, cell)`（八邻环循环成段，越界非雷）和 `p:true` 选项；`scan_levels` 把 P 作为普通文本之外的独立 reader，并保留 `p`。
2. **engine / IHS**：新增 256 项 `pRunCountByMask` 与 `pClue/checkPClue`，只复用 `wallRing` 的环位置和 `wallDomain` 的“已知雷/空筛允许掩码”方式；不复用 `[W]` 的 `wallValuesByMask`（后者是排序后的段长串）。IHS 对 `p` 选项下的数字线索生成带 `p:true` 的 candidate，SAT/完整检查走 P 语义。
3. **proof / 校验**：新增一个通用的 **P 环段关系原子**：校验器独立枚举八邻 256 掩码，验证读数与结论；空环/单段/多段及角边截断均用同一规则，不按形状另写算子。可由已知雷/空直接得出的定格优先用该原子输出，再交给现有 `source/project/remainder/tight/partition-tight/count.fill` 组合。证书上下文加 `p:true`，普通数字线索算子不得消费 P 读数。
4. **网页**：规则条写作八邻环的连续雷组数；把 `s/S` 读成 0–4 的对应读数，证明图标明这是 `[P]` 值，并在 Wiki 链接到该条目。

边界：P 与 `[W]`、`[M]`、`[L]` 等组合的字形与互斥关系未在本轮确认；先只接单规则 normal，组合继续拒绝。

### `[E]`

1. **decoder / scan**：加入 `E`、字形 `i/I`、`eVisibleCount(truth, N, cell)`（自身 1；四条正交射线到边界，遇雷停止，只加非雷）和 `e:true` 选项。无叹号档选中的 400 关读数为 `1..13`，可继续写成证明盘单字符 `0..9, A..D`；整个非 normal 语料还出现 14，若以后扩大到所有档位，需另定 `>13` 的棋盘编码，不猜。
2. **engine / IHS**：复用 `orthNeighbors` 的四方向和既有基数编码。沿四方向引入前缀“此格及之前均非雷”的辅助布尔量，将 `E-1` 表示成四条射线前缀长度之和；`checkConstraint` 用同一个 `caveVisibleCount` 直接重算。IHS 的 clue candidate 带 `e:true`，不能走普通八邻计数。
3. **proof / 校验**：新增通用的 **E 视线前缀关系原子**，证书须列出四条方向上的已知雷/空与段长；校验器按定义独立重算。优先承接无须隐藏枚举即可复述的定格，例如全方向被已知雷封住、边界已界定、或已有段长只剩固定雷位；其他情况由现有 `tight/remainder/source/project` 组合，不把 SAT 枚举伪装成一步。上下文加 `e:true`，禁止普通数字线索算子消费 E 读数。
4. **网页**：规则条说明“含自身、四方向、遇雷停止、盘边截断”；两位数读数按实际数字显示，证明盘 `A..D` 在 UI 还原为 10–13，并保留 `[E]` 标识。

边界：E 不是八邻数，也不是 `[E']`（横纵可见长度差的绝对值）。仅接 normal `[E]`；与其它规则混用不预设兼容。

### `[S]`

1. **decoder / scan**：`decodeLevel` 已有 `snake:true`；在真正接通 IHS/engine/proof/校验后，才从 `RUNNER_UNSUPPORTED_FLAGS` 移除 `snake`，并让 `scan_levels`/`scan_simple_direct`/`scan_worker` 保留该选项。S 不更换普通线索字形，normal 数据的 `o/O` 仍按八邻雷数读。
2. **engine / IHS**：把 snake 作为一个独立全局 candidate，复用 `orthNeighbors`、基数编码与 `addConnected8` 的分层可达性骨架，新增正交连通、度 `1..2`、恰两个度 1 端点；端点奇偶只在证据里明确给了总雷数时启用，不能把题面 `mines/total` 偷渡进证明。IHS 的 `checkCandidate` 必须完整检查蛇性质。
3. **proof / 校验**：把 `snake_proof.js` 已有的 `snake-clue-fill`、`snake-degree-cap-safe`、`snake-partner-mine` 接入统一算子队列和 `verifyStep`，并复用既有普通数字证据原子；`proof_search` 的 `ctx`、SAT 预检查、证书对象和 `verifyProof`/`verifyDerive` 增加 `snake`。不要实现成 `[C]`，也不要新增按原盘形状命名的算子。
4. **网页**：规则条说明“一条四连通雷蛇、每雷一或两邻、恰两端、身体不自我接触”；规则编辑器与证明传参加 `snake`，渲染器说明蛇形约束和普通数字线索的关系。

边界：`[S]` 与 `[C]/[W]/[L]` 等混用时，线索字形和约束叠加尚未逐项验收；先只开单规则 normal。端点颜色与全盘雷数奇偶的对应是规则背景，但证明仍只能在 evidence 含 `[R]` 时引用总数。

## 4. 可复用现原子与统一验收

- 直接复用：`clue-unit`、`count.fill`、`source`、`source-cover`、`project`、`remainder`、`reduce-known`、`tight`、`partition-tight`、`intersection`、`triple-unit`；新规则只提供各自不可由线性格组计数表达的语义原子，再交给这些原子组合。
- P 复用环几何和允许掩码模式；E 复用四向几何与基数编码；S 直接复用 `snake_proof.js` 的三个局部步骤与正交邻域。共同改动只加选项、candidate、`ctx`、校验分支和渲染入口，不另起求解框架。
- 每项接完先走同一生产入口 `node hint-tool/check_pattern.js <代表样例> <推广样例>`：P 验证满环仍为 1 段及角边截断；E 验证含自身、遇雷停止和盘边截断；S 验证度上限、恰两端、连通，以及无总雷证据时不用奇偶前提。改动校验器接受条件时，在同命令加入相应拒绝样例。改动公共 writer 才运行 `test_proof_writer.js`；涉及 DOM/OCR 再用浏览器回归。

## 5. Wiki 后续主题（按字母，仅背景与现象）

| 字母 | 未来主题：背景 / 盘面现象 |
| --- | --- |
| `[P]` | 八邻雷环上的“段”：相邻雷合成一段，整圈全雷仍是一段 · 0 段、1 段、多段的盘面外形 · 角落与边缘处盘外位置造成的环形截断 · 两条相邻 P 线索重叠看到的环区 |
| `[E]` | 山洞读数中的线索自身与四条视线 · 第一颗雷作为视线终点 · 四条视线长短不同或被盘边截断的盘面形态 · 多个山洞数字连成的安全带与缺口 |
| `[S]` | 一条四连通雷路的拐弯与两个端点 · 分叉、环或首尾回接造成的邻雷数变化 · 两段蛇身正交贴近形成的自我接触 · 雷蛇经过角落和边缘的路径形态 · 全盘雷数奇偶与端点颜色的对应 |

Wiki 按 `[P]`、`[E]`、`[S]` 分组；上述条目只描述规则背景和可见现象，不写操作建议，目录文字与正文标题保持一致。

当前 P/E/S 已接入默认 v2 证明、图卡、网页规则选择和逐轮扫描；新增 1200 关 normal 清单独立保存，旧清单不变。E 一条方向上的必见空格和 S 邻格不能同时有雷的原生首提示已完成独立研究、默认接入及原例/推广验收；扫描中的全部提示尚未验收，不能把规则接入称作证明覆盖完成。
