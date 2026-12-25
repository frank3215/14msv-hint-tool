# `[+]` 组合菜单的数据切片：菜单到行标签、合法矩阵、三池口径与确定性 manifest

本文记录 `hint-tool/mixed_mode_manifest.js` 的 IL 依据、规则作用域分类、冻结题库三池口径、manifest 用法、load/decode 安全边界与接入建议。实现只新增这个模块、对应测试 `hint-tool/test_mixed_mode_manifest.js` 和本文档；没有修改共享引擎、现有 parser/decoder 或冻结题库，也没有运行全量证明。修复版进一步收紧了 load/decode 对来源 hash、原行/line、重复任务、非 normal/`!`、负预算和 canonical 菜单规则的校验（详见 §4）。

## 1. IL 依据：`[+]` 是菜单标签，不是题目行标签

依据：`Minesweeper Variants.dll` SHA-256 `414d459cbe531fc6801fb0df8049ad736c4ebf9671f84525a77c874b5d4ff175` 的 `MenuInitializer` / `PuzzleDatabase` 静态证据（`menu-members.json`、`database-members.json`；`PuzzleDatabase.GetPuzzles` 为 `0x060001b0`，`MenuInitializer..cctor` 为 `0x06000073`，`InitializeMenu` 为 `0x06000072`，`AddAppendix` 为 `0x06000070`）。

冻结题库 `all_puzzles_dedup.txt`（SHA-256 `2e729c6287bd1e4c421692c63dea1dc5f2c67543511cea2bf830cc03bc808fa5`）的 146,291 条有效题目中，字面 `[+]` 规则标签行数为 **0**；但 `[+]` 菜单对应的双规则行有 **154 种**（不是没有组合题）。

### 1.1 静态数组（`MenuInitializer..cctor`）

| 数组 | 内容 |
|---|---|
| `RIGHT_SETS` | `V M L W N X P E #` |
| `LEFT_SETS` | `V Q C T O D S B` |
| `LEFT_SETS_WITH_EXTRA` | `V Q C T O D S B T' D' A H` |
| `RIGHT_SETS_WITH_EXTRA` | `V M L W N X P E X' K W' E' # #'` |
| `EXTRA_SETS` | `X' K W' T' D' A H E' #'` |
| `EXTRA_LEFT_COMBINATIONS` | `CD CQ CT OQ OT QT LM MX MN NX UW` |

### 1.2 `[+]` 及相邻菜单的生成

1. **基础 `[+]` 组合（49 种）** — `InitializeMenu` IL 2064–2513：
   循环 `LEFT_SETS[1..7] = Q C T O D S B` × `RIGHT_SETS[1..7] = M L W N X P E`，拼 `"[{left}][{right}]"`；右侧为 `M`/`N` 时追加 `[@c]`。菜单聚合键为 `[+]{tierSuffix}{size}x{size}`，无叹号档即 `[+]5x5` … `[+]8x8`。每个组合每尺寸调用 `GetPuzzles`，`includeVanilla=false`、`maxResults=100`，普通档阈值。
2. **`[+][#]` 组合（7 种）** — `InitializeMenu` IL 2933–3040：
   循环 `LEFT_SETS[1..7]` × `#`，拼 `[left][#][@c]`；菜单聚合键 `[+][#]{tierSuffix}{size}x{size}`（普通档 `[+][#]5x5` … `[+][#]8x8`）。右侧为 `#`，复杂度索引为 `max(5, size-1)`（`shiftedIndex`）；`includeVanilla=false`。
3. **`AddAppendix` 额外组合（11 种）** — `AddAppendix` IL 104–770：
   按 `EXTRA_LEFT_COMBINATIONS` 字符顺序拼 `"{c0}{c1}"`；任字符为 `M`/`N` 时追加 `[@c]`，即 `[L][M][@c] [M][X][@c] [M][N][@c] [N][X][@c]`；`[U][W]` 不追加。普通档调用 `GetPuzzles` 时 `includeVanilla=true`（IL 570 的 `ldc.i4.1`），这是唯一允许 `V;` 前缀行进入正常组合选择的路径。菜单行键为 `{displayTags}{tierSuffix}{size}x{size}`，显示键省略 `[@c]`（如 `[L][M]5x5`）。
4. **Gallery 额外组合（87 种）** — `InitializeMenu` IL 3449–4429：
   `LEFT_SETS_WITH_EXTRA[1..]` × `RIGHT_SETS_WITH_EXTRA[1..]` 共 143 种（含基础 49 种和 `#` 7 种），去掉基础 56 种后余 **87 种**。任一标签为 `M`/`N`/`#`/`#'` 时追加 `[@c]`；`includeVanilla=false`；右侧为 `#` 时用 `shiftedIndex=max(5,size-1)`（`#'` 不偏移）。行/菜单键为 `{displayTags}{tierSuffix}{size}x{size}`（显示键省略 `[@c]`，如 `[A][#]5x5` 对应行标签 `[A][#][@c]`）。

### 1.3 行标签规则与 `[@c]`

- 所有 154 种组合行标签均为 `[left][right]`，两标签顺序固定；有 `M`/`N`/`#`/`#'` 任一标签时末尾为 `[@c]`。
- 对冻结题库全部双规则 metadata 统计：IL 推导的 154 种与题库实际双规则 metadata **完全相等（0 缺失、0 多出）**；`[@c]` 出现条件也完全一致（0 例外）。
- 菜单/显示键通常省略 `[@c]`；搜题按行 metadata 时必须包含 `[@c]`。`[@c]` 是棋盘格染色修饰（`[@c]` 在 Symbols 中对应“棋盘格染色法：用国际象棋棋盘的方式黑白染色题板”）；对 `M`/`N` 是显式多雷/显式负雷计算必需，对 `#`/`#'` 是逐线索彩虹字形所需。
- 其他 `[+']`、`[?]`、`[!]`、`GALLERY` 是菜单页面/侧栏显示名，不是题目行规则标签；真实行仍是上述双标签。

## 2. 规则作用域分类

模块的 `RULE_ROLES` 与 `COMBO.scopes` 明确区分：

- **全盘约束（global）**：`Q C T O D S B T' D' A H U`。它们限制雷布局；与局部读数规则配对时只提供全盘约束，默认线索读法仍为普通 `[V]`（若组合中没有局部读数规则）。
- **局部读数规则（local-reading）**：`M L W N X P E X' K W' E' # #'`。它们定义/组合线索格读法；`#`/`#'` 是逐线索规则（彩虹）而非全盘规则。
- **`[@c]` 染色修饰（coloring）**：不是独立全局规则；当组合含 `M/N/#/#'` 时行 metadata 追加 `[@c]`，解码选项为 `coloring:'checker'`。组合 `[L][M][@c]` 中 `L` 与 `M` 都是局部读数规则，`@c` 仅由 `M` 触发；`[C][D]` 是两个全盘约束，无 `@c`，读法保持普通 `[V]`；`[U][W]` 是 `U` 全盘一元约束 + `W` 局部读数，无 `@c`。

规则中文说明直接取自安装包 `MinesweeperAnalyzer.dll` 的 Symbols 常量（`external/analyzer-symbols-tapa.json`）；模块没有自造规则语义。

## 3. 选择规则与三池口径（不要混淆 614 与 604）

选择完全复用 `scan_levels.js` 的 `parseFile/parseText/parsePuzzleLine/selectWithGetPuzzles` 与 `TIER_ARRAYS` 的精确 `GetPuzzles` 重放（没有复制选择器）：

- 只使用普通无叹号档：`suffix=""`，`difficulty="normal"`，阈值 `min=[…,5:2,6:2,7:3,8:3]`，`max=[…,5:2,6:3,7:3,8:3]`，`weight=[…,5:2,6:2,7:3,8:3]`，`maxSteps=[…,5:999,6:2,7:4,8:999]`。
- **排除 `!`**：不构造 `!`/`!!` 档；`buildMixedModeManifest({tier:'hard'|'nightmare', suffix:'!'|'!!', includeBang:true})` 一律抛 `BANG_TIER_EXCLUDED`；带 `!` 的合成记录也会被过滤/拒绝。普通档菜单键与行标签均无 `!`。
- `includeVanilla`：仅 `extra-combination` 11 种为 `true`（`AddAppendix` IL 570）；基础 49、`#` 7、gallery 87 为 `false`。
- `shiftedIndex`：仅右侧为 `#` 的组合为 `true`，索引取 `max(5,size-1)`；`#'` 不偏移。
- 排序：`GetPuzzles` 稳定按得分降序、同分保留题库原顺序，再截取前 `countPerGroup` 条；模块不改变排序规则。

### 3.1 三个池必须分开命名

1. **`corpusRawPool`（原始无叹号题行池）**：冻结题库中该组合+尺寸的原始行，仅过滤名字/metadata 含字面 `!` 的行（当前语料字面 `!` 行只有首行表头 `!!CLEARED`，所有题行都通过）；**不套用菜单复杂度阈值**，因此包含 hard/nightmare 复杂度档行。旧字段名 `available` 即此池。
2. **`officialNormalMenuPool`（官方无叹号 normal 菜单可玩池）**：按 `PuzzleDatabase.GetPuzzles` 的 normal 阈值、shifted index、`includeVanilla`（按该菜单路径 IL）、`demo=false`、`modeFlag=0` 重放得到的 `matching`。旧字段名 `matching` 即此池。游戏菜单的 `!`/`!!` 是菜单难度档（后缀不写入题行名）；normal 档才是玩家无叹号菜单能选到的池。
3. **`selectedManifestPool`（manifest 实际所选池）**：在 `supportedOnly`、`countPerGroup`、`totalBudget` 下真正写入 `groups[].puzzles` 的条数；默认 `supportedOnly=true` 只含 55 种 supported 组合。

Manifest 新增 `feasibility.poolDefinitions`、`feasibility.pairStats`、`feasibility.sn5`，并在每组/每尺寸同时给出 `corpusRawPool`、`vanillaFlagRows`、`officialNormalMenuPool`、`hardMenuPool`、`nightmareMenuPool` 与 `selected`；旧 `available`/`matching` 字段保留兼容。

### 3.2 5–8 × 100 可采齐性（官方 normal 菜单 vs 原始题行池）

全 154 组合 × 4 尺寸 = **616 对**：

- **原始无叹号题行池 `corpusRawPool >= 100`：614/616**。只有 `[H][W']` 7x7=88、8x8=63 原始行不足 100（`rawUnder100=2`）。
- **官方 normal 菜单池 `officialNormalMenuPool >= 100`：604/616**。对应 **149/154 组合四尺寸全满**；**5 个组合、12 个 combo-size 短额**（下表）。其中 10 对是原始行 >=100 但 normal 菜单不足（`rawButNotNormalShort=10`），2 对是上面 `[H][W']` 的原始行不足。
- **`vanillaAffected = 0/616`**：改 `includeVanilla=true` 不会改变任何组合的 official normal 计数（extra 11 已按 IL 设 true，其余组合无 `V;` 行）。
- **`[S][N][@c]` 5x5 口径**：`corpusRawPool=123`，`vanillaFlagRows=0`，`officialNormalMenuPool=23`，`hardMenuPool=100`，`nightmareMenuPool=0`，`manifestSelected=23`（完整默认 manifest）。即 **123 = 23 normal + 100 hard(`!` 档)**；少的 100 条是 hard 复杂度档行（maxAbs=4），不是被 `V;`/`includeVanilla` 排除。**不得把 hard 档 100 条当 normal 无叹号关卡补入，也不得改规则/模式/阈值/`includeVanilla`/叹号来凑 100**；缺口必须如实保留。

| 组合 | 组别 | 5x5 raw / normal / hard | 6x6 raw / normal / hard | 7x7 raw / normal / hard | 8x8 raw / normal / hard |
|---|---|---|---|---|---|
| `[S][L]` | base-plus | 178 / 78 / 100 | 200 / 100 / 100 | 200 / 100 / 100 | 164 / 64 / 100 |
| `[S][N][@c]` | base-plus | 123 / 23 / 100 | 171 / 71 / 100 | 137 / 47 / 90 | 128 / 28 / 100 |
| `[S][K]` | gallery-extra | 197 / 97 / 100 | 200 / 100 / 100 | 200 / 100 / 100 | 168 / 68 / 100 |
| `[B][K]` | gallery-extra | 200 / 100 / 100 | 200 / 100 / 100 | 174 / 74 / 100 | 138 / 38 / 100 |
| `[H][W']` | gallery-extra | 108 / 100 / 8 | 117 / 100 / 17 | 88 / 76 / 12 | 63 / 47 / 16 |

`hard` 仅用于口径核对；nightmare 在本轮短额表中均为 0。其余 149 种在四尺寸 official normal 池均为 100；冻结题库每个组合每尺寸通常 200 行，普通阈值匹配数上限为 100。缺口不得补造，manifest 如实记录 `matchingBeforeTake`、`selected`、`shortfall`。交付的默认完整 manifest 为 220 组（55 supported × 4 尺寸）、21,711 题、214 组满 100、6 组短额（`[S][L]` 5/8、`[S][N][@c]` 4 尺寸）。

### 3.3 解码/runner 支持矩阵与明确 unsupported

复用现有 `game_clue_decoder.js`（`DECODED_RULES` 15 个标签 + `@c`）和 `validateRunnerOptions`，对每种组合用真实冻结行做入口验证：

- **55 种 supported**：基础 49 种中除 `[D][X]` 的 48 种 + 6 种全盘-全盘额外组合 `[C][D] [C][Q] [C][T] [O][Q] [O][T] [Q][T]` + 1 种 `[L][M][@c]`。
  - 其中 53 种四尺寸 100 可采齐；2 种短额：`[S][L]`、`[S][N][@c]`。
- **4 种 runner 明确拒绝（decoder 可读出选项，但 `validateRunnerOptions` 不通过）**：
  - `[D][X]` → `cross+domino`
  - `[M][X][@c]` → `cross+multi`
  - `[M][N][@c]` → `cancellation+multi`
  - `[N][X][@c]` → `cross+cancellation`
- **95 种 decoder 不支持标签**：涉及 `T' D' A H U X' K W' E' # #'` 等未进入 `DECODED_RULES` 的标签；例如 `[Q][#][@c]` → `UNSUPPORTED_MODE`（`unsupported=['#']`），`[U][W]` → `unsupported=['U']`，`[S][K]` → `unsupported=['K']`。

**55 supported 仅表示 decoder + `validateRunnerOptions` 可以接受，不代表证明引擎已有简单证明或已接入 prover；本轮不跑证明搜索。** unsupported 不退回 `[V]`：manifest 的 `unsupported.combinations` 明确列出全部 99 种及原因；`decodeMixedTask` 对 decoder 不支持返回 `ok:false, code:'UNSUPPORTED_MODE', proofBoard:null, fallbackToV:false`；对 runner 拒绝返回 `ok:false, code:'UNSUPPORTED_RUNNER_OPTIONS', unsupported:[...], diagnostic.options` 保留真实选项（如 `multi:true,cross:true`），但 `proofBoard:null`，绝不替换成普通 `[V]`。非组合 `[V]` 行明确返回 `UNSUPPORTED_COMBINATION`。

## 4. 模块 API、manifest 格式与 load/decode 安全边界

文件：`hint-tool/mixed_mode_manifest.js`（复用 `scan_levels.js` 和 `game_clue_decoder.js`；没有复制 1,600 行规则实现）。

- `COMBINATIONS`（154 条注册表：`displayTags`、`rowMetadata`、`tags`、`menuGroup`、`includeVanilla`、`shiftedIndex`、`scopes`）。
- `IL_SETS` / `MENU_MAPPING`（IL 数组与菜单映射、证据方法 token）。
- `buildMixedModeManifest(options)`：
  - `dataPath` 默认冻结题库；默认校验冻结 SHA-256，可显式传 `expectedSourceSha256`。
  - `sizes` 默认 `[5,6,7,8]`；`countPerGroup`（别名 `budgetPerGroup`/`budget`/`maxResults`）默认 100，**任意非负整数**，不是把 100 当上限；`totalBudget` 可选全局预算上限。
  - `supportedOnly` 默认 `true`；`supportedOnly:false`（或 `includeUnsupported:true`）也把 unsupported 组合选入 `groups` 并带 `supported:false` 与原因；`combinations`/`unsupported` 始终审计被选组合。
  - `combos`/`menuGroups` 可筛选；`tier`/`suffix` 只允许 normal/空，`!`/`!!` 明确抛 `BANG_TIER_EXCLUDED`。
  - 输出确定性 JSON（无时间戳/随机数），含 `integrity:{schema:'sha256-canonical-json-v1', sha256}`：对去掉 `integrity` 的 manifest 做递归排序键的 canonical JSON SHA-256，用于快速检测篡改/漂移。
  - `groups[]` 含 canonical `id`、`rowMetadata`、`menuKey`、`aggregateMenuKey`、`galleryKey`、`size`、`difficulty:'normal'`、`tier:'normal'`、`suffix:''`、`bang:false`、`supported/support`、`scopes`、`includeVanilla`、`shiftedIndex`、`requested/allowedByBudget/selected/shortfall/complete`、三池计数、`matchingBeforeTake`、`canFill100`、`selectionParameters`、`puzzles[]`。
  - 每个 `puzzles[]` 条目保留原行 `rawLine`、`lineNo`（与 `parseText` 一致的 0-based 行号，包含首行 `!!CLEARED` 偏移）、`name`、`id`、`size`、`mines`、`vanillaFlag`、`metadata`、`sourceSha256`；不写 `truth`/`solutionSummary`/`evidence`/`targets`。
- `loadMixedModeManifest(path, options)` 的强制校验（任一不符抛带 `.code` 错误，绝不静默接受）：
  1. **来源 hash**：要求 `manifest.source.sha256` 存在且为 64 位十六进制、等于实际数据文件重算 SHA-256；缺失/错误/文件变化均抛 `SOURCE_SHA256_MISMATCH`。还核对 `source.lineCount/puzzleRows/clearedHeader`（若提供）。
  2. **tier 与 `!`**：`manifest.tier` 必须 `name==='normal', suffix==='', bang===false`，`excludedSuffixes` 含 `!`/`!!`；每个 group 必须 `difficulty/tier==='normal', suffix==='', bang===false`，id/菜单键/行标签不得含 `!`，puzzle 的 `rawLine/name/id/metadata/key` 不得含 `!`。违规抛 `BANG_TIER_EXCLUDED`。
  3. **预算**：`manifest.budget.countPerGroup` 必须非负整数，`totalBudget` 为 null 或非负整数（必须存在），`sizes` 为非空 5..8 唯一整数数组，`supportedOnly` 为布尔；负预算/非法尺寸抛 `INVALID_OPTIONS`。`options.verifyLines===false` 直接抛 `INVALID_OPTIONS`，不能关闭校验。
  4. **原行/line/字段**：每条 puzzle 的 `lineNo` 合法且 `lines[lineNo] === rawLine`；用 `parsePuzzleLine` 重新解析并逐项比对 `name/id/size/mines/metadata/vanillaFlag`；`sourceSha256` 必须等于重算来源 hash；`rawLineSha256`（若提供）匹配；`metadata`/`size` 与 group 一致。
  5. **重复任务/组**：重复 `group.id` 抛 `DUPLICATE_GROUP`，重复 `puzzle.key` 抛 `DUPLICATE_PUZZLE`，重复全局 `lineNo`/任务签名抛 `DUPLICATE_TASK`。
  6. **canonical 菜单规则**：`rowMetadata` 必须在 154 组合注册表；逐项核对 canonical `id/group id`、`combo/key/displayTags/tags/menuGroup/menuKey/aggregateMenuKey/galleryKey/includeVanilla/shiftedIndex/scopes/selectionParameters/support`；核对 `manifest.combinations`（若存在）与 `manifest.unsupported`（若存在）的 canonical 154 矩阵字段、support 及顺序；group 顺序必须符合 canonical 组合/尺寸顺序。
  7. **canonical 选择重放**：按冻结题库重新执行普通档 `selectWithGetPuzzles`，核对每组 `pages`、`matchingBeforeTake/selected100/canFill100`、预算顺序 `allowedByBudget`、`selected/shortfall/complete`，并要求 `group.puzzles` 逐项等于 canonical ranked 切片（索引、lineNo、name、id、size、mines、metadata、vanillaFlag、rawLine、key）；因此即使协调替换成另一条**同 metadata 的合法行**（或删掉 integrity 字段）也会被 `MANIFEST_ENTRY_MISMATCH` 拒绝。
  8. **integrity**：若 manifest 带 `integrity`，校验 schema/格式/哈希；不匹配抛 `MANIFEST_INTEGRITY_MISMATCH`。旧版无 `integrity` 的 canonical 合法 manifest 仍可通过上述 1–7 完整重放（返回 `integrityVerified:false, canonicalSelectionVerified:true`）；新构建 manifest 均带 `integrity`。
- `decodeMixedTask(task, options)` 的强制校验（任一失败返回 `ok:false, proofBoard:null, decoded:null, fallbackToV:false` 并带明确 `code`）：
  1. 任务/选项显式检查 `!` 与 tier：`task.tier/difficulty/tierName` 只能是 `normal`，`task.suffix/tierSuffix` 只能为空，`bang/includeBang` 不能为 true，`rawLine/name/id/metadata/key/combo/rowMetadata/menuKey/displayTags` 不得含 `!`；`options` 同样不得传非 normal/`!` 选项；违规返回 `BANG_TIER_EXCLUDED`。负 `countPerGroup/budget/totalBudget` 等字段返回 `INVALID_OPTIONS`。
  2. **来源 hash**：必须由 `task.sourceSha256` 和/或 `options.sourceSha256` 声明，二者都须为合法 64 位十六进制且相互一致，并等于实际来源题库文件重算 hash；缺失返回 `SOURCE_SHA256_REQUIRED`，不一致/伪造返回 `SOURCE_SHA256_MISMATCH`（不再把不可信 hash 回填到 `source`）。
  3. **原行位置**：`task.lineNo` 必须为非负整数且 `lines[lineNo] === task.rawLine`，否则 `TASK_LOCATION_MISMATCH`。
  4. **任务字段**：用 `parsePuzzleLine` 重解析 rawLine；`task.name/id/size/mines/metadata/vanillaFlag/rawLineSha256/key` 若提供必须与解析值一致；`combo/rowMetadata/displayTags/menuKey/groupId/includeVanilla/shiftedIndex` 若提供必须与 canonical 菜单规则一致；不一致返回 `TASK_FIELD_MISMATCH`。
  5. **规则身份与证明边界**：组合必须为 154 注册表成员；decoder options 必须与 `scopes.expectedOptions` 一致；`validateRunnerOptions` 必须通过。成功时 `proofBoard` **只含初始 `rows` 与规则 `options`**（`rulesMetadata/tags/scopes` 为元数据），`evidence:null`、`targets:null`、`truthIncluded:false`、`clueRowsIncluded:false`、`solutionIncluded:false`、`rawLineIncluded:false`；不增加 `solution`/`truth`/`clueRows`/`encoded`/`rawLine` 到 proofBoard。所有拒绝路径 `proofBoard:null`、`decoded:null`、`fallbackToV:false`。
- `collectRealCombinationSamples()`：从新入口采集并解码真实组合样例（见下）；`summarizeManifest` 与 CLI 仍可用。

## 5. 从新入口采集的真实样例与推广例

`collectRealCombinationSamples()` 在普通档按模块确定性选择第一条并解码，产出 3 个真实支持样例 + 2 个明确 unsupported 样例（`dsh-true-plus-data-raw-entries.json` 保留原行）：

| 样例 | 组合/尺寸 | 行号/名称 | 作用域与选项 |
|---|---|---|---|
| base-q-m | `[Q][M][@c]5x5` | line 8829 `[Q][M][@c]5x5-10-9755` | 全局 `Q` + 局部读数 `M` + `@c`；`quad:true,multi:true,coloring:'checker'` |
| extra-l-m | `[L][M][@c]5x5` | line 32873 `[L][M][@c]5x5-10-8687`（`V;` 行） | 两个局部读数 `L`+`M`，无全局约束，`@c`；`liar:true,multi:true,coloring:'checker'` |
| promotion-c-d | `[C][D]6x6` | line 68701 `[C][D]6x6-10-11849` | 两个全局约束 `C`+`D`，无局部读数（保持普通 `V`），无 `@c`；`conn:true,domino:true` |
| unsupported-q-hash | `[Q][#][@c]5x5` | line 36030 `[Q][#][@c]5x5-10-7437` | 解码明确拒绝：`UNSUPPORTED_MODE`，`unsupported=['#']`，无 `[V]` 回退 |
| runner-unsupported-m-x | `[M][X][@c]5x5` | line 43290 `[M][X][@c]5x5-10-12667`（`V;` 行） | decoder 读出 `multi+cross+coloring`，runner 明确拒绝 `cross+multi`，诊断保留真实选项但 `proofBoard:null` |

**改变关键条件的推广例**：从 `base-q-m`（全局 Q + 局部读数 M + `@c`，5x5，`includeVanilla=false`）改到 `promotion-c-d`（两个全盘约束 C+D + 普通读法 V，无 `@c`，6x6，`includeVanilla=true`）。两者都走同一新入口 `collectRealCombinationSamples` → 确定性选择 → `decodeMixedTask`；改变的全局/局部作用域、`@c`、尺寸和 `includeVanilla` 都实际参与选项/选择的校验，不是只改目标或手填结果。

## 6. 给父代理的接入建议

1. **不要按字面 `[+]` 搜题库**：用 `COMBINATIONS` / manifest `groups[]`；行 metadata 带 `[@c]`，菜单显示键不带 `[@c]`。基础 `[+]` 49 种，`[+][#]` 7 种，AddAppendix 11 种（`includeVanilla=true`），gallery 余 87 种；按组选择而不是把 `[+]` 当规则标签。
2. **只消费 supported 或显式处理 unsupported**：默认 manifest `supportedOnly:true` 只含 55 种 supported（53 种四尺寸满 100，2 种短额如实列出）；若需要审计全部 154 种可选 `supportedOnly:false`，但扫描前必须按 `supported` 和 `unsupported` 过滤/报告，绝不把不支持组合当 `[V]` 跑；`supported` 只是 decoder+runner 接受，不是证明能力保证。
3. **预算不用 100 当上限**：用 `countPerGroup`/`totalBudget` 配置任务量；默认 100 只是对齐游戏单次 `GetPuzzles` 调用。冻结普通档匹配数最多 100（数据本身分布），所以实际数据上 budget>100 只会拿到全部匹配；模块没有内部 100 截断，合成 150 匹配数据测试中 budget=120 已选满 120。短额组合（`[S][L]` 等）必须保留 `shortfall`，不能用 hard/`!` 档、`corpusRawPool` 原始行或修改规则/模式/阈值/`includeVanilla` 补造。
4. **三池口径**：报告/UI 明确区分 `corpusRawPool`（如 SN5=123，含 100 条 hard 档）、`officialNormalMenuPool`（SN5=23）、`selectedManifestPool`（默认 23）；`corpusRaw >=100` 是 614/616，`officialNormalMenuPool >=100` 是 604/616，二者不能混称“normal 无叹号可采齐”。`[H][W']` 7/8 是原始行池本身不足（88/63），SN5 5x5 是官方 normal 菜单不足（123 原始中 100 条是 hard 档，`V;=0`）。
5. **保持原行/来源 hash 与证明边界**：manifest 原行只作溯源；`decodeMixedTask` 要求核验来源 hash 与原行 lineNo 后才解码，`proofBoard` 只含初始盘面与规则选项，`evidence:null`。扫描时仍按现有 runner 的逐目标最小 `evidence` 流程生成证明输入；不要从 manifest 的 `rawLine`/解摘要/真值或全盘线索构造证明，也不要扩大每个目标 evidence。
6. **安全加载**：生产/审计请用 `loadMixedModeManifest` 完整校验（禁止 `verifyLines:false`）；保留旧 manifest 时需通过 canonical 选择重放（`integrityVerified:false` 但 `canonicalSelectionVerified:true`），新生成的 manifest 带 `integrity`；任何来源 hash、原行/字段、重复任务、非 normal/`!`、负预算或 canonical 菜单/选池篡改都会被拒绝。
7. **效率**：单次题库解析约 0.4s；全 154 组合的解析、支持探测和 4 尺寸三池审计约 0.6s；load 首次对冻结题库做 canonical 重放约 0.5–1s，进程内按来源 SHA 缓存解析/选择；全量 manifest 因保留 `rawLine` 体积较大，可按需用 `countPerGroup`/`totalBudget`/`combos`/`menuGroups` 裁剪；不要为省体积丢弃原行/来源 hash。

## 7. 正确性、必要性、效率批评与边界

- **正确性**：IL 常量推导的 154 种与冻结题库双规则 metadata 精确相等（0 缺失/0 多出），`@c` 规则 0 例外；菜单键/行标签对应由测试逐组验证；`includeVanilla`、`shiftedIndex`、normal 阈值直接来自 IL 并复用 `scan_levels` 精确重放；三池计数与独立审核一致（616 对：corpusRaw full100=614、officialNormal full100=604、vanillaAffected=0；SN5=123/23/23、V;=0、hard=100）。load/decode 修复后独立探针 `loaderUnsafe=0 decodeUnsafe=0`，9/9 loader 反例、3/3 decode 反例和 bang 任务全部明确拒绝；16 项窄验收继续通过。
- **必要性**：只解决真实缺口（无字面 `[+]`、`[@c]`/菜单组映射、三池计数混淆、原行来源链、load/decode 篡改与重复任务、tier/`!`/负预算边界、明确 unsupported）；模块是现有 parser/selector/decoder 的包装（约 1,900 行，含规则说明、canonical 重放与强校验，不含规则求解实现），没有复制 `mixed_global_rules.js` 的 1,600 行规则实现，也没有修改共享引擎或已有文件。
- **效率**：复用现有 parser/selector/decoder；支持探测仅解码每组合 1 条真实行而非全量证明；canonical 重放按来源 SHA 缓存解析与选择；代价是完整 load 需要重放选池（约 0.5–1s 首次）以及全量 manifest 保留 `rawLine` 的体积，这是溯源与防篡改边界的要求。
- **明确未覆盖**：只验证到 decoder + `validateRunnerOptions` 层面，不声称 55 种 supported 组合在 proof 引擎里都有完整证明能力（本轮不跑证明搜索）；95 种 decoder 标签缺失与 4 种 runner 冲突只明确列出 unsupported，不实现新语义；`#`/`#'` 仅作逐线索局部规则与 `@c` 触发项登记，未做字形统计（避免重复统计 `[#]`）。
- **窄验收命令**：在干净快照根目录运行 `node hint-tool/test_mixed_mode_manifest.js`（仍为 16 项 checks，同一命令），最终行：
  `PASS mixed_mode_manifest (16 checks: 154 legal combos; 149/154 fill normal 5..8 x100; 55 supported, 99 explicit unsupported; 3 decoded samples + 2 explicit unsupported)`。
- 原独立审核探针复核：`node hint-tool/plus_manifest_independent_audit_probe.js --out <dir>` 输出计数 `loaderUnsafe=0 decodeUnsafe=0`（探针内 `verdict:FAIL` 字符串为探针静态字段，其实际 `rejections` 显示全部篡改/反例 `rejected=true`，详见 `dsh-plus-manifest-repaired-report.md` 与 `dsh-plus-manifest-repaired-counterexamples.json`）。
