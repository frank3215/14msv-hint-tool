# `[P]` 墙 2 decoder 接入

本轮在 `hint-tool/game_clue_decoder.js` 接入 P 原生标签、字形与显示值，并新增专项测试。数学核心沿用 `wall2_core.js`。本轮的文件范围为该 decoder、`hint-tool/test_game_clue_decoder_p.js` 和本文。

## 原生依据

复用 `/home/cgf/文档/GitHub/14msv-proof-scan-data/external/` 的已提取证据，未重新解包或提取。

- `analyzer-symbols-tapa.json` 的 `Symbols.RULE_TAPA2` 为 `[P]`，`Symbols.CHAR_TAPA2` 为 `S`。用户串 `0x700007b1` 说明数字标示周围八格的连续雷组数。
- `analyzer-minesweeper-solver.json` 中 `MinesweeperSolver.BuildConstraints`（token `0x06000042`，RVA `0x4e68`）的 `S` 分支在 IL `1440–1896`，通过八邻雷掩码读取 `TapaNumberCount`。
- `variants-puzzlegrid.json` 中 `PuzzleGrid.PaintCell`（token `0x060001ca`，RVA `0x12058`）的 `S` 分支在 IL `1215–1269`，绘制连续雷组数。
- `game-clue-decoder-evidence.json` 已记录现有 decoder 的初始可见性、旗子、安全格及完整雷面约定。本轮沿用这些约定。

P 的显示值为 `0..4`。越界位置为空，无雷为 0，满环八雷为 1。`decodeDisplay` 直接调用 `wall2_core.clue(truth, N, cell)`，随后使用现有 `engine.clueCode(value, false)` 写成单字符 `0`–`4`。

## 解码与拒绝行为

`DECODED_RULES` 增加 `P`，`CLUE_GLYPHS` 将 `s/S` 识别为 `wall2`，`OPTION_KEYS` 与 `buildOptions` 增加布尔选项 `p`。`decodeLevel` 保持原有返回结构 `rows / clueRows / truth / options`。

| 原始字符 | `rows` 初始盘面 | `clueRows` 完整盘面 | `truth` |
| --- | --- | --- | --- |
| `s` | `.` | P 数字 `0`–`4` | 0 |
| `S` | P 数字 `0`–`4` | 同一 P 数字 | 0 |
| `f` | `.` | `F` | 1 |
| `F` | `F` | `F` | 1 |
| `q` | `.` | `?` | 0 |
| `Q` | `?` | `?` | 0 |

`[P]` 关卡返回 `options.p === true`。所有线索自身安全；小写安全字形仍是初始未知格，只有翻开后才写入数字或 `?`。`truth` 只用于计算实际显示值和核对完整雷面，不进入证明证据。

`RUNNER_UNSUPPORTED_FLAGS` 保留 `snake` 并增加 `p`。单独的 P 解码成功后，`validateRunnerOptions` 返回 `ok: false, unsupported: ['p']`；`assertRunnerOptions` 抛出 `UNSUPPORTED_RUNNER_OPTIONS`。这些标志由父代理在 engine/IHS 接通后统一调整。

P 与 `multi / liar / wall / cancellation / cross` 的冲突在两处明确处理。

- 解码阶段根据标签检查，任意顺序的 `[P]` 与 `[M]/[L]/[W]/[N]/[X]` 组合都抛出 `UNSUPPORTED_MODE`，`unsupported` 中列出冲突选项对。
- `RUNNER_INCOMPATIBLE_FLAGS` 登记这五对选项。直接校验 `{p:true, multi:true}` 等选项对象时，同样报告冲突。

当前 `options.p` 对整盘线索使用同一种读数。为避免字形和该选项不一致，`s/S` 缺少 `[P]` 标签，或 `[P]` 盘混入其他线索字形时，抛出 `UNSUPPORTED_CLUE_GLYPH`。`f/F/q/Q` 照常处理。这一检查只作用于 P 相关盘面，已有其他模式的解码流程保持原样。

## 真实样本与专项验证

使用已有 `scan_manifest.json` 的 `audit.baseMenu` 中 P/5–8 条目。该 manifest 当前没有 P 的扫描 `groups`，因此复用 `scan_levels.parseFile` 与 `selectTier`，按 manifest 源文件和菜单 `includeVanilla` 条件重现 normal 选择；每个尺寸只解码首个选中代表关卡。测试同时核对记录数等于 manifest 的 `available`，选择数量等于 `normal.selected`。

| 代表关卡 | 全部 P 线索 | 初始可见 P 线索 | 初始已知安全格 | 初始已知雷 |
| --- | ---: | ---: | ---: | ---: |
| `[P]5x5-10-8092` | 11 | 7 | 7 | 0 |
| `[P]6x6-14-9301` | 15 | 9 | 11 | 0 |
| `[P]7x7-20-11538` | 20 | 12 | 15 | 0 |
| `[P]8x8-26-12022` | 23 | 11 | 15 | 0 |

测试从原始 `f/F` 生成独立完整雷面，对八邻环在空位处切开后数连续雷串，不调用 core 或 engine 作为期望值。逐格核对 `truth`、`rows`、`clueRows`、已知雷/安全/未知事实、P 线索数量与每格真实读数。

合成盘补充四个真实代表盘没有覆盖的条件。

- 角落两颗雷之间有空格，读数为 2，同时验证 `S/s/F/f/Q/q` 的初始可见性。
- 满环八雷读 1，并分别验证 `S` 初始可见与 `s` 初始隐藏。
- 无雷读 0，交替四雷读 4，均使用现有数字字符编码。
- 五种特殊数字语义的双向标签冲突、runner 选项冲突和字形不一致均被拒绝。

兼容检查只复用已有 decoder 的普通、W 与 snake 代表行为，保留 snake 的 runner 拒绝。不重复已有的 52 个标签组合审核，也未运行全量解码、UI 或扫描回归。

执行命令如下。

```bash
node hint-tool/test_game_clue_decoder_p.js
node --check hint-tool/game_clue_decoder.js
node --check hint-tool/test_game_clue_decoder_p.js
```

三条命令均退出 0。专项测试最终输出 `test_game_clue_decoder_p: all assertions passed (4 native levels + focused synthetic checks)`。

## 剩余接入

父代理负责 engine/IHS 中的 P 约束和候选检查、扫描选项传递及后续证明接入，并在实际支持就绪后统一移除 runner 的 `p` 拒绝标志。本轮没有增加 E，也没有修改 scan 共享文件、数学核心、核心测试或核心研究文档。
