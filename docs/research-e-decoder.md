# `[E]` 山洞 decoder 接入

本轮在已有 P decoder 上接入 E。文件范围为 `hint-tool/game_clue_decoder.js`、新增 `hint-tool/test_game_clue_decoder_e.js` 与本文，数学语义复用 `eye_core.js`。

## 原生依据与显示值

复用 `/home/cgf/文档/GitHub/14msv-proof-scan-data/external/` 中的既有提取证据，未重新解包或提取。

- `analyzer-minesweeper-solver.json` 中 `MinesweeperSolver.GetClueNumber`（token `0x0600003d`，RVA `0x2ea4`）的原始字符 `I` 分支位于 IL `176–261`。读数从 1 开始，沿四条正交方向前进，遇到第一颗雷或盘边停止，只累加经过的非雷格。
- 同一文件的 `BuildConstraints` 在 IL `2340–2543` 为 `I` 字形构造四向约束。`MinesweeperSolver..cctor` 定义方向顺序为上、左、下、右。
- `analyzer-symbols-tapa.json` 的用户串 `0x70000851` 说明山洞数字表示四方向可见连续非雷格总数，包含线索自身。`0x70000897` 的山洞 2 使用横纵可见数差的绝对值，属于独立的 `[E']`。
- `game-clue-decoder-evidence.json` 已记录原生初始状态、大小写可见性与 `f/F/q/Q` 的约定，本轮直接沿用。

`decodeDisplay` 将 `i/I` 识别为 `cave`，调用 `Eye.clue(truth, N, cell)` 计算实际显示值，再调用既有 `clueCode` 写入行字符串。normal 的 `1..13` 采用现有单字符编码 `1..9,A..D`。

核心的数学范围是 `1..2N-1`，decoder 的现有字符表只到 13。超出字符表的显示值明确抛出 `DECODE_FAILED`，例如无雷的 8×8 山洞读 15。该行为保留 normal 编码边界，不截断数值。`[E']` 未登记为受支持标签，仍抛出 `UNSUPPORTED_MODE`。

## 可见性与选项

`DECODED_RULES` 增加 `E`，`OPTION_KEYS` 与 `buildOptions` 增加布尔选项 `e`。返回结构继续使用 `rows / clueRows / truth / options`。

| 原始字符 | 初始 `rows` | 完整 `clueRows` | `truth` |
| --- | --- | --- | --- |
| `i` | `.` | E 数字字符 | 0 |
| `I` | E 数字字符 | 同一 E 数字字符 | 0 |
| `f` | `.` | `F` | 1 |
| `F` | `F` | `F` | 1 |
| `q` | `.` | `?` | 0 |
| `Q` | `?` | `?` | 0 |

E 线索自身安全，小写线索和安全字形仍为初始未知格。数字与 `?` 都属于已知安全事实。`truth` 用于显示值计算和原始雷面核对，不进入证明证据。

`[E]` 返回 `options.e === true`。`RUNNER_UNSUPPORTED_FLAGS` 在 `snake,p` 后增加 `e`，单独 E 的 runner 检查结果为 `ok: false, unsupported: ['e']`。共享 engine/IHS 接通前仍保留三个拒绝标志。

P/E 与不同数字语义的冲突按同一入口检查。

- 保留 P 与 `multi / liar / wall / cancellation / cross` 的五组冲突。
- 增加 E 与上述五种语义的冲突，并增加 `p+e`。
- 任意标签顺序下，这些组合在 `decodeLevel` 抛出 `UNSUPPORTED_MODE`，`unsupported` 列出冲突选项对。`validateRunnerOptions` 对直接传入的选项对象同样报告冲突。
- `i/I` 必须对应 `[E]`，E 盘混入其他线索字形时抛出 `UNSUPPORTED_CLUE_GLYPH`。该检查包括小写隐藏线索，`f/F/q/Q` 照常处理。P 的字形一致性检查继续保留。

## 代表样本

既有 `/home/cgf/文档/GitHub/14msv-proof-scan-data/scan_manifest.json` 将 E/5–8 记录在 `audit.baseMenu`，尚未加入扫描 `groups`。测试读取 manifest 源文件，复用 `scan_levels.parseFile` 与原生 normal 的 `selectTier`，每个尺寸只解码首个选中代表关卡，同时核对原始记录数与选中数量符合审核条目。

| 关卡 | 全部 E 线索 | 初始可见 E 线索 | 初始已知安全格 | 初始已知雷 | 实际显示范围 |
| --- | ---: | ---: | ---: | ---: | --- |
| `[E]5x5-10-11045` | 8 | 3 | 3 | 0 | 2–7 |
| `[E]6x6-14-8468` | 11 | 2 | 2 | 0 | 2–8 |
| `[E]7x7-20-8218` | 17 | 3 | 4 | 0 | 1–9 |
| `[E]8x8-26-8039` | 23 | 6 | 6 | 0 | 1–11 |

测试的期望值从原始行列字符串计算，将四个向外方向的字符串分别在第一处 `f/F` 截断，再累加长度和线索自身的 1。该核对不调用 core、engine 或生产几何函数，逐格比较实际数字、初始可见状态、全翻开状态、已知雷/安全/未知事实和完整雷面。

## 专项验收

3×3 最小遮挡例在左上角放 `I`，右邻放已知旗 `F`。线索向下看到两个安全格，因此显示 3。将右邻旗后面的格子从隐藏安全 `q` 改成隐藏雷 `f`，完整雷面和全翻开字符发生变化，初始盘面与线索显示 3 保持一致。两个盘面的输入总雷数分别核对。

其他专项覆盖 `I/i` 的相同实际读数和不同初始可见性、1×1 的含自身读数 1、10–13 对应 `A`–`D`、数字自身安全、超出字符表的拒绝、E′ 拒绝、P/E 和五种特殊数字语义冲突，以及不匹配的原始字形。已有 P 专项原样运行，包含其四个真实盘和普通/W/snake 的兼容检查。

执行命令如下。

```bash
node hint-tool/test_game_clue_decoder_e.js
node hint-tool/test_game_clue_decoder_p.js
node --check hint-tool/game_clue_decoder.js
node --check hint-tool/test_game_clue_decoder_e.js
git diff --check -- hint-tool/game_clue_decoder.js
```

全部退出 0。E 专项最终输出 `test_game_clue_decoder_e: all assertions passed (4 native levels + focused synthetic checks)`，P 专项同样通过。未重复全量解码、核心回归或 UI 检查。

## 剩余接入

父代理继续负责 engine/IHS 的 E 约束与候选校验、扫描选项传递和证明接入，完成后统一移除 runner 的 `p/e/snake` 拒绝标志。本轮未修改 core、核心测试、其他研究文档、scan 共享文件或 IHS。
