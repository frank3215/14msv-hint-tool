# 游戏线索编码与解码

本文记录当前安装版 `Minesweeper Variants` 的题库编码、显示计算方式，以及
`hint-tool/game_clue_decoder.js` 的接口与 runner 支持边界。结论来自当前 DLL
的静态 IL，不使用旧版 `docs/14MSV_C_...` 反编译结论，不执行目标程序。

## 当前二进制与证据

当前安装 DLL（从 PCK 按原 MD5 提取）：

| 文件 | MD5 | SHA-256 |
| --- | --- | --- |
| `Minesweeper Variants.dll` | `abfab2d1f1c148c6604941d3155cda29` | `414d459cbe531fc6801fb0df8049ad736c4ebf9671f84525a77c874b5d4ff175` |
| `MinesweeperAnalyzer.dll` | `f6c241cfb0c5d546547af69f6cd37bf2` | `955435a5f1dce288e3a4366f65a51314fd189cda6cacfd7d024afcfb4841e210` |
| `CSPCore.dll` | `3f6369edb2db2818b988cec54517ca01` | `c637b326a722e870d4fe244d2d8e3c46a38517efd06a92adeba5893f5974d3a6` |

当前版本的实际方法名与旧笔记不同。`PuzzleData` 在本版只是数据 DTO，没有
`GetInitialState` 或 `GetNumber`；`MinesweeperAnalyzer.dll` 中也没有
`ConvertTo*` 线索读取方法。实际链路是：

| 程序集 | 类型/方法 | RVA | 作用 |
| --- | --- | --- | --- |
| `MinesweeperAnalyzer.dll` | `MinesweeperSolver..ctor` | `0x2a98` | 识别 `[$]` 纸笔模式、统计雷数、调用 `InitializeColoring` |
| `MinesweeperAnalyzer.dll` | `MinesweeperSolver.InitializeColoring` | `0x29e4` | 初始化颜色数组；`[@c]` 写 `(r+c)%2` |
| `MinesweeperAnalyzer.dll` | `MinesweeperSolver.GetInitialState` | `0x2be8` | 生成游戏初始可见状态 |
| `MinesweeperAnalyzer.dll` | `MinesweeperSolver.CellHasMine` | `0x2e6c` | 判断雷 |
| `MinesweeperAnalyzer.dll` | `MinesweeperSolver.GetClueNumber` | `0x2ea4` | 按原始字符选择普通、乘法、负雷、误差、十字或墙读数 |
| `MinesweeperAnalyzer.dll` | `MinesweeperSolver.GetClueAffectedRegion` | `0x31d0` | 取得读数所看的格组 |
| `MinesweeperAnalyzer.dll` | `TapaTemplate..cctor` | `0x6894` | 生成墙线索的循环连续雷长度及显示串 |
| `MinesweeperAnalyzer.dll` | `Symbols..cctor` | `0x6614` | 规则标签及说明文本 |
| `Minesweeper Variants.dll` | `PuzzleGrid.SwitchPuzzle` | `0x11c40` | 把 `PuzzleData.Content` 写进题板并构造 solver |
| `Minesweeper Variants.dll` | `PuzzleGrid.PaintCell` | `0x12058` | 决定每格实际绘制内容；`T` 改走 `TapaTemplate` |

完整 IL 证据保存于
`/home/cgf/文档/GitHub/14msv-proof-scan-data/external/`：

- `analyzer-minesweeper-solver.json`
- `analyzer-symbols-tapa.json`
- `variants-puzzlegrid.json`
- `variants-puzzle-data.json`
- `analyzer-main-constraint.json`
- `game-clue-decoder-evidence.json`（含方法摘要、256 种墙掩码核对和 52 个
  代表盘测试结果）

## 题库行格式

`all_puzzles_dedup.txt` 每行三列，以 tab 分隔：

```text
[tag1][tag2]NxN-total-seed    encoded    solution-summary
```

- 第一列是关卡名：连续规则标签、方阵边长 `NxN`、总雷数和种子。
- 当前数据的 `N` 为 5、6、7、8，均为方阵。
- 第二列是长度 `N*N` 的逐行编码字符串，行列均为 0-based，格号
  `cell = r*N+c`。
- 第三列是游戏解摘要，解码器和测试均不读取它，也不拿它反推盘面。
- `!!CLEARED` 是文件头，不是关卡。

当前文件共有 146,291 条有效题。当前语料出现 27 种标签 token；仅含本模块已支持
标签的组合有 52 种。

## 基本字符与初始可见性

支持模式下的源字符：

| 源字符 | 含义 | 初始状态 | `clueRows`（全部翻开） |
| --- | --- | --- | --- |
| `f` / `F` | 雷 | `f` 显示 `.`；`F` 显示 `F` | `F` |
| `q` / `Q` | 安全空白 | `q` 显示 `.`；`Q` 显示 `?` | `?` |
| `o/O`、`m/M`、`n/N`、`g/G`、`l/L`、`t/T`、`z/Z` | 线索格 | 小写显示 `.`；大写显示计算后的真实读数 | 计算后的真实读数 |

`GetInitialState`（非 `[$]` 模式）只把 ASCII `a-z` 和 ASCII `1-9` 改成 `#`，
其余字符原样保留。`PaintCell` 对 `#` 画未知格，对 `Q` 画 `?`，对 `F` 画旗，
对大写线索字符画对应读数。

因此：

- `rows` 是初始可见盘面：隐藏小写字符写成 `.`；源 `F` 写成已知雷 `F`；
  源 `Q` 写成已知安全空白 `?`；源大写线索格立即写入其真实读数。
- `clueRows` 是所有格都安全翻开后的真实盘面：雷仍写 `F`，空白安全格写 `?`，
  所有线索格写其真实显示读数，包括初始隐藏的数字。
- 当前语料本身没有大写 `F`；若输入含 `F`，按游戏 `CellHasMine` /
  `GetInitialState` 语义，它是初始已知雷，也是“大写已安全”唯一例外。

## 证明棋盘字符

`clueRows` 和 `rows` 使用工程内证明棋盘的字符约定：

- 普通整数读数 `0..13` 编码为 `0123456789ABCD`；`10..13` 对应 `A..D`。
- 墙线索使用下面的 23 个值，编码为 `012345678abcdefghijklmn`：

| 连续雷长度串（升序） | 值 | 证明字符 |
| --- | --- | --- |
| 无雷 | `0` | `0` |
| 长度 1 至 8 | `1..8` | `1..8` |
| 1、1 | `11` | `a` |
| 1、2 | `12` | `b` |
| 1、3 | `13` | `c` |
| 1、4 | `14` | `d` |
| 1、5 | `15` | `e` |
| 2、2 | `22` | `f` |
| 2、3 | `23` | `g` |
| 2、4 | `24` | `h` |
| 3、3 | `33` | `i` |
| 1、1、1 | `111` | `j` |
| 1、1、2 | `112` | `k` |
| 1、1、3 | `113` | `l` |
| 1、2、2 | `122` | `m` |
| 1、1、1、1 | `1111` | `n` |

游戏屏幕会把墙线索画成用空格分隔的长度串；若串长超过 4，会把第 4 个字符
（下标 3 的空格）替换为换行，例如四个 1 显示为 `1 1\n1 1`。证明棋盘只保存
上表对应的单字符编码。

## 染色与权重

`InitializeColoring` 先创建全 0 的颜色数组，再按规则标签写入：

- 有 `[@c]` 时，`Coloring[r,c] = (r+c) % 2`。
- 没有 `[@c]` 或 `[@s]` 时，所有 `Coloring[r,c] = 0`。
- `[@s]` 在本版使用另一套公式，当前解码器明确拒绝，不猜。

令 `color(r,c)` 为 `[@c]` 下的 `(r+c)%2`，否则为 `0`。当前语料中所有 `[M]`、
`[N]` 组合都带 `[@c]`；游戏菜单也会给 `M`、`N`、`#` 追加 `[@c]`。

定义：

- `plain`：相关格组内雷的数量。
- `multi`：`sum(雷格 * (1 + color))`，即 color 0 的雷记 1，color 1 的雷记 2。
- `neg`：`abs(sum(雷格 * weight))`；没有 `[M]` 时 `weight = 1 - 2*color`，
  有 `[M]` 时 `weight = 1 - 3*color`。
- `base`：有 `[M]` 时为 `multi`，否则为 `plain`。

`[N]` 的两种权重都直接来自 `GetClueNumber` 的 IL lambda，不能把
`[M][N]` 简化成“权重 2 与 1 的差”。

## 线索读取规则

`GetClueAffectedRegion` 对普通线索读取 3×3 邻域（包含中心格）；中心线索格本身
不是雷，所以是否把中心计入求和结果相同。`[X]` 存在时，相关格组改为大十字：
中心加横、竖四个方向距离 1 和 2 的格，边界截断。原始字符 `Z/z` 固定走大十字。
墙 `T/t` 由 `PaintCell` 覆盖为八邻域墙串，不走普通邻域求和。

按 `GetClueNumber` 对原始字符的分支，显示规则如下：

| 原始字符（大写/小写同义） | 游戏真实显示值 |
| --- | --- |
| `O/o` | 相关格组的 `plain` |
| `M/m` | 相关格组的 `multi` |
| `N/n` | 相关格组的 `neg`（遇 `[M]` 用 `1-3*color`） |
| `G/g` | `base + 1` |
| `L/l` | `abs(base - 1)` |
| `Z/z` | 相关大十字格组的 `plain` |
| `T/t` | 八邻域循环连续雷长度串，见上表 |

`G/g` 与 `L/l` 的显示值与 `base` 的差都恰为 1。`L/l` 先做 `abs(base-1)`，
因此 `base=0` 显示 1、`base=1` 显示 0，不是简单写 `base-1`。

## 模式、显示与 options

`decodeLevel` 的输出 `options` 是给 runner 的规则标志：

| 标签 | 游戏语义 | 常用原始线索字符 | 显示/读数 | `options` |
| --- | --- | --- | --- | --- |
| `[V]` | 普通 | `o/O` | 八邻雷数 | 无特殊标志 |
| `[C]` | 八连通：所有雷在八方向连通 | `o/O` | 八邻雷数 | `conn: true` |
| `[D]` | 对偶：雷组成 1×2/2×1 区域，区域不能正交接触 | `o/O` | 八邻雷数 | `domino: true` |
| `[Q]` | 四方：每个 2×2 至少一雷 | `o/O` | 八邻雷数 | `quad: true` |
| `[O]` | 连接：非雷区四连通，雷区连通到题板外 | `o/O` | 八邻雷数 | `outside: true` |
| `[T]` | 无三连：横、竖、斜均不能有三颗连续雷 | `o/O` | 八邻雷数 | `triple: true` |
| `[L]` | 误差：每个线索比真实基数大 1 或小 1 | `g/G/l/L` | `G/g: base+1`；`L/l: abs(base-1)` | `liar: true` |
| `[M]` | 显式多雷：按颜色格权重 1/2 计数 | `m/M` | `sum(1+color)` | `multi: true` |
| `[N]` | 显式负雷：颜色加权差取绝对值 | `n/N` | 无 `M`: `abs(Σ(1-2color))`；有 `M`: `abs(Σ(1-3color))` | `cancellation: true` |
| `[W]` | 墙：连续雷长度串 | `t/T` | `TapaTemplate` 墙串 | `wall: true` |
| `[X]` | 大十字：中心及距离 1、2 的十字臂 | `z/Z`（组合时也可能用 `m/M`、`n/N`） | 相关大十字格组读数 | `cross: true, reach: 2` |
| `[S]` | 蛇：所有雷连通成一条不自接触的蛇 | 随组合规则，常为 `o/O` | 按原始字符分支计算 | `snake: true` |
| `[@c]` | 棋盘格染色 | 修饰符 | `color=(r+c)%2` | `coloring: "checker"` |

组合模式遵循原字符分支：

- `[M][@c]`：`m/M` 用 `sum(1+color)`。
- `[M][N][@c]`：`n/N` 用 `abs(Σ(1-3color))`。
- `[L][M][@c]`：`base=sum(1+color)`，再分别做 `+1` 或 `abs(base-1)`。
- `[M][X][@c]`、`[N][X][@c]`：`m/M`、`n/N` 的格组改为大十字，权重公式保持
  对应模式的定义。
- `[W]` 的 `T/t` 由 `PaintCell` 的 Tapa 分支直接绘制，不使用普通求和；其
  `GetClueNumber` 返回 `Int32.MinValue`，然后被 256 项墙串表替换。

## `decodeLevel` 接口

```js
const {
  decodeLevel,
  validateRunnerOptions,
  assertRunnerOptions,
} = require('./hint-tool/game_clue_decoder.js');

const { rows, clueRows, truth, options } = decodeLevel({
  id,
  encoded,
  N,
  total,
});
```

输入：

- `id`：完整关卡名，例如 `[M][N][@c]7x7-20-10015`。
- `encoded`：题库第二列原始编码。
- `N`：方阵边长；必须等于 `id` 中的 `NxN`。
- `total`：总雷数；必须等于 `id` 雷数且等于 `truth` 中的 1 的数量。

输出：

- `rows: string[]`：初始可见盘面。
- `clueRows: string[]`：全部翻开后的真实盘面，含 `?`、`F` 和隐藏数字揭开后的
  显示字符。
- `truth: Uint8Array`：全长 `N*N`，雷为 1、其余为 0。它仅用于 runner 核对
  `total`、确认安全格/雷格和模拟揭开；不进入 prover 的 evidence。
- `options`：本关规则标志对象。非十字模式省略 `reach`；非 `[@c]` 模式省略
  `coloring`。

模块只调用 `engine.js` 的字符编码/格组辅助函数，不调用 prover，也不读取题库
第三列。对被拒绝的标签，模块抛出 `error.code === "UNSUPPORTED_MODE"`，并把
`unsupported` 数组挂在 error 上，不会降级成 `[V]`。

## Runner 支持校验

`decodeLevel` 能正确解码 `[S]` 的显示值，但生产 runner 没有把 `snake_proof.js`
接入 IHS、`engine.js`、`proof_search.js` 或公共证书路径。因此调用方必须：

```js
const check = validateRunnerOptions(decoded.options);
if (!check.ok) {
  // 记录 check.unsupported 并跳过，不把 snake 当成普通 V
}
// 或让 assertRunnerOptions(decoded.options) 抛出 UNSUPPORTED_RUNNER_OPTIONS
```

当前 `validateRunnerOptions` 的明确拒绝规则：

1. `snake: true` 永远不支持，返回 `unsupported: ["snake"]`。
2. `multi: true` 或 `cancellation: true` 必须同时有 `coloring: "checker"`。
   游戏在没有 `[@c]` 时颜色全 0，而当前 runner 的权重路径固定按棋盘格奇偶
   计算；若直接运行会改变线索含义，因此返回
   `multi-without-checker` / `cancellation-without-checker`。
3. 以下互斥组合由当前 `ihs.js`、`engine.js`、`proof_search.js` 或证书校验器
   拒绝：
   - `wall + multi`、`wall + liar`
   - `cancellation + multi`、`cancellation + liar`、`cancellation + wall`
   - `cross + multi`、`cross + liar`、`cross + wall`、`cross + cancellation`、
     `cross + domino`
4. `coloring` 只接受 `"checker"`；`reach` 只接受整数 `2`。
5. 非对象/未知选项返回 `ok: false` 和 `invalid-options`。

当前语料 52 个已解码标签组合中，有 10 个被 runner 校验明确拒绝：
6 个含 `[S]` 的组合，以及 `[D][X]`、`[M][N][@c]`、`[M][X][@c]`、
`[N][X][@c]`。这些关的显示仍可被 `decodeLevel` 正确解码，但不能交给当前
runner 当普通模式执行。

## 明确不支持的标签

当前题库出现但解码器不支持的标签：

| 标签 | 游戏含义/不能支持的原因 |
| --- | --- |
| `[#]`、`[#']` | 彩虹：每格另带子规则，整盘标签不足以唯一还原每格规则 |
| `[A]` | 无马：对马步位置加约束，当前没有对应解码/runner 路径 |
| `[B]` | 均衡：行列雷数均衡，不是当前支持的线索/全局规则集合 |
| `[D']` | 战舰：1×n/n×1 区域，规则不同于 `[D]` |
| `[E]`、`[E']` | 山洞及其差额变体，读数格组不同 |
| `[H]` | 无横向：禁止横向相邻雷 |
| `[K]` | 骑士：马步位置读数 |
| `[P]` | 墙 2：显示连续雷组数，不是 Tapa 长度串 |
| `[T']` | 必三连：要求某方向存在三连，语义与 `[T]` 相反 |
| `[U]` | 一元：雷不能互相接触 |
| `[W']` | 墙 3：显示最长连续雷长度，不是完整墙串 |
| `[X']` | 小十字：只读距离 1，不能按大十字处理 |

游戏 `Symbols.RuleDesc` 中还定义、但当前去重语料未出现的标签也全部拒绝：
`[@s]`（粗斜线染色）、`[$]`（纸笔模式，`GetInitialState` 全填 `#` 且小写
字符按雷处理）、`[LR]`（隐式离心）、`[S']`（多蛇）。

任何不在 `V,C,D,Q,O,T,W,L,M,N,X,S,@c` 中的标签都会得到
`UNSUPPORTED_MODE`，不会按普通 `[V]` 猜测。

## 验证记录

使用 Node 24 和当前安装 DLL 的静态 IL 证据完成了以下检查：

- 当前语料所有 52 个“仅含受支持标签”的标签组合，各取首条代表盘：
  - `truth` 的雷数与 `id`、`total` 一致；
  - `rows`、`clueRows` 的长度和初始可见/全翻开字符逐格符合
    `GetInitialState` 与 `PaintCell` 语义；
  - 每个线索格与独立按 IL 公式计算的值一致；
  - `[L]`/`[L][M][@c]` 的显示值与基数差恰为 1，并覆盖 `base=0 -> 1`、
    `base=1 -> 0` 的情形；
  - `[M]`、`[N]`、`[M][N]`、`[L][M]` 的颜色权重逐格一致；
  - `[X]`、`[M][X]`、`[N][X]` 的大十字格组逐格一致；
  - `[W]`、`[S][W]` 等墙线索与 256 种八邻域掩码的 `TapaTemplate` 规则全部
    一致。
- 代表性不支持标签（`[E]`、`[#][@c]`、`[X']`、`[W']`、`[D']`、`[K]` 及合成
  `[$]`、`[@s]`、`[S']`）均抛出 `UNSUPPORTED_MODE`。
- `[S]` 的 `options.snake` 为 `true`，`validateRunnerOptions` 返回
  `ok: false, unsupported: ["snake"]`，`assertRunnerOptions` 抛出
  `UNSUPPORTED_RUNNER_OPTIONS`。
- 合成无 `[@c]` 的 `[M]`、`[N]` 按游戏 IL 正确显示，但 runner 校验分别明确
  报 `multi-without-checker`、`cancellation-without-checker`。

测试结果、IL 方法锚点和样本 id 保存在
`/home/cgf/文档/GitHub/14msv-proof-scan-data/external/game-clue-decoder-evidence.json`。
未对 146,291 条题做全量、随机或 UI 扫描；只验证了支持集合内全部标签组合的
确定性代表盘和上述规则级检查。
