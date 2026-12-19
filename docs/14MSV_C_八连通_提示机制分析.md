# 14 Minesweeper Variants：`[C]` 八连通关卡的提示是怎么算出来的

分析对象：Steam 版 `14 Minesweeper Variants.app`（macOS，2026-05-23 版本，Godot 3.4.3 Mono 导出）。
工具链：REA（`rea-agents` 7.1.0 CLI，`inspect-artifact` / `extract-artifact`）+ `ilspycmd` 8.2 反编译 + 直接调用原 `MinesweeperAnalyzer.dll` 的 .NET 小测试程序。

## 0. 结论速览

- `[C]` 在内部就是**一条代价为 1 的全局约束**：把整张棋盘当成图（每个格子是顶点，八邻接——横、竖、两条对角——是边），要求所有 `isBomb == true` 的顶点（雷格）在图中连通。规则文本："八连通：雷在八方向上连通"。
- 底层是一个文本协议 CSP→SAT 求解器 `libcsugar.dylib`（MiniSat），`[C]` 以 `(graph-active-vertices-connected V E b… 边端点…)` 形式传入，由专门的传播器 `Minisat::ActiveVerticesConnected` 处理。
- 玩家按"提示"时，`Player.GetHints → MinesweeperAnalyzer.ExplainStep` 做的是：先用**全部已知约束**算出当前局面所有"必定格"（hintCells），再用**隐式命中集（implicit hitting set）+ 加权的 `SolveLocalMaximal`** 搜索一组**总代价最小**的约束子集（普通数字线索各 1；`[C]` 1；总雷数 `[R]` 为 `(剩余雷数-1)/4+1` 且带 `[R>=4]…` 前置链），使得只用这组约束就能推出至少一个必定格；最后输出这组约束（如 `(0,1):1`、`[C]:1`）和只靠它们就能推出的格（如 `(1,1)!`）。
- 游戏端 `ShowHints` 把 `"...:cost"` 画成线索/规则高亮（`[C]:1` 高亮 `[C] 八连通` 规则标签），把 `"(x,y)!"` 画成格上的 `!`。开启"弱提示"时只显示线索与规则高亮，不显示结论格。
- 题库每行第三列（如 `2x4,1x7,-2x1`）不是提示本身，而是离线用同一套 `ExplainStep`（`updateState=true` 反复推进至解完）生成的 `StepwiseAnalyze` 摘要（代价×步数），供选关/难度使用。实测完全复现。

---

## 1. REA 做了什么

```bash
# 检查（Godot PCK v1 / 引擎 3.4.3 / 316 个成员）
node .../rea-agents/scripts/rea.mjs inspect-artifact ./game.pck --detail summary \
  --evidence_output ./pck-evidence.json --json

# 解包到工作区
node .../rea-agents/scripts/rea.mjs extract-artifact ./game.pck \
  --output-root "$PWD/extracted" --json
```

- `inspect-artifact` 识别出 `format: "godot-pck"`，引擎 3.4.3，316 个成员（其中 71 个 `.import` 资源）。
- `extract-artifact` 解出 316 个文件；关键产物：
  - `work/extracted/.mono/assemblies/Release/Minesweeper Variants.dll`（游戏 UI/流程）
  - `work/extracted/.mono/assemblies/Release/MinesweeperAnalyzer.dll`（**提示/分析算法**）
  - `work/extracted/.mono/assemblies/Release/CSPCore.dll`（约束建模与 csugar 封装）
  - `work/extracted/puzzle/all_puzzles_dedup.txt`（146,291 关；`[C]` 开头的 14,000 关）
- 原生求解器 `libcsugar.dylib`（712 KB，x86_64+arm64）**不在 PCK 里**，在
  `14 Minesweeper Variants.app/Contents/Libraries/libcsugar.dylib`。
- REA 文档（`docs/godot-pck.md`）说明其 PCK 能力只做容器检查/提取，不做脚本字节码解码或程序集反编译，所以用 `ilspycmd` 分别反编译 3 个 DLL，输出在 `work/decomp/`。

## 2. 关卡数据格式

`all_puzzles_dedup.txt` 每行形如：

```
[C]5x5-10-10073	fOqOfOfffoqofoqfqfOoffoqo	2x4,1x8,-1x1,-2x1
```

- 第 1 列 `[C]5x5-10-10073`：`PuzzleData` 按 `-` 拆成 `MetaData=[C]`、`SizeX=5`、`SizeY=5`、`MineCount=10`、编号 `10073`。
- 第 2 列 25 个字符，行优先写入 `char[SizeX, SizeY]`（下标 `(x,y)` = 第 x 行第 y 列）：
  - 小写 `f`=暗雷、`q`=暗空格、`o`=暗数字线索；大写 `O`=开局已翻开的数字线索、`Q`=已翻开的空格。
  - `GetInitialState()` 把所有小写字母与 `'1'..'9'` 变 `#`（未知），其余原样保留。
- 第 3 列是 `StepwiseAnalyze` 离线算出的提示摘要，格式 `代价x步数`（见 §6）。

## 3. `[C]` 的约束定义

`work/decomp/analyzer/MinesweeperAnalyzer.decompiled.cs`：

```csharp
// MinesweeperSolver.BuildMetaConstraints，第 1353 行
if (MetaInfo.Contains("[C]"))
    list.Add(new Constraint(Graph.ActiveVerticesConnected(isBomb, diagonalConnected: true), "[C]"));
```

- `Constraint` 默认 `Cost = 1`、无 `Prerequisite`。
- 规则常量与文案：`RULE_OCTOCONNECT = "[C]"`（第 2104 行）、`RuleDesc["[C]"] = "八连通：雷在八方向上连通"`（第 2213 行）；游戏内中文翻译为"八连通 | 所有雷的区域是连在一起的（对角相邻也算连接）"。
- 同一批 `BuildMetaConstraints` 里还有普通数字线索 `(x,y)`（`BuildConstraints`，每个 3×3 邻域内提示值的和）以及总雷数 `[R]`（`AddBombCountConstraint`），它们与 `[C]` 一起参与求解。

`work/decomp/csp/CSPCore.decompiled.cs`：

```csharp
// Graph.GridGraph，第 829 行：顶点 = 所有格子；边 = 右、下、右下、右上 → 八邻接无向图
// Graph.ActiveVerticesConnectedImpl，第 860 行：
//   operands = [顶点数 V, 边数 E, isActive[0..V-1], 每条边的两个端点...]
new BoolExpr(Op.GRAPH_ACTIVE_VERTICES_CONNECTED, list)
```

对 `[C]5x5-10-10073` 实际打印出来的约束：

```
(graph-active-vertices-connected 25 72 b0 b1 … b24 0 1 0 5 0 6 1 2 1 6 1 7 … )
```

语义：活跃顶点集（`b = isBomb[x,y]`，即所有雷格）必须在上述图中连通（单个连通分量）。5×5 的八邻接图有 25 个顶点、72 条边。

## 4. 约束怎么交给求解器

`CSPCore` 把变量转成 `(bool b0)`、`(int i3 lo hi)` 这样的 S-表达式文本，经 `[DllImport("csugar")] Call(query)` 交给 `libcsugar.dylib`。csugar 是基于 MiniSat 的 SAT/CP 求解器；`GRAPH_ACTIVE_VERTICES_CONNECTED` 不是普通 CNF 子句，而由专门传播器处理：

```
csugar::Converter::ConvertGraphConstraints
Minisat::ActiveVerticesConnected::{initialize, propagate, calcReason, undo, buildTree}  (graph_solver.cpp)
```

协议里的几个"求解模式"（`CSPSolver`）：

| 调用 | 查询后缀 | 含义 |
|---|---|---|
| `FindAnswer` | `?` | 找一个模型 |
| `SolveIrrefutably` | `#b…`（answer keys） | 找出这些变量中取值已被**所有模型唯一确定**的那些 |
| `SolveLocalMaximal` | `#b…` + `$-2` | 局部极大模型（用于剪枝解释集） |
| `FindAnswers(N)` | `$N` | 枚举最多 N 个模型 |

## 5. 提示（Hint 按钮）的完整流程

### 5.1 入口

`work/decomp/game/Minesweeper Variants.decompiled.cs`：

```csharp
// Player.GetHints，第 6134 行起
var analyzer = new MinesweeperAnalyzer.MinesweeperAnalyzer(Grid.Solver.RawProblem, Grid.Solver.MetaInfo);
explain = analyzer.ExplainStep(Grid.State, explain: false, verbose: false,
            solveAll: false, maxClues: -1, updateState: false, Grid.UseMineCount).GetEnumerator();
// 下一次提示若还在 Step 内：explain.MoveNext()
```

`explain` 枚举器被缓存在 `Player` 上。`Grid.UseMineCount` 为真时允许使用总雷数 `[R]` 约束（普通模式下默认为真）。

### 5.2 `ExplainStep` 第一步：算"必定格"

```csharp
// MinesweeperAnalyzer.ExplainStep，第 288 行
char[,] array = state.Clone();
if (solver.SolveIrrefutably(array, vanillaOnly: false, useMineCount) == 0)
    throw new Exception("Cannot proceed!");
```

- `BuildSolver` = `BuildEmptySolver`（已翻开格：`F` 固定为真，其余固定为假）+ `BuildConstraints`（数字线索）+ `BuildMetaConstraints`（`[R]`、`[C]` 及其它变体规则）。
- `SolveIrrefutably` 找出所有必定格并在副本 `array` 上模拟翻开。
- `hintCells` = 这一步新确定的暗格列表 `(x, y, 是否为雷)`。

### 5.3 第二步：最小代价解释搜索

`BuildConstraintSolver`（第 181 行）在 CSP 里为每条约束加一个开关变量 `useC[i]`，为每个 hintCell 加一个 `useCell[k]`：

- `useC[i] -> constraints[i].Exprs`。对 `Op.GRAPH_ACTIVE_VERTICES_CONNECTED` 的约束（`[C]` 就是）不能直接这么写，而是调用：

  ```csharp
  solver.Ensure(Graph.GraphImply(useC[i], boolExpr));
  ```

  `Graph.GraphImply`（CSPCore 第 874 行）把图扩成 `V+1` 个顶点、`E+V` 条边：多出来的顶点 V 连向所有原顶点，其活跃条件为 `~useC[i]`。
  - `useC = false`：顶点 V 活跃且连接一切 → 必连通，约束被"关掉"；
  - `useC = true`：顶点 V 不活跃 → 恢复真正的雷格八连通要求。
- 依赖：`useC[i] -> useC[prereq]`（如 `[R]` 依赖 `[R>=4]` 链）。
- 目标格：`useCell[k] -> (isBomb[cell_k] != 该格实际值)`。

随后是**隐式命中集迭代加深**：

1. `initMCS = {全部约束}`；`hitSetSize = 1`。
2. 元求解器变量：`constraintHit[i]`、`cellHit[k]`（`CountTrue() == 1`，每次只解释一个结论格）。
   - 每个 MCS 组：`FoldOr(组内 constraintHit / cellHit)`（必须命中）；
   - 权重和：把 `constraintHit[l]` 重复 `Cost[l]` 次，要求 `CountTrue() == hitSetSize - 1`；
   - 约束依赖同样加到 `constraintHit` 上。
   - 不可满足 → `hitSetSize++` 重试（`maxClues >= 0 && hitSetSize > maxClues+1` 时提前 `yield break`）。
3. 可满足时把选中的约束在带开关的 CSP 中 `Ensure(useC[i])`，调用 `SolveLocalMaximal` 剪掉冗余（找到局部极大可满足集）；当所选子集确实能迫使目标格时：
   - 新建 `solver3`：`BuildEmptySolver(state)` + hintCells 作为 answer keys + **只** `Ensure` 选中约束的表达式，再 `SolveIrrefutably()`；
   - `yield return` 字符串数组：每条选中约束 `"{Name}:{Cost}"`，每个被推出的格 `"({x},{y})!"`；
   - 设 `maxClues = hitSetSize - 1`，记录新 MCS（未选中的约束、未被推出的格）继续循环。
4. 因此：**代价和越小越先被搜到**。普通数字线索和 `[C]` 都是代价 1；`[R]`（总雷数）代价为 `(num-1)/4 + 1`（`difficultyScaler=4`，`costLimit=4`），`num` 是剩余未标雷数；还带 `[R>=4]`、`[R>=8]`… 前置链（`AddBombCountConstraint`，第 930 行）。所以"1 个数字 + `[C]` 就能推出一格"会优先于动用总雷数。

`StepwiseAnalyze` 之后把每步代价和累加：`sum = Σ Cost`，若该步含 `[R]` 或 `[R>=` 开头的项则记 `-sum`，最后按 key 降序拼成 `2x4,1x7,-2x1` 这样的第三列。

### 5.4 提示怎么画

`ShowHints`（游戏反编译第 6106 行）解析 `cores`：

- `"(x,y):1"` → `HintCells.Add((x, y, "{clue}"))`：高亮线索格（`HintColor2`）。
- `"[C]:1"` → `(-1, n, "[C]{clue}")`：在规则标签列表里按前两个字符 `"[C"` 匹配，高亮 `[C] 八连通` 那一行。
- `"(x,y)!"` → `(x, y, "!")`：在格子上画 `!`（`HintColor`）。
- `ShouldDisplayHintCore`（第 6092 行）：`weakHints` 开启时只保留**不以 `!` 结尾**的项 → 只高亮用到的线索/规则，不标出结论格。
- 再次按下按钮：若 `explain == null` 且界面上已有提示 → 清空；否则从当前 `Grid.State` 重新 `ExplainStep`。

## 6. 实测（直接调用原 DLL）

测试程序在 `work/harness/`：引用解包出的 `CSPCore.dll`、`MinesweeperAnalyzer.dll`，加载 app 自带的 `libcsugar.dylib`，模拟 `GetHints` / `StepwiseAnalyze`。

**示例 1：`[C]5x5-10-10073`（初始局面，首次提示用到 `[C]`）**

```
fOqOf      #O#O#
Offfo      O####
qofoo  →   #####
fqfOo      ###O#
ffoqo      #####
```

```
--- Hint press #1 ---
  (0,1):1      ← 第 0 行第 1 列那个已翻开线索（显示 3）
  [C]:1        ← 八连通规则
  (1,1)!       ← 推出的格（实际是雷）
```

人工核对：只保留线索 `(0,1)=3` 与 `[C]`（其余线索、总雷数都不用），在 `2^21` 种布雷里穷举，共 162,108 种满足；它们全部都有 `(1,1)` 为雷，其它 20 个暗格不唯一 → 与输出的 3 个 core 完全对应。

**示例 2：`[C]5x5-10-10045`（初始局面）**

```
  (2,1):1
  (2,3):1
  (2,4):1
  [C]:1
  (1,2)!
  (2,2)!
  (3,2)!
```

**示例 3：`[C]5x5-10-10034` 的第三列 `2x4,1x7,-2x1` 用 `StepwiseAnalyze` 完整复现**

```
2x4,1x7,-2x1
----
(4,1):1;(3,1)!;(3,2)!;(4,0)!;(4,2)!
(1,2):1;[C]:1;(0,2)!
(0,2):1;(0,1)!;(0,3)!;(1,1)!;(1,3)!
(0,3):1;(0,4)!;(1,4)!
(1,3):1;[C]:1;(2,2)!
(1,2):1;(2,2):1;(3,3)!
(3,3):1;[C]:1;(2,3)!;(4,4)!
(2,2):1;(2,1)!
(1,3):1;(2,4)!
(2,4):1;(3,4)!
(3,3):1;(4,3)!
[R]:1;[C]:1;(0,0)!;(1,0)!;(2,0)!
```

最后一步含 `[R]`，代价和 2 记作 `-2`；总计 4 步代价 2、7 步代价 1、1 步 `-2` → `2x4,1x7,-2x1`，与题库第三列逐字符一致。

## 7. 关键文件位置

| 内容 | 路径 |
|---|---|
| REA 仓库 | `rea/` |
| PCK 副本 / 检查结果 | `work/game.pck`、`work/inspect-summary.json`、`work/pck-evidence.json`、`work/extract-result2.json` |
| REA 解包产物 | `work/extracted/` |
| 反编译源码 | `work/decomp/analyzer/MinesweeperAnalyzer.decompiled.cs`、`work/decomp/csp/CSPCore.decompiled.cs`、`work/decomp/game/Minesweeper Variants.decompiled.cs` |
| 复现提示的测试程序 | `work/harness/Program.cs` |

复现命令示例（在 `work/` 下）：

```bash
dotnet harness/bin/Debug/net8.0/harness.dll extracted/puzzle/all_puzzles_dedup.txt "[C]5x5-10-10073" 1
dotnet harness/bin/Debug/net8.0/harness.dll extracted/puzzle/all_puzzles_dedup.txt "[C]5x5-10-10034" 0 stepwise
```

---

## 附：`SolveIrrefutably` 的运作方式（C# 封装 + libcsugar 原生算法）

### C# 层

1. `MinesweeperSolver.SolveIrrefutably(state, vanillaOnly, useMineCount)`（`MinesweeperAnalyzer.decompiled.cs:1831`）
   - `BuildSolver(state, explain:false, vanillaOnly, useMineCount)`：`BuildEmptySolver` 用单元约束固定已翻开格（`F` 为真，其余为假），叠加 `BuildConstraints`（数字线索）与 `BuildMetaConstraints`（`[R]`、`[C]` 等）；`AddAnswerKey(isBomb)` 把所有格子设为答案键。
   - `solver.SolveIrrefutably()`（CSPCore）→ 假则抛 `"The problem is inconsistent!"`。
   - 遍历 `state[i,j] == '#'` 且 `((BoolVar)isBomb[i,j]).Solution.HasValue` 的格子，调用 `Click(state, i, j, value)`（雷→标 `F`，安全→翻开），返回本次点击的格数；一个都没有就返回 0（`ExplainStep` 据此抛 `"Cannot proceed!"`）。
   - `GetAllIrrefutably`（2059 行）不修改 state，只返回 `(x,y,是否雷)` 列表（"超级无猜"模式用它显示所有可确定格）。
2. `CSPCore.Solver.SolveIrrefutably()`（`CSPCore.decompiled.cs:1397`）→ `CSPSolver.SolveIrrefutably(IsAnswerKey)`（725 行）→ `SolveSingleBlocked(isAnswerKey, "")`：
   - 拼文本查询：变量 `(bool b0)…` + 约束 + 最后一行答案键 `#b0 b1 …`（`BuildAnswerKeys`）；`RunSugarBlocked` 再追加 `"\n?\n"`，`Call(query)` → `libcsugar.dylib`。
   - 返回 `unsat` 时把所有变量 `Solution = null` 并返回 false；否则逐行解析 `name value`（`b12 true`、`i3 2`），**只有出现在输出行里的答案键**会得到 `Solution`，其余保持 `null`（= 未被证明唯一）。

### 原生 `SolveIrrefutably`（arm64 反汇编 0x27a0–0x3cf0 + 直接调库实验验证）

1. 先 `IntegratedCSPSolver::Solve()` 求出一个模型 M0；把每个答案键在 M0 里的值记入两张候选表（`map<string,bool>` 与 `map<string,int>`）。
2. 循环（每轮是一次完整 SAT 求解）：
   - 对候选表里每个键 k 构造"k 与 M0 值不同"的表达式：bool → `(xor k M0[k])`；int → `(!= k M0[k])`。
   - 用一个大 `or`（无操作数的 `or` 即 false）把它们包成 `OR_{k∈剩余候选}(k ≠ M0[k])`，`AddConstraint` 追加到求解器（约束累积），`Solve()`。
   - **UNSAT**：不存在任何模型能在任一剩余键上与 M0 不同 ⇒ 这些键在所有模型里恒等于 M0 值（不可反驳）。输出 `sat`，再逐行输出 `name value`。
   - **SAT**：新模型 M1 至少在一个剩余键上 ≠ M0；把所有与 M0 取值不同的键从候选表删除（已被反例证明不唯一），值未变的保留，继续循环。
   - 候选表清空后 `or()` 为 false → UNSAT → 输出 `sat` 且无行（没有任何键被强制）。
3. 正确性要点：留在表里的键在整个过程中始终等于 M0[k]；若某剩余键 k 真的存在反模型，该模型必然满足此前每一条 OR 约束（k 在此前每一轮都属于"未变"集合），所以累积约束不会漏掉反例；循环结束时 OR 不可满足，剩余键才被判定为唯一值。
4. 复杂度：一次 `SolveIrrefutably` = 最多（答案键数 + 1）次 SAT 调用。

### 直接调库实验（`work/rawcs/`）

| 查询（省略变量声明） | 输出 |
|---|---|
| `(or b0 b1 b2)` + `#b0 b1 b2` | `sat`（无行 → 都不唯一） |
| `(and b0 b1)` + `#b0 b1` | `sat` / `b0 true` / `b1 true` |
| `(or b0 b1)`、`(not (and b0 b1))` + `#b0 b1`（解为 10/01） | `sat`（无行） |
| `(or b0 b1)`、`(or (not b1) b0)` + `#b0 b1`（仅 b0 恒真） | `sat` / `b0 true` |
| `(int i0 0 3)`、`(>= i0 2)`、`(<= i0 2)` + `#i0` | `sat` / `i0 2` |
| `(and b0 (not b0))` + `#b0` | `unsat` |

另外 `CSPSolver` 的另两种查询：`FindAnswer`（`?`）只取一个模型；`SolveLocalMaximal` 在答案键行后加 `$-2`；`FindAnswers(N)` 用 `$N` 枚举。

---

## 附二：SAT / UNSAT 是怎么判定的

调用链（全部在 `libcsugar.dylib` 中，符号名来自 `nm`，流程来自 arm64 反汇编）：

```
SolveIrrefutably(...)             // 0x27a0
  └─ IntegratedCSPSolver::Solve() // 0x24e74
       ├─ Converter::Convert(bool)        // 分析约束、准备编码
       ├─ ICSP::Propagate()               // 预处理传播
       ├─ Simplifier::Simplify(bool)      // 化简
       ├─ Encoder::Encode(bool)           // 生成 CNF 子句 + 非子句约束对象
       ├─ Solver::Solve(bool)             // 0x2c1d4
       │    ├─ Minisat::Solver::newVar(...) × n
       │    ├─ Minisat::Solver::addClause_(...)        // 普通子句
       │    ├─ Minisat::Solver::addConstraint(...)     // ActiveVerticesConnected 等专用传播器
       │    ├─ Minisat::Solver::simplify()  // 返回 false ⇒ UNSAT
       │    └─ Minisat::Solver::solve_()    // 返回 lbool：l_True(0) / l_False(1) / l_Undef(2)
       └─ Mapping::Retrieve(...)          // 把 SAT 模型还原成 CSPAnswer（CSP 变量值）
```

- 编码：布尔变量直接进 CNF；整数变量用 order encoding（`x≤k` 各一个 SAT 变量，由 `Encoder::EncodeIntVar/EncodeLinearLe/EncodeLinearLeLiteral...` 生成）；`graph-active-vertices-connected` 不转 CNF，而是作为 `Minisat::Constraint` 子类 `ActiveVerticesConnected` 挂到 MiniSat 上（`initialize / propagate / calcReason / undo`），由它检查活跃顶点连通性并在冲突时给出解释子句。
- 搜索：MiniSat 的标准 CDCL —— `search()` 里 `pickBranchLit()` 决策、`propagate()`（二 watched literal + 专用传播器）传播、冲突时 `analyze()` 学 1-UIP 引理并回跳（`cancelUntil`）、重启、`reduceDB()` 删引理。
- **SAT**：`solve_()` 找到一组完整赋值，使所有子句与所有传播器都满足，返回 `l_True(0)`，`csugar::Solver::Solve` 读取模型生成 `CSPAnswer`。
- **UNSAT**：`simplify()` 返回 false，或 `solve_()` 最终在决策层 0 推出冲突（`search()` 返回 `l_False`）—— 完整 CDCL 搜索穷尽所有分支且无模型；`csugar::Solver::Solve` 对 `l_True` 之外的结果返回空答案，`IntegratedCSPSolver::Solve` 把 `CSPAnswer` 的 sat 标志（首字节 bit0）置 0。
- 输出文本：
  - `?`（`FindAnswer`，`CSPSolver.Solve`）→ `s SATISFIABLE` + `a b0\ttrue` 行，或 `s UNSATISFIABLE`；C# 用 `array[0].Contains("UNSATISFIABLE")` 判断。
  - `#…`（`SolveIrrefutably` / `SolveSingleBlocked`）→ 首行 `sat`（后跟 `name value` 行）或 `unsat`；C# 用 `array[0].Contains("unsat")` 判断。
  - 补充：`FindAnswers(N)` 用 `ans 0` … `$` … `unsat` 的枚举流格式。
- 在 `SolveIrrefutably` 里，"`OR(剩余键 ≠ M0)` 这次 `Solve()` 返回 UNSAT" 就是"不存在任何模型能改动任何剩余键"的证明，因此剩余键全部不可反驳。

---

## 附三：连通在计算时如何刻画

### 1) 语义层：一张固定的无向图 + 一组活跃文字

- `[C]` 的图由 `Graph.GridGraph(SizeX, SizeY, diagonalConnected: true)` 一次性静态生成：顶点 = 全部格子（`i*width+j`），边 = 横、竖、两条对角；5×5 时 V=25、E=72（横 20 + 竖 20 + 对角 32）。
- 约束表达式：`(graph-active-vertices-connected V E act_0 … act_{V-1} u_1 v_1 u_2 v_2 …)`，其中 `act_k = isBomb[x,y]`。语义 = 满足 `act_k = true` 的顶点集合在 G 中诱导子图**连通**（等价于存在一棵覆盖所有活跃顶点的生成树；单个/零个活跃顶点视为连通）。
- 解释模式（`useC` 开关）下用 `GraphImply(useC, expr)`：在图上加第 V 个顶点，连向所有原顶点，其活跃文字为 `~useC`。`useC=false` 时它活跃 → 图必连通（约束失效）；`useC=true` 时它不活跃 → 恢复真实连通要求。仍是同一张静态图 + 一个额外活跃文字，不改语义。

### 2) 编码层：不展开成 CNF，而是专用传播器

`csugar::Converter::ConvertGraphConstraints` 把该表达式转成 `GraphLiteral`（`ExprType` 为 `graph-active-vertices-connected`），`Encoder::EncodeGraphLiteral` 生成 `csugar::ActiveVerticesConnectedConstraint`，其 `Emit()` 调 `Minisat::Solver::addConstraint(new Minisat::ActiveVerticesConnected(lits, edges))`。它不是子句，而是 `Minisat::Constraint` 的子类（Theory/惰性传播器），提供 `initialize`（登记受影响的变量）、`propagate(Solver&, Lit)`（传播/报冲突）、`calcReason`（解释）、`undo`（回跳时恢复）。

### 3) 传播器内部状态（`Minisat::ActiveVerticesConnected`）

- `lits[0..V-1]`：每个顶点的活跃文字；顶点状态 `state[v] ∈ {0 未知, 1 活跃(lit 真), 2 不活跃(lit 假)}`。
- 邻接表 `adj[v]`（由边集构造）；每次 `propagate` 只重算"被本次赋值触及的顶点所在连通分量"。
- `buildTree(v, parent, root)`：在"未判定为不活跃"的顶点诱导子图上做 DFS，等价 Tarjan 算法，算出每个顶点的
  `tin[v]`（先序时间戳）、`parent[v]`、`root[v]`（连通分量根）、`low[v]`（经回边能到的最小祖先 tin）、`sub[v]`（子树中**活跃**顶点数）。
- 三个标量：`activeCount`（活跃顶点总数）、`conflict` 相关字段（+0xec/+0xf0）、`timer`（+0xe8）。

### 4) 传播规则（`propagate` 反汇编 0x26ce4–0x27208）

1. 把本次被赋值文字对应的顶点状态刷新（真=1、假=2）。
2. `activeCount == 0` → 直接返回（无约束可推）。
3. 对每个"未访问且非不活跃"顶点调用 `buildTree`：
   - 若某个分量 `sub[root] >= 1`（含活跃顶点），记为活跃分量；若出现**第二个**活跃分量 → 冲突（活跃顶点被不活跃顶点隔开，不可能再连通），返回 0，冲突字面量交给 `calcReason` 生成解释子句。
4. 若恰有一个活跃分量且 `activeCount >= 2`，对每个未知顶点 i：
   - `root[i] != 活跃分量根` → i 不在活跃分量的"未满足"连通块内，i 若活跃必断开 ⇒ **传播 `¬lits[i]`**（强制不活跃）。
   - `root[i] == 活跃分量根`：令
     `w = (活跃总数 - sub[i]) + Σ_{j 为 i 的树孩子, low[j] < tin[i]} sub[j]`，
     并统计 `c = #{ i 的树孩子 j : low[j] >= tin[i] 且 sub[j] > 0 }`。
     直观：若把 i 设为不活跃，图在 i 处分裂成若干部分——"i 的子树之外 + 能经回边绕过 i 的孩子子树"（含有 w 个活跃顶点）以及每个 `low[j] >= tin[i]` 的孩子子树（其中 c 个含活跃顶点）。含活跃顶点的部分数为 `(w > 0 ? 1 : 0) + c`；若 > 1，i 必须是活跃顶点才能把活跃顶点连通 ⇒ **传播 `lits[i]`**（强制活跃）。
5. 冲突/传播的原因由 `calcReason(solver, p, out)` 归纳为若干文字（活跃的边界顶点、不活跃的隔断顶点），MiniSat 把它当引理学习并回跳；`undo` 在 `cancelUntil` 时逆向恢复状态。

### 5) 为什么这仍然给出正确的 SAT/UNSAT

- 传播器只在**逻辑上必然**的情况下强制文字或报冲突（每条规则都有割点/分量论证），不猜测；未被传播的顶点保持未知，由 MiniSat 正常分支决策。
- 搜索是完备的：若存在活跃顶点连通的模型，某个分支会到达它（传播器不会再删掉可行解）；若不存在，CDCL 在有限分支后于决策层 0 推出冲突返回 `l_False`，即 UNSAT。
- 因此 `[C]` 的连通性在计算中表现为：**静态图 + 活跃文字 + 基于 DFS low-link/子树活跃计数的割点与不可达剪枝 + 冲突解释子句**，而不是流变量或传递闭包编码。

---

## 附四："检查员"查不出来的时候怎么办

- `ActiveVerticesConnected::propagate` 是 **sound but incomplete** 的传播器：它只做必然推断（多活跃分量→冲突；分量外未知点→强制不活跃；割点→强制活跃）。其余情况直接返回 1（"不表态"），不报错、不阻塞。
- 典型沉默场景：`activeCount == 0`；`activeCount == 1`（代码里剪枝分支要求恰一个活跃分量且 `activeCount >= 2`，主动跳过）；活跃点与未知点混在一起、没有割点结构。这些都只是"没提前剪枝"。
- 推进靠 MiniSat：被传播文字导致新赋值 → 解算器逐个调用该约束的 `propagate(solver, lit)` 唤醒它重算；否则正常分支决策给下一个未知格赋值。所有变量都被赋值时，`state` 全为 1/2，DFS 直接给出定论：活跃点单分量（该模型满足约束）或 ≥2 分量（立即冲突 → 学习引理、回跳）。
- 因此"查不出来"不会产生错误答案：可能的多搜分支由 CDCL 穷尽兜底，正确性 = 传播器的可靠性（不说错话） + MiniSat 搜索的完备性（不放过任何解）；最坏复杂度仍是指数级（SAT 的固有性质），但棋盘 5×5–8×8、且剪枝很强，实际很快。

---

## 附五：ExplainStep 如何验证"一组证据能推出某格"

- 判据：证据集 S 能推出格 c 取真实值 v ⇔ 只保留 S 的约束（其余线索/规则一律不用，不作数）时，所有合法布雷里 c 都取 v ⇔ `S ∧ (c ≠ v)` 无解（UNSAT）。
- 搜索（`BuildConstraintSolver`）：给每条约束一个开关 `useC[i]`（`useC[i] → C_i`，图约束用 GraphImply），给每个候选结论格一个 `useCell[k]`（`useCell[k] → isBomb[cell_k] ≠ 实际值`，即"坚持这格是反的"）；元求解器（hitting-set + 代价，见正文 §5.3）挑出一组开关候选 `list2`，把它们 `Ensure` 进带开关的 CSP 后用 `SolveLocalMaximal` 试探。
- 最终验证（真正决定输出什么）：`ExplainStep` 不直接相信开关求解器的结论，而是另起一个干净求解器 `solver3`：
  1. `BuildEmptySolver(state)`：只保留"已翻开格不是雷 / 已插旗格是雷"这些盘面事实，其余格未知；
  2. 只把 `list2` 里选中的约束的原始表达式 `constraints[i].Exprs` 逐条 `Ensure` 进去（不加未选中的线索、总雷数或 `[C]`；`[C]` 是原始图约束，不带 GraphImply 的额外顶点）；
  3. 把全部 `hintCells`（第一步用全知识算出的必定格）`AddAnswerKey`；
  4. `solver3.SolveIrrefutably()` → 返回"在仅 S 下所有模型都同值"的那些格，逐个输出 `({x},{y})!`（`updateState` 时还据此翻格）。
- 于是输出分两部分：`Name:Cost` 来自候选证据 `list2`；`(x,y)!` 是"小黑屋"里用 S 独立复验出来的结论格。若 S 其实推不出任何 hintCell，solver3 就没有带值的键，不会产出 `!` 行。
- 例：`[C]5x5-10-10073`，S = {线索 (0,1)=3, `[C]`}。小黑屋里只有：翻开格非雷、这一个线索、八连通；给 (1,1) 假设"安全"与 S 合取 → UNSAT；`SolveIrrefutably` 输出 `(1,1)` 唯一，故 `(1,1)!`。（穷举 2^21 种布雷，满足该线索+八连通者 162,108 种，(1,1) 全为雷。）

---

## 附六：SAT 是 NP 完全问题，为什么这里算得很快

- NP 完全 = 最坏情况无已知多项式算法，不代表每个具体实例都难。这里实例"小 + 紧 + 有结构"。
- 规模：5×5 仅 25 个 `isBomb` 布尔、8×8 仅 64 个；对比暴力枚举 `C(64,26) ≈ 6.0×10^17` 种布雷不可行。但约束多（每条数字线索切掉大量摆法、`[R]` 总雷数、`[C]` 全局连通），解空间被切得碎、传播强、冲突浅，CDCL 学到的 1-UIP 引理能一次排掉指数多分支。
- CDCL 工程：watched-literal 单元传播、VSIDS 分支、冲突分析学习、非时序回跳、重启、子句库清理、`Simplifier` 预处理；`SolveIrrefutably` 每轮只追加一条 `OR(key≠M0)` 约束，SAT 模型通常秒得，最后的 UNSAT 因累积约束强也在浅层完成。
- 专用传播器：`[C]` 不走 CNF 展开，靠 `ActiveVerticesConnected` 的 DFS/割点剪枝提前定值、提前报冲突。
- 实测（Mac arm64，dotnet 8 进程内，含 C# 开销；`harness bench`）：
  - 首次提示（150 关全成功，0 失败）：5×5 平均 17.1 ms（中位 14.7）；6×6 25.0 ms；7×7 51.0 ms；8×8 84.0 ms（中位 73.8，p95 171.8，max 247.3）；`[C][T]8x8` 85.9 ms；`[C][X]8x8` 69.5 ms。
  - 整局 `StepwiseAnalyze` 从空盘解到完（40 关）：5×5 0.19 s；6×6 0.57 s；7×7 1.15 s；8×8 3.29 s（中位 3.13，max 6.2）。
  - 游戏运行时不跑整局分析：按一次提示只算一步（~0.02–0.09 s）；题库第三列是离线生成的。
- 并非"总能快"：最坏仍指数级；尺寸增大、变体组合更弱约束（或进入随机 SAT 相变区）会显著变慢（8×8 整局已到秒级）。

---

## 附七：提示理解工具（`hint-tool/`）

- 入口：`hint-tool/index.html`（纯静态、离线；同目录 `engine.js` CDCL/MaxSAT、`templates.js` 字形模板、`sample.js` 内嵌示例截图数据 URL、`assets/sample.png`）。
- 流程：
  1. **截图解析**（Canvas 像素）：按"长白线 + 细线"检测网格线与 N×N（自适应白度阈值 220→110）；按底色/字形分类每格：橄榄底+浅黄字=高亮线索（约束）、绿底=提示目标格、黑底黄旗=旗(已知雷)、白/灰数字=已翻开线索（白=清晰、灰=淡化）、灰 `?`=问号安全格、空=未知；数字用 NotoSans-ExtraBold 渲染的 24×24 模板做归一化 IoU 识别（示例 72 个含字形格全对）；棋盘上方橄榄色长条=高亮规则条，裁缩略图并对条首 `[C]`/`[R]` 标签字形 OCR（识别不确定默认按 `[C]`，可下拉改正）。
  2. **限制盘面**：只把高亮线索与高亮规则（`[C]` 八连通 / `[R]` 总雷数）作为约束；已翻开格=安全、旗=雷、`?`=安全作为可选盘面事实（默认开）；点格子循环 无→雷→空（右键反向），作为硬事实；`校对解析结果` 区可改任意格的解析类型/数字。
  3. **CNF / MaxSAT**（`engine.js`）：
     - 线索 `Σ邻域 x = k`：枚举 `(k+1)` 子集负子句（at-most）+ `(m-k+1)` 子集正子句（at-least）；
     - `[R]` 总雷数：Sinz 顺序计数器 at-most-K / at-least-K；
     - `[C]`：最小下标雷为根 + T=N²-1 层可达性 `R[t][v]`（约 4.2k 变量 / 4.1 万子句，N=8），`x_v → R[T][v]`；
     - SAT 内核：CDCL（两 watched literal、1-UIP 学习、非时序回跳、重启、VSIDS、默认极性 true）；
     - MaxSAT：按限制数 k=m→0 枚举子集并剪掉已知 UNSAT 超集，首个可满足层给出全部最优满足子集与见证盘面；每子集独立求解，结果与暴力一致（3×3 连通/线索编码穷举 0 mismatch）。
  4. **显示**：`最多满足 k / m 条限制`（全部可满足/冲突徽标）、所有最优子集 chips（点击切换到见证盘面：雷=黄"雷"、安全=·、橄榄框=约束线索格）；提示框给出目标格与"反例测试：把目标格标为空"按钮。
- 示例截图（`[C]8x8-26-11624` 专家模式）实测结果：解析出 2 条高亮线索 `(1,0)=3`、`(1,4)=3` + `[C]` 八连通，目标格 `(1,1)`；初始 `3/3` 一致（唯一子集 3 条全满足）；点"反例测试"把 `(1,1)` 标为空后 → `2/3`，最优子集 3 个：`{(1,0)=3,(1,4)=3}`、`{(1,0)=3,[C]}`、`{(1,4)=3,[C]}`；再加 `[R]=26` 成 4 条 → 初始 `4/4`，反例下 `3/4`（3 个最优子集）。计算耗时约 80–160 ms/次。
- 见证盘面同步显示提示信息：高亮线索格保留橄榄底与数字、提示目标格保留绿框 `!`（底色区分见证中雷/安全），见证盘面用 `⚑`（深黄底）标出截图原有的旗/已知雷，与推演出的 `雷` 区分，信息栏统计“共 N 颗雷，其中 ⚑ 原有旗 x 颗、雷（见证推演）y 颗”；见证盘面计算 `[C]` 雷区块（8 连通分量）：多于 1 块时用不同底色区分并在信息栏写明“雷分成 k 块 — A（x 颗）、B（y 颗），互不相邻”，单块则标“连成 1 块”；见证信息栏追加“提示证据 → 目标格；见证中该格为雷/安全”一行；截图中已知空白的格子仍显示原数字或 `?`，右下角加 `×` 角标表示已知空白（见证盘面与标注盘面一致；标注盘面随“载入盘面已知事实”开关显隐）。
- 局限：自动解析针对示例同款深色主题与清晰网格截图；其它主题/严重裁切会走"空盘 + 手动校对"路径（可手动设高亮线索/规则）。见证盘面只要求满足所选子集与事实，未纳入的约束（如总雷数）不限制它（因此可能是 42 颗雷之类合法但极端的模型）。

---

## 附八：无提示盘面的自动提示计算（hint-tool）

- 场景：截图只有盘面与顶部白色规则行（无橄榄色高亮线索/规则条、无绿色 `!`），如 `[C]8x8-26-11624` 进度中盘面。
- 规则识别：无橄榄色规则条时，回退 OCR 棋盘上方的白色规则文字行（`[R] 總雷數: 26` / `[C] 八連通…`）：连通域 + 24×24 模板匹配 `C/R/数字`（阈值 0.78，规则字母须在行首前 4 个字形内；`R` 行右侧第一段连续数字为总雷数），得到 `[C]` 与 `[R]=26`；盘面线索 10 格、旗 4、问号 3。
- 自动计算（`engine.js: computeHint`，复刻游戏 `ExplainStep` 的简化版）：
  1. 候选证据 = 全部已翻开数字线索（代价 1）+ `[C]`（代价 1）+ `[R]`（代价按 `(num-1)/4+1`，仅低成本搜索不使用）；
  2. 先算 backbone：把线索+`[C]` 编码（4.2k 变量/4.1 万子句）后，用一个增量假设求解器（`SatSolver.solveAssume`，保留学习子句、假设按决策层重新应用）逐个翻转暗格，UNSAT 者为“所有合法布雷同值”的必然格；本盘面仅 `(2,3)=安全`、`(3,5)=雷`；
  3. 按代价从小到大枚举候选子集 S，用 `S ∧ (必然格取反)` 是否 UNSAT 判定 S 能否推出该格；跳过自身矛盾的 S；
  4. 实测本盘面：代价 1/2 无解，代价 3 找到与游戏原 Analyzer 完全一致的提示——证据 `(1,4)=3 + (2,6)=4 + [C] 八连通` → `(3,5) 必为雷`（47 次 backbone + 约 254 次子集检验，约 2.1 s；原 .NET Analyzer 同结果）。
- 页面交互：截图无高亮线索且无 `!` 时自动触发（也可点“自动计算提示”）：把证据线索格标为橄榄色高亮、目标格标绿色 `!`，提示框追加“自动计算提示：证据… → 目标格 必为雷/安全”；反例按钮按目标格结论方向标记（结论雷→标空；结论安全→标雷）；目标格结论来自 `computeHint` 的 `targets`。示例盘面应用后限制集 = 2 条高亮线索 + `[C]` + `[R]=26`，MaxSAT 得 4/4；做反例后 3/4（3 个最优子集）。
- 交互优化：标注点击（棋盘格、反例按钮、清空标注）改为先立即渲染新状态并显示“正在重新计算…”，35ms 后再执行 SAT/MaxSAT，结果返回后刷新；`solveMax` 按 (facts, constraints) 缓存结果，来回切换相同局面命中缓存（实测点击响应 ~30ms；4 约束重算 ~1s，缓存恢复 <0.1s）。

---

## 附九：给定局面枚举"可能提示"（按目标格保留各自最小代价证据）

- 定义修正：不只看全局最小代价的一条提示，而是先求当前局面全部可推出格（必然格 / backbone），再对**每个目标格分别求其最小代价证据**；目标格不同则全部保留。
- 引擎：`engine.computeHint(..., {perCell:true})` 在 backbone（线索+[C] 下逐个翻转验证）后按代价 k=1..4 枚举线索/[C] 子集，对每个子集检查能否推出各必然格；某格首次被推出时的 k 即其最小代价，记录该证据并继续找其余目标格；返回 `{backbone, hints:[{cell,value,cost,evidence}], unfound, cost, maxCost, stats}`。
- 示例盘面 `[C]8x8-26-11624`：可推出格 2 个，各自最小代价均 3：
  - #1 `(1,4)=3 + (2,6)=4 + [C]` → `(3,5) 必为雷`（与游戏原 Analyzer 首条一致）
  - #2 `(1,4)=3 + (3,4)=3 + [C]` → `(2,3) 必为安全`
  枚举耗时约 3–4 s（backbone ~1.5s + 子集搜索 ~2.3s）。
- 界面：提示框下新增「可能提示」列表，标题显示可推出格总数与有最小代价提示的数量；每项显示证据、目标格及必然值、最小代价，可点击切换应用到盘面（立即更新高亮与 `!`，异步重算 MaxSAT）；默认应用枚举到的第一条（游戏同款提示）。若盘面已有匹配的提示，则保留选中而不改动盘面。

---

## 附十：本地原生求解后端（用原游戏 CSP 内核，解决 JS 穷举太慢）

- 问题：JS 版 `perCell` 在 14 线索局面需 ~20–47s 且阻塞主线程，拖图后浏览器长时间无响应。
- 方案：新增本地 HTTP 服务 `hint-tool/backend/`（C# .NET 8，`HintServer.csproj`），直接引用原游戏的 `CSPCore.dll` 并 P/Invoke 原 app 自带的原生求解库 `libcsugar.dylib`（MiniSat + 专用连通传播器），不自己写 SAT。
- 接口：`POST http://127.0.0.1:8765/hint`，请求为纯文本（`N`、`CONN`、`TOTAL`、`GRID` 各行：`.`未知、数字线索、`?`问号、`F`旗）；响应 `OK ms m backbone`、`H cost targetCell targetVal clue:cell:val... / conn`、`U cell val`、`DONE ms`。
- 后端算法（原生求解器上复刻原 Analyzer 思路）：
  1. 用 `CSPCore.Solver` + `Graph.ActiveVerticesConnected(isBomb,true)`（[C]）、线索求和 `IntArray1D(neighbor.Cond(1,0)).Sum()==v` 建约束；事实固定已翻开格/问号/旗；
  2. 全体线索+[C] 求模型，再逐个暗格翻转求 UNSAT 得到全部必然格（backbone）；
  3. 每个必然格用**隐式命中集（IHS）**逐轮找最小代价证据：用当前反例模型收集违反的约束集合，求最小命中集 S，检测 `事实 ∧ ¬目标格 ∧ S`：UNSAT 则 S 即该格最小代价证据（最少线索/[C] 条数）；SAT 则加入新反例模型继续，直到 UNSAT。
- 实测新截图 `[C]8x8-26-11624`（14 线索、5 旗、3 问号）：服务端 ~1.3–4.4 s 返回全部 14 个可推出格各自的最小代价提示（代价 3–7）；首条为代价 3：`(2,3)=3 + (2,5)=3 + [C] → (2,2) 必为雷`（JS 旧版 20s+ 且阻塞）。前端改为 `fetch` 异步调用，等待期间页面可交互（fetch 中 `evaluate` 1ms），完成后应用 #1 并展示可点击列表；若服务未启动会给出启动提示，不再在前端卡死。
- 启动：`hint-tool/backend/start_backend.sh`（或 `dotnet hint-tool/backend/bin/Release/net8.0/HintServer.dll 8765`）；已在后台运行于 8765 端口。`[R]` 总雷数目前未作为自动枚举证据（与原 JS 版一致），仅用于前端 MaxSAT 验证。

---

## 附十一：用 JS 复刻 C# 的 IHS 逻辑并测速

- 新增 `hint-tool/ihs.js`（`computeHintsJs`）与 `hint-tool/bench_ihs_js.js`：严格按 `backend/Program.cs` 的 `ComputeHints` 流程复刻——backbone 逐个翻转 + 每目标格隐式命中集（违反集→`MinHittingSet` 迭代加深→检测/反例循环，上限 300 轮），候选顺序与输出协议一致；仅 SAT 内核换成 `engine.js` 的 JS CDCL + CNF 编码（线索精确基数、`[C]` 根+分层可达编码：8×8 约 4224 变量 / 4.87 万子句）。
- 测试盘面 `[C]8x8-26-11624`（14 线索、5 旗、3 问号；与 C# 计时同盘面 `/tmp/hint_c.txt`）：
  - C# 原生后端：SAT 调用 **1677** 次，每格 IHS 迭代 `129,87,114,139,157,34,104,131,142,87,113,89,158,136`（合计 1620），总耗时 **0.78–1.04 s**（约 0.5 ms/次）。
  - JS 复刻：SAT 调用 **1467** 次（backbone 42 次），每格迭代 `156,117,83,78,118,54,96,106,118,83,85,103,101,112`（合计 1410），总耗时 **29.4–30.4 s**，其中解题 29.85 s、拷贝子句仅 0.55 s（约 20 ms/次）。
  - 结果一致：14 个提示的代价、目标格、必然值完全相同（代价 3,4,5×8,6×3,7）；13 条证据逐 token 相同，仅首条在多个同代价最小证据中选了另一组（JS 给 `clue:8:3 + clue:12:3 + conn`，C# 给 `clue:10:3 + clue:12:3 + conn`），已用原生后端（把 clue 10 改成 `?` 后再测）验证 JS 那组同样推出 `(2,2) 必雷`、代价 3——是反例不同导致的平局取舍，非逻辑分歧。
- 结论：同算法下 JS 轮数甚至略少，慢 ~30 倍全部来自**单次 SAT 调用**（20 ms vs 0.5 ms）：`[C]` 的 4.2k 变量/48.7k 子句 CNF 编码（无原生传播器）+ JS 求解器每次决策线性扫描全部变量 + 纯 JS 监视表传播。
- 后端 `Program.cs` 新增统计行 `S <SAT调用总数> <各目标格迭代数>`（`SolveCalls` 计数），前端解析忽略未知行不影响；服务已重新编译并在 8765 重启。

---

## 附十二：同一目标的多个替代提示（/alts）与 (2,2) 的两种最小证据

- 问题：`[C]8x8-26-11624` 当前盘面中，`(2,2) 必为雷` 能否只由 `(2,1)=3 + (2,3)=3 + [C]` 推出？页面此前只显示一条最小证据，无法回答。
- 结论：**不能**。`/alts` 枚举出 `(2,2)` 最小代价 3 的证据只有两组：
  1. `(2,1)=3 + (2,5)=3 + [C]`
  2. `(2,3)=3 + (2,5)=3 + [C]`
  JS 求解器还给出一个具体反例：满足已知事实、`(2,1)=3`、`(2,3)=3`、`[C]` 且 `(2,2)` 为空的完整盘面存在（仅保留这两条线索时 backbone=0，没有任何格被强迫）。
- 后端：`Program.cs` 新增 `POST /alts`（请求在 `GRID` 前加 `TARGET <cell> <val>`、可选 `COST <k>` / `LIMIT <n>`）：按 k 递增枚举候选 k 子集 S，保留 `S ∧ ¬目标值` UNSAT 且 `S` 自身 SAT 的子集，输出 `OK ms k total shown` + `A cost cell val tokens...` + `DONE ms`。实测 `(2,2)`（代价 3，455 子集）194 ms；代价 4/6/7 分别约 0.7s / 5.0s / 9.0s（C(15,7)=6435 子集），结果可缓存。
- 前端：`index.html` 在提示列表当前应用的提示下方增加「同一目标的替代提示」框，自动请求 `/alts` 并列出全部最小代价证据，点击可换用（高亮线索与证据同步切换）；用 Playwright + 系统 Chrome 验证：`(2,2)` 显示 2 条，当前为 `(2,3)+(2,5)+[C]`，可切换到 `(2,1)+(2,5)+[C]`，无控制台错误。测试脚本 `hint-tool/test_alts_ui.js`。

---

## 附十三：纯 JS 能否复刻 C# 的 `[C]` 传播器？（理论传播原型试验）

- 结论：能复刻，不是 JS 语言限制。C# 层本身不做 `[C]` 推理，它把约束交给原生 C++ MiniSat 的 `ActiveVerticesConnected`；纯 JS 复刻需要把 JS CDCL 改造成支持理论传播（lazy clause generation），而非只喂 CNF。
- 原型实现：
  - `hint-tool/theory_conn.js`：`makeConnTheory(N)` 在部分赋值上做 `G\R` 连通分量判断，实现三条规则——活跃雷分属多个分量→冲突；非空活跃时分量外未知格→强制安全；`|A|≥2` 时割点→强制雷；返回前提文字（true literals）作为理由。
  - `engine.js` `SatSolver`：新增可选 `this.theory`，`_propagate()` 布尔传播到定点后调用 `theory.propagate(this)`；推出的文字生成惰性子句 `[lit, -premises...]` 入子句库并以该子句为 reason 入队；冲突生成 `[-premises...]` 交给原 1-UIP 分析；理论无状态、回溯无需 undo。默认 `theory=null` 不影响原有行为（前端 MaxSAT 回归通过）。
  - `ihs.js`：`computeHintsJs(..., {propagator:true})` 不再编码 `[C]` 的 CNF，只挂传播器；bench 传 `--prop`。
- 验证与测速：
  - 随机一致性盘面 500 组（425 SAT / 75 UNSAT）及随机约束 400 组，与 CNF 编码的 SAT/UNSAT 判定 0 差异、见证满足事实与约束。
  - 单次最重调用（全 14 线索+`[C]`+翻转目标=UNSAT）：CNF 43,580 子句/4224 变量中位 **233 ms**；传播器 902 子句/64 变量中位 **2.7 ms**（约 86×）。
  - 但整条 IHS 流程未能跑通：传播器产生的反例模型与 MiniSat 不同，每目标迭代数更多；到目标格 17（(3,2) 必安全）约第 180 轮，一次 `hs` 大小 5 的求解搜索爆炸（>50 s 不返回）。根因是原型理由太粗（把全部已排除格放进前提→理由子句长、学习弱；传播强度也不及 C# 原版按 Tarjan lowlink/子树活跃计数精确提取 reason 的实现），叠加 JS 求解器搜索工程差距。
  - 因此“概念上可复刻”；要接近原版性能需精确理由生成（Tarjan 最小解释）+ 求解器工程，或把原生求解器编译为 WASM，或继续用现有原生后端（0.8–1.0 s）。当前默认路径仍为 CNF（`--prop` 仅试验）。

---

## 附十七：JS 传播器跑通完整 IHS（VSIDS 堆 / 子句库管理 / 修复回溯）

- 新增 `hint-tool/minisat_js.js`（`FastSatSolver`）：按 MiniSat 结构重写 JS CDCL——
  - VSIDS：变量 activity + 二叉最大堆（`heapPos`/上浮/下沉），冲突分析 bump 后堆内上浮，回溯时对不在堆内的变量 `_heapInsert`；phase saving；默认极性 true。
  - 冲突分析：1-UIP、bump 变量与原因子句 activity（`claInc`/`claDecay=0.999`）、LBD 计算、learnt 子句按最高层文字放 index1 计算 backtrack level。
  - 重启：Luby(2) 序列 ×100 冲突，`_cancelUntil(0)`；子句库管理：`_reduceDB` 在 learnts 超过 `maxLearnts` 时按 (activity 升序, 长度降序) 淘汰一半非锁定(size>2)子句，`locks[]` 在 enqueue/unassign 维护以保证 reason 子句不被删；watch 遍历跳过 `deleted`；`maxLearnts` 每轮 ×1.1。
  - 理论传播：沿用 lazy clause generation 钩子（`theory.propagate` 返回冲突前提/推出文字+前提，转成 `[-premises]` / `[lit, -premises]` 子句入 learnt 库并正常参与 1-UIP 与删库）。
- **关键 bug 修复**：原 `_cancelUntil(lvl)` 回退到 0 层时用固定的 `_baseTrailLen`，会把搜索中在 0 层学到的 unit 子句全部撤销，导致同一 unit 反复学习（困难实例 8000 冲突仍在原层打转）。改为 MiniSat 的 `trailLim[lvl]`（当前层起点）后，同一 UNSAT 实例从 >60s 降到 **6ms / 4 conflicts**。旧 `engine.js` 的 SatSolver 也有同样问题，一并修复（前端 MaxSAT 回归通过）。
- `ihs.js` 在 `propagator:true` 时改用 `FastSatSolver`（`addClause` 初始化子句与事实、`theory=connTheory`、统计 conflicts/decisions）。
- 结果（同盘面 14 线索、5 旗、3 问号，`node bench_ihs_js.js --prop`）：
  - 总耗时 **1.076–1.105 s**（3 次），其中 backbone ~110ms、per-target ~960ms、build ~30ms、solve ~990ms；C# 原生后端同盘面 **0.79–0.92 s**，JS 约为 C# 的 **1.2–1.4 倍**。
  - SAT 调用 1944 次（C# 1677），每格 IHS 迭代 `173,127,192,142,167,60,111,142,181,90,133,135,117,117`（合计 1887，C# 1620）；conflicts 2398、decisions 66362。
  - 输出 14 条提示的代价/目标格/必然值与 C# 完全一致；3 条证据在等价最小证据间平局不同（如 `clue:8:3` vs `clue:10:3`），已用 C# `/alts` 验证 JS 所选证据都在原生后端的最小代价替代列表内。
  - 随机一致性盘面 300 组（195 SAT/105 UNSAT）：旧 CNF / 新求解器+CNF / 新求解器+传播器三者 SAT/UNSAT 判定 0 差异。
- 说明：未引入第三方 SAT 库，自包含实现是为了直接接入 `[C]` 理论传播钩子（常规 JS SAT 库只接受 CNF，无法挂传播器）。

---

## 附十八：截图识别忽略盘面上的浅黄色涂鸦

- 现象：用户会在盘面上用浅黄/橄榄色笔画做涂鸦（实测截图色值核心 `(128,128,0)`、边缘 `(157,157,30)`/`(255,255,128)`，与真实游戏高亮格背景 `(102,102,0)` 接近但更亮）。旧解析器会把它当成数字笔画（误识别为线索/`?`），或在涂鸦压住格角时把格子误判为高亮线索；涂鸦跨网格线时还可能打断白线检测。
- 修复（`index.html` `parseImage`）：
  - 网格线检测 `longestRunRow/Col` 支持小间隙桥接（`gap = max(6, 1.4%W)`），涂鸦跨过网格线不再打断白线长游程；
  - 高亮线索判定由“左上角 3×3 平均色”改为“整格内接近 `(102,102,0)` 的像素占比 > 35%”，细涂鸦笔画无法伪装成高亮底色；
  - 非高亮格构建字形 mask 时排除“类黄涂鸦像素”（`r≈g`、明显高于 `b`、且不是旗子的亮纯黄 `r,g>180,b<70`），旗子判定保持不变；高亮格仍按原阈值提取浅色数字。
- 验证：用用户截图 `截屏2026-12-18 20.15.37.png` 实测识别为 `8×8：高亮线索 0、普通线索 10、旗 4、问号 3、规则条 2`，涂鸦经过的格子全部正确识别为未知格（`(3,4)` 竖线格与 `(4,6)` 曲折线格等），自动算得 2 条提示：`(2,5)=3+(4,5)=3+[C] → (3,4) 必安全`、`(2,5)=3+(3,7)=4+[C] → (4,6) 必为雷`；原有示例截图与前端回归测试（替代提示、必雷应用）仍通过。

---

## 附十四：必雷提示的「应用」按钮（确认写入盘面并重算提示）

- 前端 `index.html`：提示列表中，凡目标格为雷（`targets[0].value === 1`）的提示，右侧新增独立「应用」按钮（`.hint-apply[data-apply-hi]`，当前盘面 14 条提示中 9 条为必雷，4 条为必安全无按钮；必安全提示不显示按钮）。
- 点击「应用」：`applyMineHint` 把该目标格写入 `S.marks[cell] = 1`（等同用户手动标雷），立即 `renderAll()`（盘面显示 `雷`/`mark-mine`）并 `recomputeAsync()` 重算 MaxSAT，同时调用 `runAutoHint()` 重新向后端请求提示。
- `buildBackendRequest()` 现在会把 `S.marks` 一并编码进请求：标注雷→`F`、标注空→`?`（截图旗被标空也发 `?`），与前端 `buildFacts()` 的“标注覆盖盘面事实”语义一致；后端据此把已确认雷当作事实格，不再作为待推目标。
- 实测（Playwright `test_apply_mine_ui.js`）：示例盘面 14 条提示、9 个「应用」按钮；对 #1 `(2,2)` 必为雷点击「应用」后，格子显示 `雷` 且 class `mark-mine`，重新计算后提示变为 13 条（`(2,2)` 不再作为目标），MaxSAT 无错误、控制台无错误；替代提示回归测试仍通过。

---

## 附十五：自动追踪游戏窗口盘面（免截屏）

- 方案选择：不读进程内存（macOS `task_for_pid`/SIP 限制 + Godot Mono 对象图定位复杂），改用**窗口抓帧 + 复用现有截图解析器**；游戏窗口可被 `screencapture -l <windowid>` 单独抓取（即使被其他窗口遮挡/在其他 Space）。
- 新增 `hint-tool/watcher/`：
  - `findwin.swift`（编译为 `findwin`）：`CGWindowListCopyWindowInfo(.optionAll)` 找 owner 含 `Minesweeper`、layer 0、面积最大的窗口号；
  - `watch_server.js`：每 500ms 抓一次窗口 PNG，MD5 变化才递增 `seq`；HTTP `127.0.0.1:8766`：`/health`、`/latest?since=<seq>`（无新帧 204，否则返回 PNG + `X-Frame-Seq`）；
  - `start_watch.sh`：缺二进制时 `swiftc -O` 编译后启动服务。
- 前端 `index.html`：底部新增「自动追踪游戏窗口」勾选框与状态文字 `#watchInfo`；开启后每 ~650ms 轮询 `/latest`，拿到新帧用 `loadImageUrl(..., {onlyIfChanged:true})` 识别；`parsedSignature` 相同（例如只是鼠标悬停导致画面变化）则跳过，避免重复重置盘面与重算提示；盘面真变时自动 `applyParsed` 并按无高亮截图流程自动触发 `/hint`。`runAutoHint` 增加排队（`hintQueued`），避免上一帧提示请求未返回时丢失新帧触发。
- 实测：Playwright 勾选追踪后自动识别实时游戏窗口（当时 15 线索、9 旗、4 问号、[R]26+[C]），自动算出 9 条提示（首条 `(4,3)=3 + (4,5)=3 + [C] → (1,5)`），盘面与窗口一致、无控制台错误；静置时帧序号稳定（无画面变化不触发）。后端 8765 与追踪服务 8766 均已后台运行。
- 说明：`screencapture` 需要运行它的进程（WorkBuddy/终端）具备 macOS「屏幕录制」权限；游戏切到其他盘面/新关卡时窗口画面变化会自动重新识别并重算。

---

## 附十六：见证盘面不满足数字标红

- 前端 `renderBoard()` 的 witness 分支：进入见证视图时，对所有显示数字的格（高亮证据线索 `hl` 与普通线索 `clue`）按见证布盘计算 8 邻雷数，若 ≠ 显示数字则加 `w-unsat`（`color:#ff4d4d`），并在 title 注明“见证盘面相邻雷数=X ≠ 数值（不满足）”。
- 图例新增“红色数字 = 见证盘面中不满足的线索”。
- 实测示例盘面见证 #1（满足 `(2,3)=3`、`(2,5)=3`、`[C]`）：5 个普通线索因只是盘面事实而非约束，在见证中不满足并显示为红色（如 `(3,3)=2` 相邻雷数 1）；证据线索保持橄榄底色。无控制台错误。

---

## 附十九：手动追踪游戏窗口按钮

- 追踪服务 `hint-tool/watcher/watch_server.js` 新增 `GET /snap`：调用时立刻执行一次 `findWindow + screencapture`（不依赖轮询定时器是否刚好捕捉到变化），返回当前游戏窗口 PNG 与 `X-Frame-Seq`；截取失败返回 503 与原因。
- 前端 `hint-tool/index.html`：在「自动追踪游戏窗口」勾选框旁新增按钮「手动追踪游戏窗口」`#btnWatchSnap`。点击后（无论自动追踪是否开启）请求 `/snap`，拿到图像后仍走 `loadImageUrl(..., {onlyIfChanged:true})`：盘面有变化则更新棋盘并自动计算提示；盘面未变则仅提示「已截取窗口，盘面未变」。请求期间按钮禁用防重复点击；服务未启动或截取失败时在 `#watchInfo` 给出提示。
- 实测（Playwright，未勾选自动追踪）：点击按钮约 0.67s 后同步游戏窗口盘面（8×8，15 线索、8 旗、4 问号、2 规则条），自动算出 10 条提示；再次点击返回「已截取窗口，盘面未变（seq 1）」；无控制台错误。

---

## 附二十：纯黄色涂鸦同样忽略（旗子按字形识别）

- 问题：游戏旗子与涂鸦笔的纯黄色都是 `(255,255,0)`，仅靠颜色无法区分；原先所有亮黄像素都算作旗子（yellow > 2% 面积即判旗），所以在空白格上画纯黄 X 会被误判为旗。
- 改法（`hint-tool/index.html` 的 `parseImage`）：
  - 亮黄像素单独收集成 `ymask`，不再进入数字/问号识别用的 `mask`（高亮格分支本就不含纯黄，因为要求 `b>30`）。
  - 亮黄面积超阈值时，用新增的旗子字形模板 `F`（写入 `templates.js`，取自真实截图旗子，24×24 归一化掩码；实测所有旗子互 IoU=1.0）做 `matchGlyph` 形状匹配，`score ≥ 0.55` 才判为旗；否则视为涂鸦忽略。
  - 形状分得很开：旗子 vs 纯黄 X 的归一化掩码 IoU 仅 `0.108`；另外旗子带抗锯齿过渡色（约 52–100 个非纯黄黄像素），纯黄涂鸦 100% 为精确 `(255,255,0)`，模板匹配对缩放也更稳。
- 实测（用户新截图 2272×1432，第 1 行第 5 列纯黄 X）：识别为 8×8、普通线索 14、旗 6（所有真旗保留）、问号 3、规则 2，第 1 行全部为未知格；自动算出 13 条提示（612 ms）；示例截图（5 旗/2 高亮/1 目标）、替代提示和必雷“应用”回归测试均通过，无控制台错误。

---

## 附二十一：透明浅黄涂鸦覆盖下的识别（从混合色反解底图）

- 现象：游戏里的浅黄涂鸦笔是半透明黄色 `(255,255,0)` 叠加在原画面上：黑底变 `(128,128,0)`、白色数字/网格线变 `(255,255,128)`、灰色 `?` 变对应灰黄混合色。原逻辑把黄色调像素一律排除，结果被涂鸦盖住的数字/问号/网格线一起丢失，网格线检测只找到 3 行而解析失败。
- 改法（`hint-tool/index.html` 的 `parseImage`）：
  1. 网格线检测新增 `isLineAt`：除白色像素外，r、g ≥185、r≈g、b 明显低于 r/g 的“黄白混合”像素也算线像素（透明黄盖在白线上为 `(255,255,128)`，不透明纯黄为 `(255,255,0)`），涂鸦不再打断白线游程。
  2. 字形掩码对黄调像素做 alpha 反解：底图为灰度 L、笔刷为 (255,255,0)、透明度 a，有 `r = L(1-a) + 255a`、`b = L(1-a)`，故 `L = 255·b / (255 - r + b)`；恢复出的亮度 `L > 80` 即算字形像素。这样透明涂鸦下的数字/问号被还原出来，黑底上的涂鸦恢复为 L=0 被忽略。
  3. 亮纯黄像素（旗子或不透明纯黄涂鸦）仍不进字形掩码，交给旗子模板形状匹配（附二十）。
- 实测（本次 2272×1432 截图，涂鸦跨多格、覆盖网格线/数字/问号/旗子）：
  - 网格 8×8 正确检出；识别结果 `3F3.3.FF / F?213.42 / F43.3F?0 / ......?1 / ......F2 / .....4F?`，被涂鸦盖住的 `(2,5)=3`、`(3,5)=3`、`(4,3)=3`、`(4,5)=3`、`(4,7)=?` 等全部正确，旗 8、问号 4、规则 2；纯黄 X 截图（附二十）结果不变；自动算出 10 条提示（约 319 ms）；示例截图、替代提示、必雷“应用”回归测试通过，无控制台错误。

---

## 附二十二：见证盘面中带 × 的已知空白数字不再标红

- `renderBoard()` 见证分支：`p.type === 'clue'`（右下角带 × 的已知空白数字，不属于本次提示约束）不再加 `w-unsat`，不再因见证盘面相邻雷数不同而变红；红色仅用于提示证据线索（橄榄底 `hl`）中不满足者（如手动停用约束时）。
- 图例同步改为：“右下角 × = 已知空白格（仍显示数字 / ?，不计入提示，不变红）”“红色数字 = 提示证据中不满足的线索”。
- 实测示例盘面见证 #1：`.cell.w-unsat` 数为 0，15 个带 × 数字均保持正常颜色，无控制台错误。

---

## 附二十三：形式化提示理解器（从提示生成可机械校验的反证）

- 新增 `hint-tool/prover.js`（UMD：Node `require` / 浏览器 `window.HintProver`），输入盘面事实（`.`未知、数字与`?`为已知安全、`F`为已知雷）、提示证据（若干线索 + 可选 `[C]`）与目标结论 (cell=雷/空)，输出反证证明树并自动校验。
- 证明规则（每条结论都附明确规则与前提，验证器只按规则复算）：
  1. `clue-unit` 线索饱和：邻格已知 m 雷、未知 u 格；m=k ⇒ u 格全空；m+u=k ⇒ u 格全雷；
  2. `clue-diff` 两线索联立：U1、U2 分解为 A=U1\U2、B=U2\U1、S=U1∩U2，剩余需雷数 r1、r2，推出 s=sum_S∈[sMin,sMax]，从而可能强制 A/B/S 全雷或全空；
  3. `conn-cut` [C] 割点：去掉未知格 v 后若两颗已知雷落入不同非安全（雷∪未知）连通块，则所有连通路径必经 v ⇒ v 必为雷；
  4. 冲突规则：`clue-conflict`（线索已超雷/缺口超过未知格）、`conn-conflict`（非安全图中已知雷分属 ≥2 连通块）、`clue-diff-conflict`（共有格雷数区间无解）、`assume-conflict`；
  5. `lemma` 引理：SAT 试错发现某未定格必然取值（S∧¬L UNSAT），将其作为引理，并为其否定构造嵌套完整反证子树；最终证明中所有毛刺边都由上述规则收尾，SAT 只做发现/导航，不作为证明依据。
- 搜索：规则不动点推演（线索单元→[C] 割点→线索联立）；卡住时（当前反证状态由 SAT 确认 UNSAT）用 `FastSatSolver + [C] 原生传播器` 逐格探测必然文字，按“赋值后规则连推格数/是否立即冲突”打分选引理，递归证明；受节点上限保护。生成后用 `verifyProof()` 机械复验（篡改任一结论或冲突依据即报错）。
- 前端 `index.html`：引入 `theory_conn.js / minisat_js.js / prover.js`（前两者补 UMD 导出）；应用任一自动提示（含替代提示）后 `hintBox` 出现「生成形式化证明」按钮，结果写入新面板「形式化证明」：状态行（校验通过、节点数、SAT 发现引理数、SAT 调用数、耗时）+ 可读证明文本（`<pre>`）。切换提示/证据或重置盘面会自动隐藏旧证明。
- 实测：
  - 用户示例（`(4,3)=3 + (4,5)=3 + [C] ⇒ (1,5) 必为雷`，8 旗盘面）14 ms 生成，2 步、0 引理、SAT 预检 1 次，文本结构：反设 (1,5) 为空 → [C] 割点得 (3,6) 必为雷 → 两线索联立得 A={(5,2),(5,3)} 全雷、B={(5,5),(5,6)} 全空 → [C] 连通冲突 ⇒ 矛盾；
  - 示例盘面全部 14 条提示均可生成并通过校验（最长 143 ms；多数 2–25 ms，部分含 SAT 发现的嵌套引理）；
  - 篡改结论值/冲突依据均被 `verifyProof` 拒绝；无效提示（证据不足）被 SAT 预检拒绝；
  - Playwright 端到端：点击「生成形式化证明」130 ms 返回并显示「✓ 已通过形式化校验」，切换提示后旧证明隐藏、重新生成正常，直接调用浏览器内 `HintProver` 的用户示例 ok，无控制台错误。
  - 测试脚本 `hint-tool/test_prover.js`。

---

## 附二十四：形式化证明改为盘面图示呈现（不显示坐标数字）

- 需求：证明文本里不要出现 `(r,c)` 这类坐标数字，改用此前人工讲解时的方式——用盘面图把涉及的格子可视化。
- `hint-tool/prover.js`：证明对象新增 `rows`（原始盘面字符），新增 `renderProofHtml(proof)` 替代坐标文字输出：
  - 每张证明卡片（定理/提示局面、反证假设、每条推导步骤、每条冲突、每个 SAT 引理）左侧渲染一幅 8×8 小盘面图（`renderFigure`）：橄榄底=证据线索、⚑=已知雷、数字/?=已知安全格、雷/空=已推演值；描边语义：黄色=本步新推出、白色=本步引用的线索、红色=冲突位置、虚线蓝=反证假设/引理假设、绿色=目标格、虚线小框=两线索共有格、不同底色=互不连通的雷区块；引理/线索在图上用字母徽标（A、B、C…）或圆圈字母（①②）标注，正文只以“A 格 / 线索①、②”等视觉标签指代，不出现坐标。
  - 状态随步骤推进在图里逐步显示；引理以嵌套缩进块呈现其完整反证子树，所有分支仍以规则冲突结束；输出经 `verifyProof` 校验后展示。
- `hint-tool/index.html`：`proofBox` 改为直接插入 `renderProofHtml` 的 HTML；新增配套样式（`.pfig/.pc/.pbadge/.pstep/.pl-sub` 等），证明卡片为左图右文。
- 实测：用户示例（(4,3)=3+(4,5)=3+[C]→目标格必雷）渲染 5 张图、正文无任何坐标；Playwright 用示例提示点击「生成形式化证明」117 ms 返回「✓ 已通过形式化校验」，41 张图示卡片正常排版、无坐标数字、无控制台错误；`test_prover.js` 更新为检查 HTML 不含坐标且包含多张盘面图，全部通过。

---

## 附二十五：证明按钮覆盖“当前浏览的提示”（含截图/手工提示）

- 之前 `#btnProof` 只在已应用自动提示条目（`S.hintApplied >= 0`）时显示，直接载入带高亮线索/目标格的截图（如示例图）时没有证明入口。
- `hint-tool/index.html`：
  - `#btnProof` 改为只要盘面存在目标格（`getTargetIdx() >= 0`）就显示，标题改为“针对当前浏览的提示生成形式化证明”；
  - 提示列表当前应用的行右侧新增「生成证明」按钮（`.hint-proof[data-proof-hi]`），点击直接 `runProof()`，不触发切换提示；
  - `runProof()` 改用 `gatherProofInput()` 取数：若当前有自动提示条目则沿用其证据与结论值（含替代提示）；否则（截图/手工提示）取当前启用的高亮线索 + `[C]` 作为证据，结论值未知时先试“必为雷”再试“必为空”（各含 SAT 预检），两者都不成立则报“当前限制不能唯一确定目标格”。若限制里含 `[R]` 总雷数，证明仅使用线索+`[C]` 子集（结论更强，仍 sound）。
- 实测（Playwright）：
  - 刚载入示例截图（未点自动提示）：出现「生成形式化证明」按钮，点击 12 ms 得到「✓ 已通过形式化校验」，定理正确判断为“绿框目标格必为雷”，22 张盘面图、正文无坐标；
  - 点自动提示后：当前提示行出现「生成证明」按钮，点击 114 ms 通过校验，41 张图，无坐标、切换提示旧证明隐藏，无控制台错误。

---

## 附二十六：证明图示字母全篇一致，区分“假设雷”与“已知雷”

- 问题：引理反证会把某格假设为雷（子证明内成立，但并非盘面真实已知雷）；旧渲染中引理标题里叫 A 格，进入子证明后步骤重新从 A/B 编号，同一格被改叫 B，并写成“已知雷 B”，看起来像是把 B 标到了没有雷的格子上。
- 改法（`hint-tool/prover.js` 渲染层，证明逻辑与校验不变）：
  - 引入全篇一致的 `labelOf(cell)` 字母映射：一个格子整篇证明只占一个字母（A..Z 后 A1…），步骤新引用格取下一个未用字母，不再重名/改名；
  - 引理反设格在标题中取得字母后，整个子证明里保留该字母徽标与虚线蓝框（`persistent` 列表）；其子证明内新提及的格用新字母（如引理 A → 割点步用 B/C/D…）；
  - 文字区分来源：真实旗/推得的雷仍称“已知雷 B”；处在反证假设下的雷称“假设为雷的 A”（若目标格被反设为雷则称“反设为雷的目标格”）；`conn-cut` 与 `conn-conflict` 文案统一走 `minePairRef()`；
  - 目标格在所有图中都用绿色内框标示（`.target` 改 inset box-shadow，可和假设虚线蓝框叠加），初始图未知时仍显示 `!`。
- 实测：示例提示证明重新生成 12 ms 通过校验，旧“已知雷 B 标在假设格”的情形变为“假设为雷的 D 与 已知雷 B”（引理字母 D 在子证明各图持续显示），整篇 0 个坐标数字、无控制台错误；`test_prover.js` 全部通过。

---

## 附二十七：证明图示字母每步从 A 重新编号（尽量靠前）

- 上一条“全篇字母一致”的全局映射导致后面的步骤出现 D、E、F 等靠后字母，阅读不便；改为**每一步/每张卡片独立编号**：
  - `renderDeriveCard` / `renderConflictCard` / `renderLemmaCard` 各自调用 `labeler(cells)`，按该步引用顺序从 A 开始（A、B、C…，26 个后 A1…）；`clue-unit` 结论格、`conn-cut` 的 [割点, 雷1, 雷2]、`clue-diff` 各强制组格子、`conn-conflict` 两颗见证雷、引理反设格都从 A 起编号；
  - 取消 `persistent` 字母与全局 `ctx.labelOf`；文字只引用本卡片自己的字母；仍保留“已知雷 X / 假设为雷的 X / 反设为雷的目标格”措辞区分与虚线蓝框；
  - 图例/提示文字改为“每一步的字母都从 A 开始重新编号，只在该步自己的图里有效”。
- 实测：示例提示证明 11 ms 通过校验、22 张图、无坐标，步骤文字中不再出现跨步字母（不再有 D/E）；示例盘面多条提示渲染校验通过；`test_prover.js` 全过，无控制台错误。

---

## 附二十八：最短化证明搜索（消除重复论证与多余引理）

- 原问题：贪心规则推演 + 按“赋值后规则能推出多少格”选引理，在示例盘面生成了 22 张卡片的证明：先证“引理 (1,4) 必为空”，其子证明里已证过“(1,4) 为空”；根分支随后又原样证了一遍同样的引理，且 root 冲突与子证明冲突实质重复（用户指出两段论证逻辑相同、应合并，且“A 必为空”这种中间引理多余）。
- `hint-tool/prover.js` 重写搜索为**以卡片数（derive/lemma/conflict/assume 各 1）为代价的最小化反证搜索**：
  - 根反设后整个状态已 UNSAT，任意未定格取值只是分情况讨论（DPLL 式）：`refuteAssume` 对一个分支反证，`solveStall` 在卡住时选一个格/值作为引理（先反证其反值子证明，再在主分支继续），递归并在状态记忆化 + 上界剪枝下比较总代价；
  - 引理候选限制在证据线索邻格；分支排序用前瞻评分（分别对两分支跑规则不动点估计代价）；先用确定性贪心得到保底证明，再在 350ms 预算内做随机多起点贪心 + 精确分支定界继续压缩，超时则返回当前最好证明（始终是完整、可校验的证明）。
  - 证明文案同步改为“引理（分情况证明：先反证该格取另一值，再在主分支继续）”，页面状态行改为“引理 N 条 · SAT 预检 1 次”（SAT 现在只用于提示有效性预检，不再充当引理来源）。
- 实测（示例盘面，证据 (2,1)=3 +(2,5)=3 +[C]，目标 (2,2) 必雷）：
  - 新证明 13 张卡片（原 22 张）：反设目标为空 → [C] 割点得 (3,6) 雷 → 引理 (1,2) 空（其子证明：假设 (1,2) 雷 → 割点得 (1,3)、(1,5) 雷 → 引理 (1,4) 空 → (2,4) 雷、线索 (2,5)=3 饱和、[C] 冲突；随后 (1,4) 空下同法得冲突）→ 线索 (2,1)=3 饱和得 (1,1),(3,1),(3,2) 全雷 → (1,1) 被 (1,2)、(2,1)、(2,2) 三格空白隔离，与 [C] 矛盾；
  - 不再出现同一引理重复证明或多层嵌套的镜像冲突；正文仍无坐标、全部通过形式化校验；
  - 示例盘面 14 条提示全部通过校验，平均约 17 张卡片，单次 ≤350ms；`test_prover.js` 与 Playwright 端到端测试通过，无控制台错误。

---

## 附二十九：追踪改用浏览器自带录屏（getDisplayMedia），不再依赖本地追踪服务

- 去掉 `127.0.0.1:8766`（`hint-tool/watcher` 外部截屏服务）依赖，改为页面内使用浏览器原生屏幕共享：
  - 「自动追踪游戏窗口」勾选时调用 `navigator.mediaDevices.getDisplayMedia({ video: { frameRate: { ideal: 10, max: 15 } }, audio: false })`，用户在弹窗中选择游戏窗口；共享流挂到隐藏的 `<video id="watchVideo">`，每 650ms 把当前视频帧画到 canvas，直接交给解析器（复用 `applyLoadedImage`，无需 PNG 编码/解码），盘面签名变化才更新棋盘并重算提示；
  - 「手动追踪游戏窗口」直接抓取当前流的一帧解析；若尚未开启共享会先弹出选择框，单次抓取后（自动追踪关闭时）立即 `track.stop()` 释放录屏；
  - 勾选取消或用户在浏览器工具栏点「停止共享」都会停止定时器并释放视频流；录制期间不会反复重算提示（靠 `parsedSignature` 去重）。
- 性能：改为直接解析 canvas（`parseImage(img)` 支持 canvas 的 `width/height`），每 650ms 一帧无需编码，空闲时只做一次解析与签名比对。`loadImageUrl` 拆出 `applyLoadedImage(img, name, opts)` 供文件/截图与录屏共用。
- 实测（Playwright + 注入模拟 `getDisplayMedia` 返回示例截图 canvas 流）：勾选自动追踪后第 1 帧识别盘面；涂改画面中一面旗后，自动同步为该旗变为未知格（`已同步游戏盘面（第 2 帧）`），随后进入 `追踪中：盘面未变` 不再重算；手动抓取在自动开启/关闭两种状态下均正常，关闭自动后的手动抓取会立即停止共享流（`readyState=ended`）；控制台无错误。旧 8766 追踪服务进程已停止，提示求解后端 8765 仍照常使用。

---

## 附三十：形式化证明新增“瓶颈格组（多格割集）+ 线索饱和”合并规则；证明末尾附旧版坐标文字

- 用户指出原证明在 (2,1)=3+(2,5)=3+[C] → (2,2) 必雷 中，把 `(1,4) 必为雷` 拆成内层引理（反设 (1,4) 空 → 割点 (2,4) 雷 → 线索饱和 → 冲突）再回主线重复线索饱和/冲突，未体现其宏观论述：
  - 若 `(1,4)、(2,4)` 都为空，`(1,3)` 与 `(1,5)` 两颗雷不连通 → 故瓶颈组 `{(1,4),(2,4)}` 中至少一格是雷；
  - 配合线索 `(2,5)=3`（邻格已有 2 雷、只能再放 1 雷）→ 该雷必在瓶颈组内 → 其余未知邻格 `(1,6)、(2,6)` 全为空 → `(1,5)` 与 `(2,7)` 之间被空格阻断，与 [C] 矛盾。
- `hint-tool/prover.js` 新增规则：
  - `corridor-unit`（推导）：线索 c（值 v，当前未知邻格 U，已有雷 m，且 m+1=v）存在 S⊆U（2~3 格）使去掉 S 后两颗已知雷 a、b 分属不同非安全连通分量 ⇒ 推出 U\S 全为空；`connComps` 支持一次跳过多格（Set）；`findCorridor` 枚举 S 的 2/3 元组合。
  - `corridor-conflict`（冲突）：同样瓶颈组条件下若 m+1>v（线索已无余量），直接矛盾。
  - 校验器 `verifyDerive` / `verifyConflict` 独立复验：S 必须是该线索当前未知邻格、见证雷已知、去 S 后不连通、m+1 与 v 关系、结论恰为 U\S 全空。
  - 渲染：HTML 卡片新增紫色虚线框（`.pc.cutset`）标出瓶颈组与文字说明；旧版纯文字坐标证明 `renderProofText` 同步支持；图例说明补充。
- 实测该盘面证明由原来的“内层引理 (1,4) 必雷 + 主线线索饱和/冲突”变为 6 步（+2 步引理）：假设 (2,2) 空 → 割点 (3,6) 雷；引理 (1,2) 必雷；割点 (1,3)、(1,5) 雷；第 5 步一条 `corridor-unit`：瓶颈组 (1,4)/(2,4) 至少一雷 + 线索 (2,5)=3 只剩 1 雷 → (1,6)、(2,6) 全空；第 6 步 [C] 冲突。耗时约 250 ms，校验通过；篡改瓶颈结论或把 S 改成不构成瓶颈的格子均被校验拒绝；`test_prover.js` 全过，Playwright 前端渲染正常无错误。
- 另在证明面板末尾新增可折叠 `<details class="proof-debug">`「调试：旧版纯文字坐标证明（无图）」，由 `renderProofText(proof)` 生成（仅 (r,c) 坐标、无图无字母、引理缩进），仅用于调试查看。

---

## 附三十一：支持无特殊规则的普通扫雷（[V] 普通）

- 截图解析本身已正确识别普通扫雷盘面：8×8、24 个普通线索、22 旗、6 个问号；顶部 `[V] 普通: 无特殊规则` 不会生成 [C]，仅从 `[R] 总雷数: 26` 解析出规则 `total=26`。
- 后端 `hint-tool/backend/Program.cs`：把 TOTAL 变成真正的候选约束（Kind='T'，`MakeTotal` 用全部格子 isBomb 求和 == 总雷数；`CheckCandidate` 统计模型雷数；证据输出 `total:26`）；`CONN 0` 时仅线索 + [R] 参与 IHS。重新编译并重启 8765。
- 前端 `parseEvidenceTokens` / `evidenceKey` 支持 `total:` 证据；`gatherProofInput` 将 [R] 传入证明器。
- `prover.js` 新增 [R] 总雷数规则并校验/渲染：`total-unit`（已知雷数等于总数 → 其余未知格全空；已知雷+未知格数等于总数 → 全雷）、`total-conflict`（超过/达不到总数）；SAT 预检用顺序计数器编码 exactly-k 支持 total；HTML 卡片与旧版坐标文本均支持。
- 实测用户截图（[V]8x8-26-10136 当前盘面）：自动提示 1 条 `#1 (3,2)=3 + (4,2)=4 → (5,1) 必为安全（代价 2）`，耗时 ~98 ms；点「生成证明」3 ms 通过校验（反证 (5,1) 雷 → (4,2)=4 饱和 → 与 (3,2)=3 矛盾）；无控制台错误。`test_prover.js` 全过；total 约束的 SAT 预检（N=2 total=1/3/4）判定正确。

---

## 附三十二：形式化证明新增“鸽巢 + 割点”直接规则（clue-cut），默认示例不再用嵌套引理

- 用户反馈：默认示例中 `(1,2) 必为雷` 用反证引理论证不直观，希望改为直接论证：“由 (2,1)=3 周围有 4 个空格，故 (1,2) 与 (1,1) 至少一雷；不管哪格是雷，连通到其他已知雷都要经过 (1,2)，故由 [C]，(1,2) 有雷。”
- `hint-tool/prover.js` 新增推导规则 `clue-cut`：
  - 生成：对线索 c（值 v，已知雷 m，未知邻格 U，need=v-m≥1），取未知格 x∈U；令 Q 为 U\{x} 中去掉 x 后所在非安全连通块不含任何已知雷的格子；若 `need > |U| - (1+|Q|)`（即 x 为空时鸽巢迫使 Q 中必有一雷），则 x 必为雷。记录 `{type:'clue-cut', clue, cell:x, S:[x,...Q], m, u}`。
  - 校验（`verifyDerive`）：独立检查线索在证据中、S 为线索当前未知邻格且含结论格、need>|U\S|、存在已知雷、去掉 x 后 S\{x} 每格均不与任何已知雷在同一非安全连通块、结论唯一且为 x 必为雷；篡改被拒。
  - 渲染：HTML 卡片与旧版坐标文本 `renderProofText` 均支持；图中圈出线索，A/B… 标出 S 内格子（x 为结论新雷格）；文案：“由圈出的线索 3：邻格还需 3 颗雷，而组外只剩 2 个未知邻格、最多放 2 颗，故 A、B 中至少有一格是雷；而 B 若要连到其他已知雷，所有通路都必须经过 A。因此无论这组里的雷落在哪一格，由 [C] 八连通都要求 A 必为雷。”
- 规则顺序：放在 `conn-cut` 之后、`corridor-unit` 之前，因此默认示例第 1 步仍是 `(3,6) 必为雷`，第 2 步直接得到 `(1,2) 必为雷`，引理条数由 1 降为 0，证明 6 步、约 130–190 ms 通过校验；旧版坐标文本第 2 步同步改为直接论述。`test_prover.js` 新增断言（lemmas===0、clue-cut 步、篡改拒绝），全部通过；Playwright 前端无控制台错误、图示正常。

- 追加：`clue-cut` 数字论证卡片把鸽巢组 S（如 A、B 两格）整体框为紫色 `≥1` 覆盖层（新增 `renderFigure` 的 `groupRegions`，不受结论格已赋值影响；矩形时画整框，非矩形时逐格虚线框），保留 A/B 各自字母徽标；Playwright 截图确认 A/B 与紫框 ≥1 正常显示、无控制台错误，`test_prover.js` 全过。

---

## 附三十三：形式化证明支持“分类讨论（直接证明）”模式，新增 path-split 路径分类规则

- 用户盘面（8×8：`........ / 3...3.FF / ....3.42 / ....3.?0 / ......?1 / ......F2 / .....4F? / ........`），证据 `(2,5)=3 + (4,5)=3 + [C]`，目标 `(3,4)` 必为空。原证明为顶层反证 + 内层引理（约 6 步），用户希望改为直接分类讨论。
- 形式化规则 `path-split`（推导，结论某未知格为空）：
  - 取两条已知雷 a、b（如 `(2,7)` 与 `(6,7)`）；由 [C]，它们之间必有一条由雷组成的连通路径。
  - 对每个参与分类的线索 c（目标格 x 在其未知邻格 U 中，`need = value - m ≥ 1`，且 `need ≤ |U\{x}|`），条件为该路径在 `U\{x}` 中至少经过 `need` 格。
  - 拓扑校验 `pathSplitCounterexample`：在非安全图上做状态 BFS（状态 = 当前格 + 各线索已累计经过的 `U\{x}` 格数，上限 `need-1`）；若不存在一条从 a 到 b 且对每条线索计数都 `< need` 的路径，则所有路径必满足至少一种情况；每种情况中那 `need` 个 `U\{x}` 格全是雷，正好用完线索的剩余雷数，故 x 必为空。
  - 生成 `findPathSplit`：尝试 1~3 条候选线索组合及已知雷对；默认盘面自动找到 a=`(2,7)`、b=`(6,7)`，线索①=`(2,5)=3`、线索②=`(4,5)=3`，一步推出 `(3,4)` 为空。
  - 校验 `verifyDerive` 独立复验线索在证据中、目标格为各线索未知邻格、need/outside 范围、端点为已知雷、状态 BFS 无反例；篡改端点、删掉一条线索或改目标格均被拒绝。
- 直接证明模式：`proveHint` 在 SAT 预检后先尝试从盘面事实直接推导（`tryDirectProof`，标准规则 + `findPathSplit`）；一旦目标被推出即返回 `mode:'direct'` 的证明根（无根反设、无矛盾节点）。`verifyProof` 增加直接根校验（逐条校验推导、结束时目标格必须取到目标值）；`renderProofHtml` / `renderProofText` 对应输出“证明（分类讨论，直接证明）”，旧版坐标文字同步。其它提示仍回退原反证模式。
- 图示：`path-split` 卡片标出目标格 A（黄色新推出）、已知雷 B/C、两个线索格徽标 ①、②；各线索的 `U\{x}` 邻格用蓝色/橙色细框圈出，重合格为双色框。实测该题 1 步、20~48 ms、1 次 SAT 预检，HTML/坐标文本均不含反证；`test_prover.js` 新增断言全过，Playwright 无控制台错误。

后续加固：分类可以使用结论格周围任意数量的证据线索，也可先推出中间格安全，再继续普通推导。搜索为每组设置 `need-1` 的上限；重合格同时计入各组，待证格仍可通行。若起点在所有上限下走不到终点，则每条雷路至少用完一条线索的余量。图中蓝底表示此时的可达格，虚线表示区域出口；校验器从盘面重新计算圈选范围、雷数和可达格，搜索未完成时不认可分类覆盖。
