# 无叹号关卡选择与扫描数据接口

本文记录当前安装版本的权威选关依据、题库字段含义、外部 manifest 的结构，以及 runner
读取初始盘面和揭开结果的接口。数据证据来自静态读取本地程序集；不修改游戏文件，也不修改
生产证明器。

## 1. 输入与证据来源

- 题库：`/home/cgf/文档/GitHub/14msv-proof-scan-data/all_puzzles_dedup.txt`
  - SHA-256：`2e729c6287bd1e4c421692c63dea1dc5f2c67543511cea2bf830cc03bc808fa5`
  - 首行为 `!!CLEARED`；共 146,293 行，其中 146,291 条题目。
- 程序集：`/home/cgf/文档/GitHub/14msv-proof-scan-data/Minesweeper Variants.dll`
  - SHA-256：`414d459cbe531fc6801fb0df8049ad736c4ebf9671f84525a77c874b5d4ff175`
- 已查询的完整 REA 证据 bundle：
  `/home/cgf/.cache/rea/evidence/a1840f4b7ca0dde63803a75735a3d9df0324a99ca806cbc7d0acec87291ed1e0.json`

关键 IL 方法：

| 方法 | token | 用途 |
| --- | --- | --- |
| `MenuInitializer.InitializeMenu` | `0x06000072` | 建立三档菜单；无叹号档、`!` 档、`!!` 档 |
| `MenuInitializer..cctor` | `0x06000073` | 装入各档复杂度阈值与菜单规则集合 |
| `PuzzleDatabase.GetPuzzles` | `0x060001b0` | 按复杂度过滤、加权、稳定排序并取前 100 条 |
| `PuzzleData..ctor` | `0x060001ac` | 解析题目名、棋盘内容和第三列摘要 |
| `PuzzleDatabase..cctor` | `0x060001ad` | 跳过 `!!CLEARED`，把每行按制表符拆成三列 |

## 2. 无叹号关卡的权威条件

`MenuInitializer.InitializeMenu` 循环 `0..2` 构造菜单，后缀依次是 `""`、`"!"`、`"!!"`。
因此**无叹号就是第 0 档，即 manifest 中的 `difficulty: "normal"`、`suffix: ""`**。

`MenuInitializer..cctor` 中 5–8 阶的无叹号阈值如下；索引 0–4 不使用。

| 棋盘尺寸 | `minComplexity` | `maxComplexity` | `weightComplexity` | `maxComplexitySteps` |
| --- | ---: | ---: | ---: | ---: |
| 5 | 2 | 2 | 2 | 999 |
| 6 | 2 | 3 | 2 | 2 |
| 7 | 3 | 3 | 3 | 4 |
| 8 | 3 | 3 | 3 | 999 |

`PuzzleDatabase.GetPuzzles` 对候选关卡依次应用：

1. `Demo == false`；题目名以 `D` 结尾的 demo 不入选。
2. 左侧规则集合传 `includeVanilla=false`，跳过摘要带 `V;` 前缀的 `VanillaFlag` 题目；
   右侧规则集合传 `includeVanilla=true`，允许这些题目。
3. 第三列的每个 `costxcount` 项都必须满足 `|cost| <= maxComplexity`。
4. 当 `|cost| == maxComplexity` 时，同一候选在临界代价上的累计 `count` 不得超过
   `maxComplexitySteps`。
5. 至少有一项满足带符号比较 `cost >= minComplexity`。
6. `MenuInitializer` 的五处 `GetPuzzles` 调用均传 `modeFlag=0`；此时要求正权重和严格大于
   负权重和：
   - 正项 `cost > 0` 的权重为 `10^(cost==1 ? 0 : cost)`；
   - 负项 `cost <= 0` 的权重为 `10^(-cost)`。
   实现仍保留 IL 中 `modeFlag=1` 的 `10 * positive > negative` 分支。
7. 正权重得分使用截断到 `10^weightComplexity` 的 `min(10^cost, 10^weightComplexity)`；
   按得分降序稳定排序，取前 100 条。

`PuzzleData..ctor` 中第三列的处理是：

- `2x4,1x8,...` 直接解析为 `(cost,count)` 列表，`VanillaFlag=false`。
- `V;2x4,1x8,...` 先把 `VanillaFlag` 置为 `true`，去掉开头的 `V;` 两字符，再解析同样的
  `(cost,count)` 列表。两者不是两种难度；`V;` 只是能否进入不含 vanilla 的规则集合的标记。

相关复现文件为 `hint-tool/scan_levels.js` 的 `parsePuzzleLine`、
`selectWithGetPuzzles` 与 `selectTier`。生成 manifest 的命令：

```bash
node hint-tool/scan_levels.js \
  --out /home/cgf/文档/GitHub/14msv-proof-scan-data/scan_manifest.json
```

## 3. 初盘与普通规则编码

题库第二列按行优先写为 `N×N` 个字符。普通规则的依据是
`docs/14MSV_C_八连通_提示机制分析.md` 第 40–50 行与当前游戏读取结果：

| 原始字符 | 含义 | 初盘 | 安全揭开后 |
| --- | --- | --- | --- |
| `f` | 暗雷 | `.` | 不可安全揭开；标雷为 `F` |
| `q` | 暗空格 | `.` | `?` |
| `o` | 暗数字线索 | `.` | 按该格八邻的 `f/F` 数量显示 `0`–`8` |
| `O` | 初始已翻开数字线索 | `0`–`8` | 同一读数 |
| `Q` | 初始已翻开空格 | `?` | `?` |
| `F` | 初始明雷标记 | `F` | 暗雷情形返回 `F` |

`hint-tool/scan_levels.js` 的普通 reader 覆盖 `V C D Q O T`。`M L W N X` 的额外字母和
`[@c]` 读数由 `hint-tool/game_clue_decoder.js` 的
`decodeLevel({id, encoded, N, total})` 提供；本模块只把其结果包在闭包里，不自行猜测
特殊读数。当前接口返回的 `options` 仍由 `rulesMetadata` 推导为
`conn/outside/quad/triple/domino/multi/liar/wall/cancellation/cross`，并在存在 `[@c]`
时给出 `coloring: "checker"`、在 `[X]` 时给出 `reach: 2`。

`f` 暗雷、`q` 暗空、`o` 暗数字、`O` 初始数字、`Q` 初始空是原始数据编码；生产证明盘面
统一使用 `.` 未翻开、`?` 已翻开的空白安全格、数字、`F` 旗。初盘不会预先暴露暗格内容。

## 4. 扫描范围、`S` 与 `R`

当前 manifest 的 `scanRules` 为：

```text
V C D Q O T W L M N X
```

- 普通无叹号档共 `11 × 4 = 44` 组，每组 100 关，共 4,400 关；`summary` 中 44 组全部
  `complete: true`，无普通档缺口。
- `[S]`（snake）只有独立模块和测试，`ihs/engine/proof_search/proof_certificate/index`
  均未接入，因此单列在 `reservedRules`，状态为
  `module-only-not-integrated`。它不在 `groups` 中，不计作通过或失败，也不静默降为普通规则。
  原始可用数量保留为 5×5=300、6×6=300、7×7=276、8×8=300，共 1,176。
- `[R]` 是总雷数约束/证据性质，不是独立游戏字母关卡；不建立 `[R]` 组，也不能在未出现在
  该轮最小 `evidence` 时注入证明。

`groups` 仅包含普通无叹号档的扫描范围。其他档位和额外单规则集合的完整选择统计在
`audit` 与 `gaps` 中；它们不进入扫描组，也不补造题目。

### 非扫描档位/集合中不足 100 的组

下表来自 manifest 的 `gaps`。基础菜单中未被选入扫描范围的 `P`、`E`、`S` 也列在这里；
`X'`、`W'` 是 `AddAppendix` 的额外集合。所有 `matchingBeforeTake` 均小于 100 的组都是
游戏数据本身不足，不是截断或重复补题。

| 规则标记 | 尺寸 | 档位 | 选中 | 原始可用 | 距 100 缺额 | 集合 |
| --- | --- | --- | ---: | ---: | ---: | --- |
| `[V]` | 5×5 | nightmare | 34 | 234 | 66 | 基础菜单 |
| `[M][@c]` | 5×5 | nightmare | 42 | 242 | 58 | 基础菜单 |
| `[M][@c]` | 7×7 | nightmare | 88 | 288 | 12 | 基础菜单 |
| `[L]` | 5×5 | nightmare | 79 | 279 | 21 | 基础菜单 |
| `[W]` | 5×5 | hard | 58 | 167 | 42 | 基础菜单 |
| `[W]` | 5×5 | nightmare | 9 | 167 | 91 | 基础菜单 |
| `[W]` | 6×6 | hard | 88 | 219 | 12 | 基础菜单 |
| `[W]` | 6×6 | nightmare | 31 | 219 | 69 | 基础菜单 |
| `[W]` | 7×7 | hard | 86 | 196 | 14 | 基础菜单 |
| `[W]` | 7×7 | nightmare | 10 | 196 | 90 | 基础菜单 |
| `[W]` | 8×8 | nightmare | 18 | 218 | 82 | 基础菜单 |
| `[N][@c]` | 5×5 | nightmare | 89 | 289 | 11 | 基础菜单 |
| `[P]` | 5×5 | nightmare | 57 | 257 | 43 | 基础菜单（非扫描范围） |
| `[P]` | 7×7 | nightmare | 60 | 260 | 40 | 基础菜单（非扫描范围） |
| `[P]` | 8×8 | nightmare | 84 | 284 | 16 | 基础菜单（非扫描范围） |
| `[E]` | 5×5 | nightmare | 31 | 231 | 69 | 基础菜单（非扫描范围） |
| `[E]` | 7×7 | nightmare | 69 | 269 | 31 | 基础菜单（非扫描范围） |
| `[Q]` | 5×5 | nightmare | 55 | 255 | 45 | 基础菜单 |
| `[S]` | 7×7 | nightmare | 76 | 276 | 24 | 基础菜单（非扫描范围） |
| `[X']` | 5×5 | hard | 26 | 126 | 74 | 额外集 |
| `[X']` | 6×6 | hard | 49 | 149 | 51 | 额外集 |
| `[X']` | 7×7 | normal | 50 | 90 | 50 | 额外集 |
| `[X']` | 7×7 | hard | 40 | 90 | 60 | 额外集 |
| `[X']` | 8×8 | normal | 64 | 124 | 36 | 额外集 |
| `[X']` | 8×8 | hard | 60 | 124 | 40 | 额外集 |
| `[W']` | 5×5 | hard | 17 | 117 | 83 | 额外集 |
| `[W']` | 6×6 | hard | 23 | 123 | 77 | 额外集 |
| `[W']` | 7×7 | hard | 39 | 139 | 61 | 额外集 |
| `[W']` | 8×8 | hard | 61 | 161 | 39 | 额外集 |

## 5. manifest 结构

外部文件：`/home/cgf/文档/GitHub/14msv-proof-scan-data/scan_manifest.json`。

顶层字段：

```text
format, version, source, selection, scanRules, reservedRules,
groups, summary, gaps, audit
```

每个 `groups[]` 含：

```text
id, rule, rules, side, difficulty, suffix, identifier, size,
expected, count, complete, shortfall, puzzles[]
```

每个 `puzzles[]` 只保存选题元数据：

```text
id, name, lineNo, size, mines
```

manifest **不保存**第二列原始内容、任何隐藏线索读数、完整 `clueRows` 或 `truth`。
`source.path` 与 `source.sha256` 指向题库；读取器加载时重新核对 SHA-256 并从题库按
`lineNo/name` 取回原始记录。游戏题目 `id` 会跨规则/尺寸重复（当前 4,400 关只有 3,106
个不同 id，998 个 id 至少出现两次），所以 runner 的进度、checkpoint 和文件名必须使用
`puzzle.name` 或读取器提供的唯一 `key`，不能只用 `id`。

## 6. runner 消费入口

入口位于 `hint-tool/scan_levels.js`：

```js
const {
  loadManifest,
  createPuzzleHandle,
} = require('./hint-tool/scan_levels');

const ds = loadManifest('/home/cgf/文档/GitHub/14msv-proof-scan-data/scan_manifest.json');
// 可选第二参数：{ dataPath: '/abs/all_puzzles_dedup.txt' }
```

`loadManifest` 是同步函数，返回：

```js
{
  manifest,          // manifest JSON 对象（只读引用）
  manifestPath,
  manifestSha256,
  dataPath,
  sourceSha256,      // 已与 manifest.source.sha256 核对
  groups,            // 含完整/不足数量，不补造
  levels,            // 44 组按 manifest 顺序展开的 4,400 个选中条目
  forGroup(groupId),
  createPuzzleHandle(ref, options),
  getPuzzle(ref, options),
  puzzle(ref, options),
}
```

`levels[i]` 是公开的选题条目，不含原始棋盘或真值。字段包括
`index/key/groupId/id/name/lineNo/rule/rules/ruleCodes/rulesMetadata/metadata/side/
difficulty/suffix/identifier/size/N/mines`。`key` 形如
`normal:C:5x5/[C]5x5-10-7374`，全局唯一。

创建句柄的三种等价形式：

```js
const p1 = createPuzzleHandle(ds, 'normal:C:5x5/[C]5x5-10-7374');
const p2 = ds.createPuzzleHandle(ds.levels[0]);  // 用未选入 manifest 的条目会抛错
const p3 = createPuzzleHandle(entry);            // entry 来自 ds.levels/forGroup
```

`ref` 可以是唯一的题目 `name`、`levels[i]` 条目、manifest 的 `{name,lineNo,id,...}`
条目，或唯一的题目 `id`；跨组重复的 `id` 会明确报告歧义。

句柄 `p` 提供：

```text
key, index, groupId, id, name, lineNo
rule, rules[], ruleCodes[], rulesMetadata, metadata
options, size, N, mines, difficulty, suffix, side, identifier
rows / initialRows           // 每次访问返回新的字符串数组
getInitialRows()             // 同上
getOptions()                 // options 的副本
revealCell(cell, kind)       // kind: 'safe' | 'mine'；返回游戏显示字符或抛错
readRevealed(cell, kind)     // revealCell 的别名
applyReveal(rows, cell, kind) // 返回更新后的新 rows 数组
```

`cell = r*N + c`，0-based 行优先。`revealCell` 会核对真实雷值：对雷调用 `safe`、对安全格
调用 `mine` 都会抛错；普通格返回上表中该格安全揭开后的真实字符，雷返回 `F`。因此 runner
不需要也不应该读取隐藏的 `truth` 或 `clueRows` 数组。

句柄不暴露 `content`、`truth`、`clueRows` 属性；原始题库内容、隐藏读数和真值保存在模块
闭包内。传给证明器的只能是由 `rows`、规则 `options` 和当前轮最小 `evidence` 组成的输入：

- `p.options` 与当前规则的解释有关，可以传给证明搜索器。
- `p.mines` 只是数据溯源/审计元数据，**不得**当作总雷数线索传给证明器；只有本轮最小
  `evidence` 明确包含 `total` 时，证明器才可使用总雷数。
- 每次提示后把目标格的 `revealCell` 结果写回 `rows`，再重新计算下一轮；雷目标写 `F`。

典型 runner 循环：

```js
for (const level of ds.levels) {
  const p = createPuzzleHandle(level);
  let rows = p.getInitialRows();
  // const hint = computeHints(p.N, rows, p.options);  // 不传入 p.mines
  // const kind = hint.value === 1 ? 'mine' : 'safe';
  // rows = p.applyReveal(rows, hint.cell, kind);
}
```

特殊规则 `W L M N X` 的句柄由 `game_clue_decoder.js` 的 `decodeLevel` 结果驱动；
`loadManifest` 只按 manifest 的选择集合创建句柄，不会给 `S` 创建普通规则句柄。

## 7. 证据边界与使用限制

- `scan_levels.js` 只读游戏题库；写操作仅为命令显式指定的 manifest 输出路径。
- 不把 manifest 当作证明输入；证明器应收到当前盘面、当前最小 `evidence` 及该轮的选项。
- 不按文件顺序或前 100 条冒充无叹号组；所有组均由 `GetPuzzles` 重放选出。
- `game_clue_decoder.js` 负责特殊规则读数；本模块的普通 reader 只覆盖
  `V/C/D/Q/O/T`，不根据解猜 `M/L/N/X/W` 的显示值。
- 外部 manifest 的 `audit` 保留了所有菜单集合的实际选择数，供后续决定是否调整扫描范围。
