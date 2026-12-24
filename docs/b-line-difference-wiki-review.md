# [B] 行差通用性质 Wiki 片段审查

## 交付范围

- 新增 `docs/b-line-difference-wiki-fragment.html`。
- 新增本审查记录 `docs/b-line-difference-wiki-review.md`。
- 未修改共享 Wiki、`proof_balance_count_source.js`、`proof_balance_count_view.js` 或其他生产文件。

## 依据

已先读以下文件，并按其约束撰写：

- 根目录与 `hint-tool/` 下的 `AGENTS.md`。
- `hint-tool/proof_balance_count_source.js`：`b.line-difference` 只比较两条不同行列，用 `flagsB - flagsA` 给出两侧独有未定格的精确雷数差，不读取 `total`，也不固定共同雷数。
- `hint-tool/proof_balance_count_view.js`：公共 writer 的读法为行列雷数相同、共有格在两边各算一次而抵消、已知安全格不算，目标格固定字母、其他格组用色区。
- `hint-tool/pattern_cases/b5-7172-r0.js`：零差单格与两格比较，后续借必有雷子组推出目标格为雷。
- `hint-tool/pattern_cases/b-balance-promoted.js`：可变长度格组计数与一条 `b.line-difference` 的组合，不依赖固定盘面规模。

## 片段内容核对

- 锚点是 `b-line-difference`，标题是「两条行列去掉共有格后比较雷数」，目录链接使用同一锚点和标题。
- 开篇先说明 [B] 的共同行列雷数，并明确它不代表总雷数，其他线索数字不参与。
- 两个图都用游戏原生的「雷 / 空 / ?」和已知安全格表达盘面，没有引入字符坐标或字母变量；颜色只强调交点、单格、另一侧格组、已知旗和目标格。
- 零差三阶小盘先问「橙框两格能同时是雷吗」，再用整行整列同雷数、共有点同算两次而抵消，直接得到两边剩余雷数相同，因此另一侧至多一颗雷。
- 有旗差的二阶小盘先比较上行与左列，交点抵消后上行只余一面已知旗，左列只余一格，直接得到该格是雷，没有反证、分类讨论或算式加减。
- 「必有雷子组」单独写成直接推论：单格把另一侧整组压到至多一颗；另一侧既有子组保证至少一颗，整组至多又至少一颗，与整组同数的单格便是雷。没有把后台枚举或搜索排序写进正文。
- 通用说明覆盖两行、两列、一行一列，以及交点位置、格组大小、旗数和单格所在侧的任意变化。已知旗不等时也写明了差额方向，避免把「单格」无条件说成让另一边至多一颗。
- 正文没有固定共同雷数，没有总雷数证据，没有读取盘面其他数字，也没有给出解题操作建议。

## 两种最小有效例

以下记录来自 Wiki 片段最初的原子审查：直接核对 `proof_balance_count_source.js` 的 `analyze` 与 `check`，并重放该步发表的精确颜色差命题，`total` 为 `null`。当时的 support 入口已经移除；当前 support 不导出 registry 或 runtime，也不提供私有搜索。最新验收使用不带 options 的 `P.proveHint` 和公共 `P.verifyProof`，见 `research-b5-7172-r0.md`。原盘与真实推广默认分别为八步、七步，均呈现三张卡；不能用本节旧入口记录代替默认搜索验收。

### 零差：三阶盘面

盘面行为 `['..?', '...', '...']`，比较第一行与第一列，目标取第一行独有的单格 `cell 1`。

- 共有交点是 `cell 0`，两边已知旗数相同。
- 原子给出：`positive = [1]`、`negative = [3, 6]`、`value = 0`；`Source.check` 接受，读取交点和两条线的全部格，缺少 `balance:true` 时拒绝。
- 公共 `replayNode` 对该单步证书返回 `proved`，已发表的精确关系为单格 `1` 与两格 `[3, 6]` 雷数相同。
- 独立穷举只用于审查样例有效性，不写入 Wiki 正文：满足每行每列同雷数的模型里，共同雷数可以取 `0`、`1`、`2`，目标格也可以分别为空或雷。因此结论来自行差关系，没有暗中固定共同雷数。
- 三阶是一行一列带公共交点、抵消后又能出现「一边单格、另一边两格」的最小尺寸。二阶的一行一列在抵消后两边都只剩一格，展示不出另一侧被压到至多一颗。

### 有已知旗差：二阶盘面

盘面行为 `['.F', '..']`，比较第一行与第一列，目标取第一列独有的单格 `cell 2`。

- 共有交点是 `cell 0`；第一行有一面已知旗，第一列没有。
- 原子给出：`positive = []`、`negative = [2]`、`value = -1`；`Source.check` 接受并读到交点、旗和该未定格，缺少 `balance:true` 时拒绝。
- 公共 `replayNode` 对该单步证书返回 `proved`，精确关系说明第一列这格承担了上行已有的那颗旗的雷数。
- 独立穷举只用于审查样例有效性：共同雷数可以取 `1` 或 `2`，无论取哪一种，`cell 2` 都是雷。除目标格外，两个问号同时为空或同时为雷，分别对应这两个共同值。
- 二阶是最小尺寸：一行一列已经能有一个公共交点，并在交点外各留一格，其中一格放已知旗即可形成旗差。

## 生产入口与公共回放

执行：

```text
node hint-tool/check_pattern.js b5-7172-r0 b-balance-promoted
```

结果：

```text
PASS b5-7172-r0 · count.source → b.line-difference → b.line-difference → n.difference-upper-bound → count.project → count.remainder → bool.difference-implication → bool.cover；关键前提移除后拒绝 b.line-difference
PASS b-balance-promoted · count.source → count.source → b.line-difference → b.line-difference → count.compare → count.compare → count.compare → n.difference-upper-bound → count.fill；关键前提移除后拒绝 b.line-difference
```

`b5-7172-r0` 核对零差单格与必有雷子组组合成目标雷；`b-balance-promoted` 核对变长格组和多次行差关系进入同一生产搜索、公共重放与校验链。两条都没有改成固定盘面或固定雷数。

片段另经 HTML 标签闭合与内容静态核对通过：目录链接只指向 `#b-line-difference`，正文含原生格子与重点色类，未出现工作约定中的抽象、反证、分类、假设、枚举或操作建议措辞。

## 结论

片段满足锚点、标题、先背景后独立小盘、原生雷空问号表达、直观直接证明、不固定共同雷数、不引入总雷数或其他数字、可变行列与格组等要求。两个最小样例均通过原子检查与公共重放，现有两个生产样例也通过同一条验收命令。
