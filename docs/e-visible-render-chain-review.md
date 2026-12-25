# E5 可见长度完整链渲染审核

基准：`5fd42c88b28f0bc3e710a14c783306db49e7efe3`

输入取自
`/home/cgf/文档/GitHub/14msv-proof-scan-data/e5-render-errors-5fd42c8.json`，
完整证明取自
`DATA/frozen-replay-5fd42c8-cohort/runs/E-5/results.jsonl`。十例的输入和冻结
完整证书均与这两份数据逐项一致。

## 原拒绝原因

十例的公共文本和 HTML 渲染都报 `尚未支持的推导图卡：eye.visible-difference`，
但真正的公共重放链开头三步本身没有问题：

1. `eye.visible-difference`
2. `eye.visible-length-lower`
3. `bool.eye-visible-length-prefix-safe`

基准版的 `proof_eye_visible_relation_view.js` 只接受这三步。八例在它们之后
还有 `bool.eye-visible-end-mine`；`7465@r4` 和 `7064@r2` 还多一组
`bool.eye-visible-prefix-safe → bool.eye-visible-end-mine`。
完整链视图要求整条根 trace 都是已解释的算子，因此先以“整链含未解释步骤”
拒绝。公共分派捕获这个拒绝后落到通用推导图卡，后者在第一步
`eye.visible-difference` 报错。也就是说，错误发生在通用回退入口，根因是
完整链视图没有解释真实链的后半段。

## 完整链校验与出卡

`hint-tool/proof_eye_visible_relation_view.js` 现在只扩大原子算子范围，仍
拒绝任何未解释或未闭合的整链。它只接受没有导入、假设、分支和总雷数的
无分支直接根证明，并且满足：

- 根步骤只能是指定五种直接算子：
  `eye.visible-difference`、`eye.visible-length-lower`、
  `bool.eye-visible-length-prefix-safe`、`bool.eye-visible-prefix-safe`、
  `bool.eye-visible-end-mine`。
- 先由公共 `Certificate.verifyProof` 重放完整证书；传入 trace 时必须与完整
  公共 trace 完全一致，根步骤与 trace 步骤一一对应，外部 trace 不能挑选
  子链或拼接片段。
- 每个步骤再次交给对应的既有独立检查器重算，核对前提、声明、`reads` 和
  精确的 `after`，结论只能引用此前已经发布的事实，且不能重复发布同一事实。
- 全部步骤都必须参与目标推导，最后状态必须推出目标；会改变盘面状态的前缀、
  长度前缀和终点雷步骤还必须实际起作用：去掉它写下的格值后，后续步骤或
  目标结论必须失效。只在读取窗口里顺带出现、对目标没有作用的状态步骤也会
  被拒绝。
- 每个已重放的原子步骤都必须恰好进入一张卡。没有跳步、过滤、忽略步骤或
  事后拼接的卡片。

卡片继续由公共 `ProofWriter` 生成：

- 关系差单独一张卡，标题和正文都写清实际使用的线索编号；读数相同时，
  标题也同时点名两条线索。
- 长度下界和消费它的长度前缀仍合成一张卡，两个已检查原子都记录在卡上。
- `bool.eye-visible-prefix-safe` 复用既有的视线前缀独立视图，各出一张卡。
- `bool.eye-visible-end-mine` 复用既有的视线终点独立视图，各出一张卡；
  一步推出多颗雷时使用同一区域和结论卡。
- 正文只写数字格自己、四个方向、已知雷、连续空格和第一颗雷，结论标题直接
  写“某格为空”“某组全是雷”或“A 是雷”等事实。新推出的单格使用单字母，
  蓝区表示同一步推出的格组，授权线索显示线索编号。没有“计数扣减”“联立
  必然”或做法式标题。

## 实际卡数

十例都经真实无选项 `Prover.proveHint(input)`，再经公共
`renderProofText` / `renderProofHtml` 出卡：

| 关卡 | 重放步骤 | 实际卡数 |
| --- | ---: | ---: |
| `normal:E:5x5/[E]5x5-10-11243@r14` | 4 | 3 |
| `normal:E:5x5/[E]5x5-10-7465@r4` | 6 | 5 |
| `normal:E:5x5/[E]5x5-10-11113@r2` | 4 | 3 |
| `normal:E:5x5/[E]5x5-10-11881@r3` | 4 | 3 |
| `normal:E:5x5/[E]5x5-10-12989@r8` | 4 | 3 |
| `normal:E:5x5/[E]5x5-10-8457@r7` | 4 | 3 |
| `normal:E:5x5/[E]5x5-10-11159@r8` | 4 | 3 |
| `normal:E:5x5/[E]5x5-10-9471@r15` | 4 | 3 |
| `normal:E:5x5/[E]5x5-10-7064@r1` | 4 | 3 |
| `normal:E:5x5/[E]5x5-10-7064@r2` | 6 | 5 |

合计 **34 张卡**，单例最多 **5 张**。八例是 3 张卡：
关系差 → 长度与空结论 → 视线终点雷；两例是 5 张卡：
关系差 → 长度与空结论 → 视线终点雷 → 视线前缀空结论 → 末次视线终点雷。
例如 `7465@r4` 依次呈现「线索 ②在上下比线索 ①多看见 1 格」
「B为空」「C是雷」「E为空」「A是雷」；`9471@r15` 的首卡为
「线索 ①和线索 ②在上下看见的总格数相同」，两条线索都显示编号。

## 阅读限制

- 只使用该轮证明最小 `evidence` 中的授权线索，以及盘面本来就已知的旗、
  已翻开数字格和 `?` 安全格。不读取其他数字线索的读数、总雷数或全盘约束。
- 只解释上述五种直接原子关系。没有新增数学算子，也没有把多轮隐藏传播、
  反证、分类讨论或“联立后必然”写成一张卡。
- 其他类型的数学步骤、含分支或假设的证明、带未解释算子的链仍然拒绝；
  不提供通用兜底图卡，也不改变数学校验器或搜索器。

## 样例与回归

新增的 E5 完整链样例都从真实无选项生产搜索入口取证明，再由公共校验与
公共 HTML/text 入口验收：

- `e5-render-chain-support.js`：十例精确输入、完整链、公共 HTML/text、
  实际卡数、公共审计及冻结完整证明一致性；另验证子集、追加步骤、格式字段、
  读取记录、结束状态和“有效但未参与目标”的前缀步骤都会被拒绝。
- `e5-render-chain-all-ops.js`：`7465@r4`，实际用到五种算子，并移除关键
  结尾雷前提检验拒绝。
- `e5-render-chain-multi-mine.js`：`7064@r1`，同一次视线终点推出两颗雷，
  并移除其中一颗的关键状态检验拒绝。
- `e5-render-chain-equal-diff.js`：`9471@r15`，读数差为零且两条线索都编号，
  并移除关键已知安全缺口检验拒绝。

原有的 `e5-11045-r4-next` 和真正推广样例
`e5-11045-r4-next-promoted` 继续由同一生产入口找到三步关系链并呈现
2 张卡，没有为了新链合并或放宽原有检查。

实际运行并通过：

```bash
node --check hint-tool/proof_eye_visible_relation_view.js
node --check hint-tool/pattern_cases/e5-render-chain-support.js
node hint-tool/pattern_cases/e5-render-chain-support.js
node hint-tool/check_pattern.js \
  e5-render-chain-all-ops \
  e5-render-chain-multi-mine \
  e5-render-chain-equal-diff \
  e5-11045-r4-next \
  e5-11045-r4-next-promoted
node hint-tool/pattern_cases/e5-11045-r4-next-support.js
```

十例公共审计均为 `verified-simple-candidate`，`renderedCardCount` 与上表一致，
公共 HTML 卡类数和文本卡数也与实际卡数一致。本次改动只落在
`proof_eye_visible_relation_view.js`、四个 `e5-render-chain-*` 样例和本报告；
没有修改数学 checker、搜索、共享 renderer 或冻结数据，没有运行浏览器，
也没有提交。
