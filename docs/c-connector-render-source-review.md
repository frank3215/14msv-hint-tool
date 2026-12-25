# C 单格连接者普通来源图卡修复审阅

基线：`5fd42c88b28f0bc3e710a14c783306db49e7efe3`（`5fd42c8`）。
审阅对象：`hint-tool/proof_conn_reach_group_view.js`。

## 问题与冻结数据

冻结数据位于
`/home/cgf/文档/GitHub/14msv-proof-scan-data/frozen-replay-5fd42c8-cohort`。
`runs/C-5/results.jsonl` 共 2128 条，其中 2029 条 `replayed`、99 条
`error`。99 条错误完全相同，均为公共 HTML/text 写出器抛出：

```text
单格连接者上界图卡：当前计数来源不属于本视图可解释的总雷数或余组
```

这 99 条在公共证书重放中都已通过，只是旧 View 只识别旧的“总雷数→余组”
计数来源，未识别真实普通 `source`。逐条读取冻结结果中的证明可得：

- 99 条均为 `5x5`、`[C]`、`mode=direct`、`total=null`，且只有一条授权线索；
- 99 条步骤形状均为 `source → bool.conn-single-connector-safe`；
- 99 条首步均为真实的 v2 `bound`，`rule.type=source`，
  `rule.from=[{kind:"clue",cell,value}]`；
- 目标均为空格，来源计数格组和线索读数随盘面变化，不是同一固定布局。

首条 `normal:C:5x5/[C]5x5-10-7374@r1` 的最小输入为：

```json
{
  "N": 5,
  "rows": ["..F..", "14...", ".....", "....1", "....."],
  "target": {"cell": 0, "value": 0},
  "evidence": [{"kind": "clue", "cell": 5, "value": 1}, {"kind": "conn"}],
  "conn": true
}
```

旧 View 的失败与证明正确性无关，原因是局部渲染读取边界过窄。

## 严格完整轨迹读取

修改只落在局部 `proof_conn_reach_group_view.js`，没有修改数学检查器、
搜索或共享渲染器。View 现在自行做完整公共重放，不把调用方传入的 trace
当作可信来源：

1. 先校验 v2 直接证明、根作用域、仅启用 `[C]`、盘面/初始事实/目标/授权
   线索/总雷数，并拒绝导入、假设、子分支和根 `finish` 非目标。
2. 每次读取都自行调用 `Certificate.verifyProof(structuredClone(proof))`，
   再核对公共 trace 为完成的 v2 根直接证明，步骤数、序号、scope、前后盘面
   状态和证明树步骤逐项一致。
3. 对每条记录重新核对信封字段和状态连续性：`index`、`scope=root`、
   `version=2`、无 children、`before` 接续上一步的 `after`。
4. 调用 `Certificate.directGoalSteps(trace, target)`；整条轨迹的每个序号都
   必须出现在目标真实依赖链中。额外、未使用、孤立或不受支持的步骤一律
   拒绝，不静默跳过。
5. 传入的步骤数组或 trace 必须与 View 自己重放出的完整 trace 一致。父代理
   审查时移除了初稿中允许末步补空格的兼容例外：局部几何仍成立不能授权
   调用者改写整条重放记录。旧“不泄漏后置空格”回归现在先拒绝这种改写，
   再核对规范 trace 的计数卡不提前显示后续事实。

View 只接受以下可解释链，其余链保留为未解决并报错：

- 一条真实普通来源（`bound/rule.type=source` 或 `count.source`），来源为
  授权线索或已授权总雷数，后接唯一单格连接步骤；
- 总雷数来源与线索来源先各自发表，再由第三歩写出可逐字核对的
  “全部未知格扣去线索未知邻格”的精确余组，后接单格连接步骤；
- 真实 `clue-unit` 全雷定格只可作为前置步骤，且必须直接进入实际使用的
  来源计数；不参与来源的定格会被拒绝。

每个来源都按当前重放前状态独立重算未知格、已知旗和剩余雷数，并核对
`refs`、`premises`、`facts`、`reads` 精确覆盖所需格子。`total` 只有在证明
自身带授权总雷数且来源确实引用 `{kind:"total"}` 时才可使用；C5 的 99 条
`proof.total` 均为 `null`，来源只能来自线索，正文也不写总雷数。余组
被重新计算为总未知格减去线索未知邻格；连接步骤的事实、逐格结论、读取
记录、放宽图和交集则由 `Reach.check` 与 View 独立分析共同复核。

## 图卡输出

计数卡与连接结论卡仍经公共 `View.createProofWriter(proof)` 生成。C5
普通来源样例输出 2 张卡：

1. 来源计数卡：标题直接写结论（如“蓝区恰有一颗雷”“蓝区恰有两颗雷”），
   单线索显示为序号徽标（如 ①），多格区域完整着色；
2. 连接结论卡：标题为单格字母加结论（如“A为空”），目标格用单格字母，
   多格已知雷块和交集格完整着色，正文直接说明 `[C]`、暂时允许经过的格、
   还要几颗雷以及为什么目标无法连接。留有第二颗同组雷时使用
   `api.wiki('c-single-connector', ...)` 链接到
   `proof-wiki.html#c-single-connector`。

两张卡均只使用朴实雷、空语言，不出现“名额、容量、份雷、联立、反证、
分类、假设”等抽象或证明做法术语，也不输出未替换标记。没有把普通线索
重述为额外无必要的准备卡；来源计数卡是连接步骤实际读取的中间结论。

## 新增 C5 样例与拒绝测试

新增文件都以默认 `Prover.proveHint`（无 options、无预注入步骤）找证，
再经公共 `Certificate.verifyProof`、`renderProofText`、`renderProofHtml`
和 View 检验：

- `c5-render-source-original.js`：冻结首条
  `normal:C:5x5/[C]5x5-10-7374@r1`。线索读数为 1，格组恰有 1 颗雷；
  目标 0 的格组邻格为 1，接触已知雷放宽块的格为 1、10、11；因上界只剩
  1 颗雷，没有第二颗同组雷可作连接者。2 张卡。
- `c5-render-source-promoted.js`：冻结的
  `normal:C:5x5/[C]5x5-10-7234@r6`。把条件推广为线索读数 2、5 格格组
  恰有 2 颗雷，仍无总雷数；目标 4 的格组邻格为 9，接触放宽雷块的格为
  12、13、14，两集合无交集，走第二颗雷连接者与 Wiki 链接分支。2 张卡。
- `c5-render-source-support.js`：两个样例共用，核对无 options 搜索、完整
  公共重放、无总雷数、公共 HTML/text、线索序号、区域着色、单格字母、
  结论标题与朴实措辞，并加入严格拒绝项：截断 trace、篡改 trace、仅伪造
  证明而沿用旧 trace、公共证书接受的额外且未用的 `capacity` 来源、目标
  之后追加有效 `count.source`、以及末步注入雷或空格。上述均被拒绝。

## 旧 c-single-connector 保证

以下命令均通过：

```text
node hint-tool/pattern_cases/c6-7160-r19-support.js c6-7160-r19 c6-7160-r19-promoted
PASS c6-7160-r19 · source → source → count.remainder → bool.conn-single-connector-safe · 2 张图卡
PASS c6-7160-r19-promoted · clue-unit → source → bool.conn-single-connector-safe · 3 张图卡
```

```text
node hint-tool/check_pattern.js c6-7160-r19 c6-7160-r19-promoted
PASS c6-7160-r19 · source → source → count.remainder → bool.conn-single-connector-safe
PASS c6-7160-r19-promoted · clue-unit → source → bool.conn-single-connector-safe
```

旧支持脚本中的原子边界、总雷数移除拒绝、`[C]` 移除拒绝、公共余组生成以及
`checkCountCardDoesNotLeak` 均保持通过；旧推广的“前置 `clue-unit` 全雷定格
＋总雷数来源＋单格连接”仍输出 3 卡。

新增样例验收也通过：

```text
node hint-tool/pattern_cases/c5-render-source-support.js
PASS c5-render-source-original · source → bool.conn-single-connector-safe · 2 张图卡
PASS c5-render-source-promoted · source → bool.conn-single-connector-safe · 2 张图卡

node hint-tool/check_pattern.js c5-render-source-original c5-render-source-promoted
PASS c5-render-source-original · source → bool.conn-single-connector-safe
PASS c5-render-source-promoted · source → bool.conn-single-connector-safe
```

## 99 条单次真实批量验收

从冻结 `inputs/C-5.jsonl` 原样抽出 99 条失败记录的 `id` 与 `proverInput`，
写入 `/tmp/c5-render-source-99-inputs-5fd42c8.jsonl`
（SHA-256 `698c231c932e9ffeec082a93beca672ebf0ab287de4347ab308291ba615a990f`），
仅运行一次批量重放：

```text
node hint-tool/replay_frozen_hints.js \
  /tmp/c5-render-source-99-inputs-5fd42c8.jsonl \
  /tmp/c5-render-source-99-run-5fd42c8-a
```

结果目录：`/tmp/c5-render-source-99-run-5fd42c8-a`。

- manifest：`state=completed`，`errors=[]`，`sourceUnchanged=true`，
  `selectedFilesStableDuringRun=true`，`statusStableDuringRun=true`；
- 99 条全部经真实无 options `proverInput` 调 `Prover.proveHint`，并调公共
  `renderProofText` 与 `renderProofHtml`；`replayed=99`、`error=0`、
  `no-proof=0`、记录级错误 0、证书失败 0；
- 99 条均通过公共审计，分类 `verified-simple-candidate`；
- 99 条实际 `renderedCardCount` 均为 2，共 **198 张卡**；审计
  `audit.renderedCardCount` 也均为 2；
- 99 条证明均为 `source → bool.conn-single-connector-safe`，`total` 均为
  `null`；
- 99 份公共 HTML 文件全部存在且长度与记录一致；HTML 均含 2 张图卡、
  线索序号徽标和区域着色，正文均含单格字母的“为空”结论标题；
- 其中 16 条为上界 2、需要检查第二个连接雷的样例，HTML 含
  `c-single-connector` Wiki 链接；其余 83 条走上界 1 分支；
- 99 份文本与 HTML 均不含抽象术语或“盘面共有/总雷数”措辞。

## 覆盖、剩余与文件

C5 冻结错误覆盖为 **99/99**，`error` 剩余 **0/99**，实际输出 **99×2=198
张卡**。本次未扩大证据、未注入总雷数、未轮换目标、未重排提示，也没有
二次批量重放。

仍保留未解决的是一般 C 连接证明中本 View 无法用朴实雷空语言逐步解释的
来源与中间链，例如 `capacity`/`triple` 等非普通线索来源、额外 `source`/
`sum`/`project`/`intersection` 步骤、多步余组、带分支或假设的证明，以及
与完整公共 trace 不一致的传入轨迹。它们会继续明确报错，不兜底、不忽略
步骤；C5 这 99 条中没有此类剩余。

限定写集内实际修改或新增：

- `hint-tool/proof_conn_reach_group_view.js`
- `hint-tool/pattern_cases/c5-render-source-original.js`
- `hint-tool/pattern_cases/c5-render-source-promoted.js`
- `hint-tool/pattern_cases/c5-render-source-support.js`
- `docs/c-connector-render-source-review.md`

未提交，未使用浏览器。其他工作树中已有改动属于其他代理，未触碰。
