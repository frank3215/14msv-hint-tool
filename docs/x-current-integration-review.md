# X 来源并集当前共享接线审核

状态：已按当前 HEAD 核对生产接线、冻结权威输入、公开重放、公开渲染和公共审计。本审核只读生产代码，
仓库内只写本文件和另外三份 X 审核报告，`/tmp` 产物按要求独立保存。没有修改任一 JS、共享渲染、Wiki
或 `DATA` 记录，也没有提交或推送。

## 当前实际接线

当前 HEAD 为 `258d339a409ec67a565a47abd93060d3c4b40e6c`，分支为 `scan/simple-direct`。
以下五个生产 JS 文件在该工作树中均无未提交改动，页面脚本引用和 `DATA` 状态也一并核对：

- [proof_operators.js](../hint-tool/proof_operators.js) 第 1785 至 1786 行在通用生成队列中检查
  `c?.cross && XOverlapTightSource`，并调用 `XOverlapTightSource.propose(c, snap, objective)`。
  无 options 的公共 `P.proveHint` 会经过这条生成队列。
- [proof_algebra_view.js](../hint-tool/proof_algebra_view.js) 第 1147 至 1149 行在直接、无子分支的
  v2 证明中调用 `XOverlapTightView.render(proof, trace)`，并直接返回该视图的 writer 与 cards。
  公共 `P.renderProofText` 与 `P.renderProofHtml` 会进入这里。
- [scan_proof_audit.js](../hint-tool/scan_proof_audit.js) 第 1092 至 1099 行用完整 `trace` 调用同一
  `XOverlapTightView.render`。当实际卡存在且每个来源读数都为 1 时，它才把这些记录加入
  `readableRecords`，借此给予 `checked-readable-relation` 审核结果。
- [index.html](../hint-tool/index.html) 第 889、918、921 行与
  [index-friendly.html](../hint-tool/index-friendly.html) 第 897、926、929 行已加载 X 来源脚本、
  X 视图脚本与 Algebra 视图脚本。本轮没有运行浏览器，浏览器视觉结论留给后续父审核。
- `DATA/current-work.json` 的 `readyUnintegrated.X` 仍写“Shared default still not wired”。
  这条 ledger 记录与当前生产代码不一致。按本轮写集限制，`DATA` 未改。

因此，`docs/x-overlap-parent-audit.md`、`docs/x-overlap-third-review.md` 与
`docs/x-overlap-readable-counter-audit.md` 中旧的“未共享接线”描述均属于历史正文。
`x8-7470-r45-support.js` 返回的 `integration.sharedProofRenderUsesView:false` 与
“独立视图仍待读者侧验收后接线”也是过时诊断字段。它们没有导致旧断言失败，support 实际退出码为 0。

## 冻结权威来源与 fixture 核对

权威扫描基线工作树为 `/home/cgf/文档/GitHub/14msv-hint-tool-scan-baseline`，提交
`6e07c601cb06af70b8c524b71d4e214e1d4c6c06`。目标提示
`normal:X:8x8/[X]8x8-26-7470@r45` 的冻结记录为：

- `/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/X-8/hints.jsonl`
  第 2086 行，完整记录中的 `proverInput` 是本次唯一原盘输入。
- `/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/X-8/gaps.jsonl`
  第 1 行，记录同一 `@r45` 的盘面、目标、证据和当时的 `audit_failed` 历史结果。
- `/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/22e56322e6e1d6c5.json`，
  文件 SHA-256 为 `509383fb5eec86a66f0cc8fcfe17025f1348c3ae5a015e42c68068fb0ec75f74`。
- `/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/X-8/cases/normal_X_8x8_X_8x8-26-7470-eeca323675-r45-c7.json`，
  文件 SHA-256 为 `4486b3c66ab5ddb681ba172ea01cc80172dcc3e80a03907b7b20f38c7d78ed14`。

`research.hintRecord.proverInput`、case 文件 `hint.proverInput` 与 `replayInput` 均与冻结
`hints.jsonl` 第 2086 行的 `proverInput` 逐字段相等。`gaps.jsonl` 的 `rows`、`target`、
`evidence`、`total` 也与该输入一致。

原盘输入键依次为 `N, rows, target, evidence, cross, reach, total`。按
`JSON.stringify(hintRecord.proverInput)` 计算，输入长度为 326 字节，SHA-256 为：

```text
ba36567ecc88a898e0aea00e1e00b018ed658ec9c4a940af3889db13bf8b90bc
```

目标的冻结记录为 `{ cell:7, value:0 }`，即第 0 行第 7 列安全格。

证据只含三项：

1. `{ kind:"clue", cell:5, value:3, cross:true, reach:2 }`
2. `{ kind:"clue", cell:23, value:1, cross:true, reach:2 }`
3. `{ kind:"total", value:26 }`

`pattern_cases/x8-7470-r45.js` 与 support 中的 `ORIGINAL` 均与冻结盘面、目标、两条授权线索、
总雷数、`cross` 与 `reach` 一致。原盘调用只传该冻结 `proverInput`，没有补入盘面其他数字线索或额外约束。
生成的证书 `proof.clues` 也只有 `(5,3)` 与 `(23,1)`，公共证据边界审计通过。

推广输入来自仓库中的固定公开 fixture，仅把 fixture 已列出的来源线索和总雷数写入 `evidence`：

| 盘面 | 来源读数 | evidence 条数 | `JSON.stringify(input)` SHA-256 |
| --- | --- | ---: | --- |
| 原盘 | `[1,1]` | 3 | `ba36567ecc88a898e0aea00e1e00b018ed658ec9c4a940af3889db13bf8b90bc` |
| 真三来源推广 | `[1,1,1]` | 4 | `84db95e5f9ced6de880f84f34056227c5d22ae8b4256c43d34b29dd7c2606ec8` |
| 四来源分页推广 | `[1,1,1,1]` | 5 | `7fa4efb03575c446b615f17f8e65e34962dd9141c7f2b01fa0a9e8f8a23dc54c` |
| 六来源分页推广 | `[1,1,1,1,1,1]` | 7 | `b76255b73208ae211104b4b404c00424fcf798ea0185c1434879faf3d9b2ba6f` |

四份输入均由 `P.proveHint(input)` 直接调用，没有 options，没有预填候选证明，也没有通过私有 Cases 服务补步骤。

## 标准命令与 support

标准验收入口只运行一次：

```bash
node hint-tool/check_pattern.js x8-7470-r45 x8-7470-r45-promoted
```

结果为退出码 0，两项均通过：

- 原盘 8 步公开证明：`x.count-source ×2 → source-cover → source ×2 → partition-tight → remainder → bool.unique-intersection`。
  移除关键 `reach=2` 条件后，待测 `x.count-source` 被公共校验器拒绝。
- 真三来源推广 10 步公开证明：`x.count-source ×3 → source-cover → source ×2 → partition-tight → source-cover → remainder → bool.unique-intersection`。
  关键线索前提被移除后，待测 `x.count-source` 被拒绝。推广盘的任意两条来源加总额仍允许目标为雷或为空，
  三条来源全部参与目标祖先链。

必要 support 运行一次：

```bash
node hint-tool/pattern_cases/x8-7470-r45-support.js
```

结果为退出码 0。support 覆盖原盘、三来源、`outside=0`、`anchor-two`、四来源与六来源六个盘面，
以及 trace 截短、额外无关祖先、derived count 伪装授权来源、零锚点等拒绝测试。

旧 support 元数据中有两处文字漂移，但没有失败断言：

- 返回的 `integration.sharedProofRenderUsesView` 仍为 `false`，`reason` 也仍说 view 待接线。
  当前 `proof_algebra_view.js` 与公共渲染实际使用 X view，当前状态以代码和下面的公开产物为准。
- `x8-7470-r45-many.js` 的注释写“six actual cards”，运行时实际为 7 张卡，support 的现行断言也为 7 张。

按本轮限制，没有修改 support 去改写这些历史字段，也没有放宽或删除任何测试。

## 公开产物、实际卡数与分类

本轮新建唯一目录：

```text
/tmp/x-overlap-integration-review-4uz83w
```

其中保存：

- `summary.json`：四盘输入哈希、来源读数、view 信息、实际卡、audit、readerPending、生产文件 SHA-256 与支持盘对照。
- `<case>.input.json`、`<case>.proof.json`、`<case>.replay.json`、`<case>.audit.json`。
- `<case>.public.txt`、`<case>.public.html`、`<case>.x-view.html`。
- `support-current.out` 与 `support-current.err`。

`<case>` 分别是 `original`、`three-source`、`four-source`、`six-source`。
每份 `.replay.json` 都保存公共 `P.verifyProof` 的 `ok`、`errors` 与完整 `trace`。

四盘结果如下：

| 盘面 | 直接步数 | 并集外未知格 | 实际卡数及分类 | public replay | audit 分类 | `readerPending` |
| --- | ---: | ---: | --- | --- | --- | --- |
| 原盘 2 来源 | 8 | 2 | 1 张来源卡 + 3 张收束卡 = 4 | `ok=true`，`errors=[]` | `verified-simple-candidate`，`unmet=[]` | `false` |
| 真三来源 | 10 | 2 | 1 张来源卡 + 3 张收束卡 = 4 | `ok=true`，`errors=[]` | `verified-simple-candidate`，`unmet=[]` | `false` |
| 四来源 | 8 | 0 | 2 张来源页 + 1 张分页汇总 + 3 张收束卡 = 6 | `ok=true`，`errors=[]` | `verified-simple-candidate`，`unmet=[]` | `false` |
| 六来源 | 10 | 0 | 3 张来源页 + 1 张分页汇总 + 3 张收束卡 = 7 | `ok=true`，`errors=[]` | `verified-simple-candidate`，`unmet=[]` | `false` |

三张收束卡依次说明并集恰有多少雷、选定来源的独有组至少有多少雷、目标重叠组为空。
四来源与六来源的每张来源页只列两个来源，汇总卡不画格组颜色，并重述全部来源线索与页上界。
四盘 `Audit.auditProof` 的 `renderedCardCount` 分别为 4、4、6、7，均保留
`human-review-required` 标志与 `needsHumanReview=true`，所以准确状态是可读候选，仍待最终人工审核。

四盘中 `P.renderProofText` 与 `Algebra.renderUnifiedProofText` 逐字一致，
`P.renderProofHtml` 与 `Algebra.renderUnifiedProofHtml` 逐字一致，
`Algebra.unifiedProofCards` 的标题和正文也与独立 `XOverlapTightView.render` 一致。
这证明公共文本、公共 HTML、页面 Algebra 与公共 audit 实际使用 X 图卡。

## view 的完整 trace 与 scope 边界

`XOverlapTightView.analyze` 不只检查算子名，它还要求：

1. 证明为 v2、`cross=true`、目标为空、`mode="direct"`，根节点直接且没有假设或导入。
2. `proof.root.steps` 与重放 `trace.steps` 等长，且逐索引的 step JSON 相同，所有 entry 都无子分支。
3. 引用表按 `kind:scope:id` 建索引，跨 scope 的同名 id 不会串用。
4. 从最终目标 entry 反向展开全部前提，所得祖先集合大小必须等于整份 trace 的 entry 数。
   公共重放接受但卡面没用到的无关步骤会使视图返回 `null`。
5. 每个来源必须能沿 `x.count-source` 与 `reduce-known` 追到 `proof.clues` 中明确授权的 X 线索。
   零或负锚点由更早的一步结论承担，并集视图拒绝退化链。

因此，本轮四盘的所有 8、10、8、10 步都处于目标祖先链上，没有隐藏的备用推导。
三来源卡由同一生产搜索入口按实际来源组合生成，两个 `source-cover` 分别服务总并集上界与其他来源上界。

## readerPending 与多读数限制

当前生产 `XOverlapTightView.render` 的返回值不含 `readerPending` 字段。
该旗帜来自 support 的 `readerBurden` 审核函数。本轮实际结果是：

- 原盘 `[1,1]`、三来源 `[1,1,1]`、四来源 `[1,1,1,1]`、六来源 `[1,1,1,1,1,1]` 全为 1，
  support 和本轮摘要都记 `readerPending=false`。共享审计也把来源全 1 的四盘列为可读候选。
- `outside=0` 的两来源 `[1,1]` 同样为 `false`，第四卡跳过空的“线外全部为雷”步骤。
- `anchor-two` 的两来源读数 `[2,2]`、总额 4，虽然视图能产生 4 张卡并走 `count.fill`，
  support 仍明确记 `readerPending=true`，原因是读者还要比较并相减 4、2、2。
  公共 `Audit.auditProof` 对该盘返回 `classification="unreviewed"`，没有任何
  `checked-readable-relation` 标志。

所以当前能够确认的是单位读数来源链的可读候选资格。多读数链虽然可以生成数学证书和卡面，
仍可能包含算术负担，不能据此宣称所有 X 来源并集证明都不需要口算。

## 仍未接入的确切范围

1. **derived count 的 prefix 链仍未接入。** 生产 `XOverlapTightSource.propose` 可以读取当前作用域中
   已发表的 exact count 或 bound，但 `XOverlapTightView` 只接受可追到授权 X 线索的来源。
   derived count 会让视图返回 `null`，即使生产证书已经通过公共重放。
2. **prefix 展示文件尚未进入共享链。** 工作树中的 `hint-tool/proof_x_overlap_prefix_view.js` 是未跟踪文件，
   `proof_algebra_view.js`、`scan_proof_audit.js` 和两个页面脚本列表均未引用它。
   多阶段来源展示仍停留在设计记录，不能作为已交付卡面。
3. **多读数可读性未全面验收。** 共享 audit 的门槛是来源读数全为 1。任意不同读数的来源组合仍需单独审核算术负担。
4. **人工审核与视觉审核仍为独立步骤。** 四盘 audit 的 `needsHumanReview` 均为真。本轮未运行浏览器，
   也没有可据以声明父视觉通过的原截图。`/tmp/x-overlap-integration-review-4uz83w` 中的公共 HTML 留给后续父审核原盘与推广卡面。
5. **历史元数据仍会误报。** `DATA/current-work.json` 与 support 的旧 `integration` 字段仍保留“未接线”文字。
   本轮只读生产、不改 `DATA` 与 JS，当前事实以本报告和四盘可复现产物为准。

## 生产文件校验值

以下 SHA-256 取自当前 clean 文件：

- `proof_operators.js`: `723844e5bd4e09c0c17d2c75219810952d7fd81812ac7a9d9f3539fb734cc023`
- `proof_algebra_view.js`: `208f86cee32c3583cda0744716aeffec3f11000fe42003264a6187842fceeaeb`
- `scan_proof_audit.js`: `1d52e5e384e288ed80d46d9ea61605a89b68e1ca57f39cfd7ff0c3477dceec4a`
- `proof_x_overlap_tight_source.js`: `7198e93d5d7385f9bd92d5f561f92281fa952d189edf132d9ec7fabd5b8c67db`
- `proof_x_overlap_tight_view.js`: `6d184c9490e177e551ca632d161b8da24b6a2bc4abad81e8cdf215d68f05169c`
