# 冻结提示重放 CLI

`hint-tool/replay_frozen_hints.js` 对冻结扫描的 `hints.jsonl` 做保守重放，留下可复核的单条输入、求解结果、公共证书重放、渲染和审计证据。它不启动扫描器，不写 `reviewed-hint-resolutions`，不修改 census，也不读取网页偏好。

## 命令

```bash
node hint-tool/replay_frozen_hints.js <source.jsonl> <new-output-dir> [--id <id> ...]
```

`--id` 可重复。每个 `--id` 按原字符串精确匹配源记录的 `id`。重复给出的相同 `--id` 只保留一次。没有 `--id` 时重放全部记录。未命中的任何 `--id` 都会写入清单、输出到标准错误并使进程以非零状态结束。

被选中的源记录如果出现重复 `id`，只保留并重放第一次出现的记录。后续同 `id` 记录不再传给求解器，其首次行号和重复行号写入 `duplicateSourceIds`，次数写入 `duplicateSourceRecords`，同时写入清单 `errors` 和标准错误，进程以非零状态结束。即使重复记录携带不同 `proverInput` 也不会合并或覆盖首条输入。

`<new-output-dir>` 必须尚不存在。父目录不存在时可以创建，目标路径本身已存在时直接拒绝，不覆盖已有文件。

## 输入边界

源文件按原始行号逐行读取和解析。非空行必须是 JSON 对象，且具有非空字符串 `id` 与对象类型的 `proverInput`。

重放只从该记录读取 `record.id` 和 `record.proverInput`。求解输入完全来自 `record.proverInput`，不会读取记录顶层的 `N`、`rows`、`target`、`evidence`、`total`、`ruleOptions`、`proof`、`audit` 或其他字段来补齐线索、总雷数或规则开关。

求解前对 `proverInput` 执行以下步骤。

1. 计算 `proverInputJson = JSON.stringify(input)` 及其 SHA-256，计算 `evidenceSha256` 为 `JSON.stringify(input.evidence)` 的 SHA-256。若记录没有 `evidence` 属性，`evidenceSha256` 为 `null`。
2. 对原记录里的 `record.proverInput` 递归执行 `Object.freeze`，也就是深冻结的是原记录输入本身。另用 `structuredClone` 生成独立的 `solverInput`，该求解输入不冻结。
3. 只传一个参数调用 `hint-tool/prover.js` 导出的 `P.proveHint(solverInput)`。不传 `options`、偏好、时间限制或搜索预算。
4. 用深比较核对 `solverInput` 与冻结原输入完全相同，结果写入 `inputUnchangedAfterProve`。
5. 审计和重放使用另外的深复制，并在结束后再次核对原输入，结果写入 `inputUnchangedAfterAudit`。

生产搜索限额不受此 CLI 修改。这里没有额外的定理预算、样例规模上限或人为超时。

## 公共重放与审计

对求解结果中的证书执行以下公共检查。

1. 从 `hint-tool/proof_certificate.js` 调用 `Certificate.verifyProof`，完成公共证书重放。结果写入 `certificateVerification`，其中 `trace` 只摘录版本、状态、范围、步骤数和假设数，不重复存放整条 trace。
2. 调用公共 `P.renderProofText` 和 `P.renderProofHtml`。文本原样写入 JSONL 的 `text`。HTML 写入独立文件，JSONL 保存 `htmlPath`、`htmlRelativePath`、`htmlSha256` 和 `htmlLength`。
3. 对输入深复制和结果深复制调用 `hint-tool/scan_proof_audit.js` 的 `Audit.auditProof`。完整审计对象写入 `audit`，并把审计给出的 `classification`、`needsHumanReview`、`renderedCardCount` 同时放在结果行顶层。

审计结果原样保留。`human-review-required` 标记和 `needsHumanReview: true` 不会被删除或改成已审核。`verified-simple-candidate`、少量枚举候选和其他分类都只是审计分类，不构成人工审核结论，也不会触发任何审核清单写入。

## 输出目录

一次运行只写调用者指定的新目录。

- `manifest.json`：开始时先写 `state: "running"` 的清单，结束时用临时文件加原子改名更新为 `completed` 或 `failed`。清单记录开始和结束时间、总耗时、源文件起止 SHA-256 与文件状态、`rendererVersion`、仓库状态、完整统计和运行错误。进程被中断时，已写的结果和 HTML 保留，清单仍可显示运行中状态。
- `results.jsonl`：每条实际重放或解析出错的记录占一行，按源文件原顺序写出。因源内重复 `id` 被跳过的后续记录不写结果行，首条结果保持不变。每行包含完整 `input`、`proverInputJson`、两个哈希、原始 `id`、源文件绝对路径 `source`、一基行号 `line`、完整 `result`、`certificateVerification`、完整 `audit`、分类、实际卡片数、文本、HTML 路径、分阶段耗时和 `errors`。
- `html/line-XXXXXXXX.html`：一张证书对应一个独立 HTML 文件，文件名使用源 JSONL 的一基行号。没有证书时不创建 HTML，`htmlPath` 为 `null`。

清单中的统计覆盖扫描到的全部源行，即使使用了 `--id` 也是如此。字段包括 `sourceLines`、`blankLines`、`parsedRecords`、`malformedRecords`、`skippedRecords`、`matchedRecords`、`duplicateSourceRecords`、`duplicateSourceIds`、`replayedRecords`、按状态和审计分类的计数、命中的 id 与未命中的 id。`results.jsonl` 只保存本次应输出的记录，不能代替这些全量计数。

`errors` 会保留求解器返回的失败原因、公共校验错误、渲染异常、审计异常、输入被修改、源内重复 id 和源文件变化等信息。正常的 `no-proof` 结果是重放完成的一种状态，进程仍可返回零，除非同时出现未命中 id、重复源 id、坏行或其他运行错误。

## 仓库状态与冻结含义

开始和结束时分别记录以下内容。

- 当前 `HEAD` 提交。
- `git status --porcelain=v1 --untracked-files=all` 的完整状态和 `dirty` 布尔值。
- 本次 Node 进程实际加载的仓库内 `.js` 模块清单，以及每个模块的 SHA-256 和 git 状态。
- 两次快照之间，提交与已加载模块是否保持一致，写入 `selectedFilesStableDuringRun`；完整工作区状态是否一致，写入 `statusStableDuringRun`。

`rendererVersion` 取自 `scan_proof_audit.js` 的 `CARD_METRIC_RENDERER_VERSION`，同时记录 `proof_render.js` 与 `scan_proof_audit.js` 的 SHA-256。

工作区开始时已脏会被如实记录为 `repo.start.dirty: true`，但不会单独阻止重放。这样的输出只能说明当前工作树的实际行为，不能宣称为精确快照上的正式冻结验收。若重放期间提交或已加载模块发生变化，CLI 会把已加载模块稳定性记为 `false`，写入错误并以非零状态结束。后续正式验收应在干净且不变的精确快照中运行。

## 源文件稳定性

开始前以流式计算整个源文件的 SHA-256、大小、修改时间和 inode。所有源行处理完后再次以流式计算并比较。结束时若哈希或文件状态不同，或者文件已无法读取，清单记录 `source.unchanged: false` 并写入错误，进程以非零状态结束。

该检查不接受文件锁，也不阻止其他进程写文件。它能证明开始与结束时看到的字节和文件状态一致，不能阻止外部进程在运行中修改后又恢复原内容。

## 本仓库的定向验证

验证只使用已审核的两个指定 id，各自写入新的 `/tmp` 目录，没有扫描全部记录，也没有修改冻结 DATA。

```bash
node hint-tool/replay_frozen_hints.js "/home/cgf/文档/GitHub/14msv-proof-scan-data/supplemental-5439f06/P-5/hints.jsonl" "/tmp/msv-frozen-replay-p-r2-20261225-b" --id "normal:P:5x5/[P]5x5-10-8092@r2"
node hint-tool/replay_frozen_hints.js "/home/cgf/文档/GitHub/14msv-proof-scan-data/supplemental-5439f06/S-5/hints.jsonl" "/tmp/msv-frozen-replay-s-r3-20261225-b" --id "normal:S:5x5/[S]5x5-10-12508@r3"
```

两条输出清单都记录 `state: "completed"`、`source.unchanged: true`、`rendererVersion: 16`，源列表分别扫描 `1748` 行和 `2390` 行，均跳过其余记录，只重放命中的一条。两次实际运行都显示 `repo.start.dirty: true` 和 `repo.end.dirty: true`，因为当时工作区还有其他未提交文件。两次运行内的已加载模块 SHA-256 和工作区状态均保持一致，但这些记录不属于正式冻结验收。

P 的 `@r2` 记录位于源第 3 行。输出行显示 `status: "replayed"`、`result.ok: true`，`Certificate.verifyProof` 为 `ok: true`，trace 为 1 步且无假设；`classification: "verified-simple-candidate"`、`needsHumanReview: true`、`renderedCardCount: 2`，并存在独立 HTML 文件。`proverInput` 的精确 JSON 字符串 SHA-256 为 `d548eeeacc2f51f8fb7593522bf79d57f7a10d8c0c41fd7c265ec9cd12b3207b`，`evidence` 的精确 JSON 字符串 SHA-256 为 `1a4e0549282281eb194c21672720e3e2e32d2dc56f6ce353c105ee33edb80691`。源文件起止哈希均为 `78f1596938d4f396d302b5697e58b2f8f2af6c135f7aa650fd63d815401c08e0`。

S 的 `@r3` 记录位于源第 4 行。输出行显示 `status: "replayed"`、`result.ok: true`，`Certificate.verifyProof` 为 `ok: true`，trace 为 3 步且无假设；`classification: "verified-simple-candidate"`、`needsHumanReview: true`、`renderedCardCount: 1`，并存在独立 HTML 文件。`proverInput` 的精确 JSON 字符串 SHA-256 为 `2908f75c8ef04abdbf434666c20d9d3de71b312343537cb32cce8ee5105b5f27`，`evidence` 的精确 JSON 字符串 SHA-256 为 `9fac4a08f5d0939f42a4c589fa28b11c6ab3a25ede22cd0f573d49dfda7e9872`。源文件起止哈希均为 `4d04a99c731497a383cbdcfe45307bea09fccd80ae3fb09ab9001b009f152205`。

加入重复源 id guard 后没有重跑上述两条 P、S 正例。新增验证只把 P 源文件第 3 行的真实记录原样复制成两行，放入 `/tmp/msv-frozen-replay-duplicate-probe-20261225-c/source.jsonl`，再运行：

```bash
node hint-tool/replay_frozen_hints.js "/tmp/msv-frozen-replay-duplicate-probe-20261225-c/source.jsonl" "/tmp/msv-frozen-replay-duplicate-probe-20261225-c/out" --id "normal:P:5x5/[P]5x5-10-8092@r2"
```

该探针以状态 `1` 结束。清单记录 `state: "failed"`、`sourceLines: 2`、`matchedRecords: 2`、`replayedRecords: 1`、`duplicateSourceRecords: 1`，`duplicateSourceIds` 为首行 `1`、重复行 `2`。`results.jsonl` 只有一行，保留第 1 行的首条记录，证明第二条没有再次求解。清单 `errors` 记录重复 id 和两处行号。

## 限制

- 该 CLI 保存证据，不判断一条证明是否可以发布。发布或审核仍需人工看图并核对正文。
- `classification` 与 `needsHumanReview` 原样复制自 `scan_proof_audit.js`，CLI 不维护自己的审核状态机。
- 结果行含完整证书和完整审计对象，大证明会产生较大的单行 JSON。HTML 已拆成独立文件，避免把大型 HTML 再嵌入结果行。
- 源文件哈希检查不是文件系统锁。外部并发写入仍可能使读取到的内容混合，CLI 会通过起止哈希不一致报错，但无法撤销已写输出。
- 运行时不添加超时或中断重试。生产求解仍使用 `P.proveHint` 自身的预算和搜索规则。
- 仓库状态只描述本次进程加载的模块和工作区快照，不证明其它未加载文件没有在工作区中变化。
