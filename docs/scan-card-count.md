# 扫描证明的实际渲染卡片数审核

扫描审核现在记录证明写出器实际渲染了多少张证明卡，而不是证书里有多少个原子步骤。卡片数只用于展示工作量检查，不参与数学有效性判定。

## 口径

- 只统计最终证明区域里的实际证明卡。`poverview` 开局局面卡不计入证明卡。
- 原子步骤数与卡片数没有一一对应关系。一个原子步骤可能写成多张卡；后续组合步骤也可能合并为少量卡。
- 超过 `10` 张卡才标为长证明，即 `10` 张不标、`11` 张才标。该规则只增加 `long-proof-human-review-required` 标记并把 `needsHumanReview` 置为 `true`。
- 长证明仍保留原来的 `classification`、`verified` 和审计状态。数学有效的长证明不会因此变成 `invalid-proof`；原有证据拒绝、反证或分类拒绝、少量枚举 `pending` 语义均不变。
- 单卡文字量只记录，不设长短阈值，也不参与接受或拒绝。

## 输出字段

`auditProof()` 和 `auditSavedRecord()` 的返回值新增：

- `renderedCardCount`：实际渲染的证明卡数。
- `longProof`、`longProofReviewRequired`：是否超过 10 张。
- `longProofCardThreshold`：固定为 `10`。
- `cardMetric`：完整测量记录，包含来源、每卡文字量、重复结论候选和不可用原因。
- `repeatedConclusionCandidates`：实际结论标题相同的重复候选组，每组列出 `conclusion`、`occurrences`，以及各卡的 `index`、`number`、`title`、`textLength`，可回到原卡核对。
- `cardTextLengths`：逐卡可见字符数，顺序与卡片顺序一致，便于定位文字过度压缩或异常膨胀。

`cardMetric` 还含 `cards`、`totalTextLength`、`available`、`source`、`rendererVersion` 和 `reason`。`source` 记录这次测量来自 `proof-text` 还是公共 `html`，`rendererVersion` 标明卡片测量所对应的当前写出器版本。每张卡的 `titleLength`、`bodyLength`、`textLength` 只计算可见文字，不计 HTML 标签、空白和「第 N 步」「结论 N」这类卡号前缀。这些数字仅用于人工检查，没有自动阈值。

## 复用文本与 HTML 的路径

审核优先复用调用方已经生成的 `proofText`。统一写出器的标准文本每张卡是一行 `第 N 步：…`，可以直接得到实际卡数和逐卡文字量；这条路径不额外渲染 HTML。

旧版文本中有些卡写成 `N. 结论 N：…`，并且一个原子步骤可能在卡面展开成多张卡，不能可靠地按文本行一一计数。遇到这种文本，或者文本格式无法确认一一对应时，才调用一次公共 `P.renderProofHtml(proof)` 核对实际卡片。

HTML 计数按实际结构遍历 `div.pstep`，只排除开局局面的 `poverview`。不能只匹配某一个属性名，因为不同公共写出路径的标记并不完全相同：

- v1 分类卡使用 `pstep`、`pcase` 和 `pcase-title`，卡标题不一定带 `data-proof-number`。
- v2 卡保留 `pstep` 和真实标题节点；编号卡可出现 `data-proof-number`，部分统一写出路径还会给出 `data-proof-title`。
- W 少量枚举卡使用 `pstep` 和编号属性，同时仍有一张开局局面卡需要排除。

因此实现核对真实 `pstep` 节点及其标题内容，而不是猜测 `pcase`、`proof-number` 或 `data-proof-title` 的数量。专项测试分别通过公开搜索生成了 v1 分类、v2 和 W 少量枚举的证明，并和公共 HTML 的实际节点数交叉核对。

## worker 接入与缓存

`scan_worker.js` 在候选中原本已经生成 `proofText`，现在直接复用它测量卡片数；只有旧格式确实不能表示实际渲染卡数时，才补一次 HTML 渲染。测量结果写入候选、默认轮次结果以及 `check.cardMetric`，并附带证书摘要 `check.cardMetricProofDigest`。同一次 worker/audit 调用中，`scan_proof_audit.js` 同时核对证书摘要和当前 `rendererVersion` 后才复用该结果，不再重复渲染 HTML。

证书本身不能证明写出器没有改变。同一个 15 步 L 证书在旧写出器上可能产生 15 张卡，在当前写出器上则是 4 张；证书摘要完全相同。因此离线 `auditSavedRecord()` 会忽略记录中保存的 `check.cardMetric` 和摘要，始终用当前公共写出器重新测量。旧记录即使带有数值上匹配证书摘要的卡数缓存，也不会把历史卡数带进当前审核结果。

该接入不增加 IHS、SAT 或证明搜索，不改变候选证据。证据边界仍在审核中按原记录逐条核对；缩小原始 `evidence` 后，证书仍会因越界而被判为 `invalid-proof`，也不会得到长证明标记。

L 默认已接入公共写出器的四卡展示。默认生产搜索的原例产生 15 个原子步骤，公共文本为 4 行，公共 HTML 为 4 个 `pstep`，审核因此记录 4 张卡；14 步推广例同样记录 4 张。本测量复用公共写出结果，不手填卡片，也不改证明证书或卡片正文。审计字段中的内部算子名只保留在元数据里，不转写到读者可见正文。

专项回归使用保存的 L 15 步证书，并给同一证书放入证书摘要完全匹配的旧 15 卡缓存；离线审核不调用证明搜索，仍按当前写出器重新得到 4 张卡。

## 旧扫描记录的离线后处理

固定提交的扫描不需要重启，也无需重新运行搜索。对已经保存的 `hints.jsonl`，可逐行读取记录，用记录里的原始 `proverInput`、证书和证据调用 `auditSavedRecord()`。它只重放审核和展示写出，不重新计算提示，也不扩大证据。

下面的只读示例逐条打印便于核对的摘要；实际使用时把路径换成已有扫描文件即可：

```bash
HINTS_JSONL=/path/to/hints.jsonl node <<'NODE'
const fs = require('node:fs');
const readline = require('node:readline');
const Audit = require('./hint-tool/scan_proof_audit');

const lines = readline.createInterface({
  input: fs.createReadStream(process.env.HINTS_JSONL, 'utf8'),
  crlfDelay: Infinity,
});

(async () => {
  for await (const line of lines) {
    if (!line.trim()) continue;
    const record = JSON.parse(line);
    const detail = Audit.auditSavedRecord(record);
    process.stdout.write(JSON.stringify({
      id: record.id,
      renderedCardCount: detail.renderedCardCount,
      longProof: detail.longProof,
      longProofReviewRequired: detail.longProofReviewRequired,
      repeatedConclusionCandidates: detail.repeatedConclusionCandidates,
      cardTextLengths: detail.cardTextLengths,
      totalTextLength: detail.cardMetric.totalTextLength,
      cardMetricSource: detail.cardMetric.source,
      rendererVersion: detail.cardMetric.rendererVersion,
      classification: detail.classification,
      verified: detail.verified,
      flags: detail.flags,
      needsHumanReview: detail.needsHumanReview,
    }) + '\n');
  }
})();
NODE
```

需要保存结果时，可在脚本中把 `detail.cardMetric` 或上述摘要写到新文件，保留原扫描文件不变。

专项验收命令：

```bash
node hint-tool/test_scan_card_count.js
```
