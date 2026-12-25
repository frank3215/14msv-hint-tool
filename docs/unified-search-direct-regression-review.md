# 统一搜索直证回归断言复核

本次只修改 `hint-tool/test_unified_proof_search.js` 以及本报告，并按父代理的审核反馈更新 `docs/search-default-preferences-counter-review.md` 中的 B7 wrapper 结论。生产代码、`unified_proof_fixtures.json` 和其他 fixtures 均未修改。没有运行浏览器，没有提交。

## 已确认的缺陷

`saturation_nested_cases` 的旧断言位于 `hint-tool/test_unified_proof_search.js:39-48`。注释写着“允许更短的直接证明”，随后却无条件要求根节点出现至少两个 `partition-tight`，并要求 `finish` 为 `cases-refuted` 或 `conflict`。这与当前生产入口的合法返回结果直接冲突。

父层提供并已由本次只读核对的报告为：

- `/home/cgf/文档/GitHub/14msv-proof-scan-data/sebp-unified-snapshot/saturation_nested_cases-0.json`
- `/home/cgf/文档/GitHub/14msv-proof-scan-data/sebp-unified-baseline/saturation_nested_cases-0.json`

两份报告的证明根节点完全相同，只是搜索统计中的 `checksLeft` 等运行数据不同。

| 项目 | snapshot | baseline |
| --- | --- | --- |
| 文件 SHA-256 | `97d7d27c0363e772c9a3a9b95ed4dda10007f9725452fb5f3db2bde666716281` | `9afb7e0503e27f059b173ffb5c3d230c18e64e98b1164d8098bfdb1f16608143` |
| 返回状态 | `ok:true` | `ok:true` |
| 证书 | `version:2`、`mode:"direct"` | 同左 |
| 终点 | `finish:{type:"goal"}` | 同左 |
| 根步骤 | `source-cover`、`source-cover`、三条 `bool.count-combination` | 同左 |
| 精确分区 | 无 | 无 |
| 统一搜索 work | `workLeft:0` | `workLeft:0` |

对两份证书调用当前公共 `Certificate.verifyProof` 都通过，结果为 5 条已重放步骤。公共 `Certificate.directGoalSteps` 能追到最后一条 `bool.count-combination` 发布的目标事实。旧测试要求在 `partitionIds.size>=2` 处失败，原因只是测试仍把过去的分类反证形状当成默认入口的固定输出。

旧测试的问题在测试期望，不在生产结果。直接删除整段检查又会丢掉精确分区、嵌套导入和伪造终点拒绝的覆盖，因此改动选择保留两组独立场景。

## 修改内容

默认生产调用继续使用原有参数：`atomicOnly:true`、`ms:8000`、默认 `work=1500000`、`checks:50000`、`maxDepth:1`、`maxStates:3000`。这些参数被提取到局部 `searchOptions`，默认调用与后续强制反证调用原样共用，没有提高时间、工作量、检查次数或状态上限。

默认 `direct` 分支现在验证以下内容：

1. 生产入口返回 `ok:true`、`version:2`、`mode:"direct"`、`finish.type:"goal"`。
2. 公共 `Certificate.verifyProof` 通过，并保留其错误信息以便失败定位。
3. `Certificate.directGoalSteps(checked.trace, p.target)` 非空，最后一条目标依赖实际把目标格从未定状态改为请求的雷/空值。这里验证重放后的读写链，不只相信证书上的 `target` 字段。
4. 克隆默认直接证明，把根步骤中发布目标格的 claim 从请求值改成相反值，公共校验必须拒绝。该变异覆盖“证书声明看起来完整，但步骤结论是伪造的”情况。

嵌套分区与导入覆盖移到同一生产入口的 `forceRefutation:true` 调用。它使用同一个 `input` 的副本和完全相同的 `searchOptions`，只增加 `forceRefutation:true`，没有手填证书或调用私有检查器。当前返回为 `mode:"refutation"`、`finish.type:"cases-refuted"`，根步骤含四条 `partition-tight`（`id` 为 6、7、8、9），公共校验通过。

针对强制反证结果继续检查：

1. 根节点至少有两个 `partition-tight`，且嵌套节点中的步骤实际消费这些根作用域分区事实。
2. 每个嵌套分支都显式导入至少一个对应的根作用域分区事实。
3. 删除一个嵌套分支后公共校验拒绝。
4. 清空第一个嵌套分支的 `imports` 后公共校验拒绝。
5. 向嵌套分支额外加入目标格假设后公共校验拒绝。
6. 把 `cases-refuted` 终点伪造成一个直接 `assume-conflict` 后公共校验拒绝。

这样默认分支验证实际采用的直证，强制反证分支继续验证原有分区、导入和终点检查，二者都不依赖旧的生产选择顺序。

## 实证

定向命令：

```bash
UNIFIED_PROOF_FIXTURE=saturation_nested_cases \
UNIFIED_PROOF_OUTPUT=/tmp/sebp-unified-review-after \
node hint-tool/test_unified_proof_search.js
```

结果为通过：

```text
[{"name":"saturation_nested_cases","transform":0,"ms":10159,"mode":"direct","steps":5,"finish":"goal"}]
PASS: atomic-only生成、独立回放、事实继承、完整分类、伪造拒绝和暂停恢复
```

该次运行同时写出默认结果和强制反证结果。默认结果是 `direct`、`goal`，步骤为 `source-cover → source-cover → bool.count-combination × 3`，`discoveryEffort:5`。强制反证结果是 `refutation`、`cases-refuted`，根分区 id 为 `[6,7,8,9]`，`discoveryEffort:9`。两次独立探针与正式定向运行都得到同一强制反证形状。

默认直接证明的伪造目标 claim 被拒。强制反证的四项负向变异也分别被公共 `Certificate.verifyProof` 拒绝。定向测试后的原有量子暂停恢复与 effort-bound 小断言继续运行并通过。

本次没有运行全部 fixture，也没有运行 `--transforms`。修改范围只覆盖确认过时的 `saturation_nested_cases` 断言，未触碰生产实现或其他测试。

## 必要性判断

这项测试修复有必要。旧断言既误杀了更快、更短的合法直接证明，又让人误以为嵌套分区只能是生产搜索的唯一默认路径。新测试把“生产入口允许选更短合法直证”和“强制反证路径必须保持分区与导入校验”分别固定下来。

默认直证现在至少验证公共重放、真实目标依赖和伪造 claim 拒绝，旧脚本只调用一次 `verifyProof` 后便检查分类形状。强制反证仍使用同一生产入口、同一预算和同一输入，继续覆盖精确分区、嵌套导入、删分支、删导入、额外假设和伪造终点。覆盖没有因为接受直证而减少，也没有通过加大预算或手填证书取得结果。

## B7 前一报告更新

按父代理的审核反馈，已先复验最新 B wrapper。`node hint-tool/check_pattern.js b7-8503-r5-long-default b7-8503-r5-long-default-promoted` 当前两项均通过，目标依赖链都是 `remainder`，分别耗时 970 ms 与 727 ms。`docs/search-default-preferences-counter-review.md` 已把首次审核时的图卡标题失配从“待修复快照”更新为“最新 wrapper 已修复并通过复验”，避免保留永久失败结论。

## 父代理最终验收

精确选择文件的独立快照运行 `node hint-tool/test_unified_proof_search.js`，七项 fixture 全部通过，耗时约 48 秒。运行包括上述默认直证与强制反证双场景，并继续通过公共重放、事实继承、分类完整性、伪造拒绝和暂停恢复。没有运行 `--transforms` 或重扫全量关卡。
