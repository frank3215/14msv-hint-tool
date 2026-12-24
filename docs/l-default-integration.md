# L 数学接入默认证明入口

本工作树完成 `[L]` 的三模块默认接入。`proof_group_parity.js` 的原始数学和独立校验器没有改动。未改 UI、索引、视图、Wiki、其它数学模块，也未提交。

## 定位结果

默认入口原先有三个断点。

1. `proof_composition.js` 的默认 `registry` 没有 `l.count-source`、`group-parity.*`、`count.compare`、`bool.difference-implication`。因此 `Certificate.verifyProof` 不能理解这些步骤，`proof_operators.js` 也不会启动对应生成器。
2. `generateUpperCompositions` 只存在于 `pattern_cases/l-group-parity-support.js`。它只提出已有的 `count.project`、带容量前提的 `count.source` 与 `count.sum`，但默认生产搜索没有这个提供者。
3. `[L]` 在 `proof_search.js` 里会跳过统一队列。即使把原子接到默认注册表，逐条原子候选也会在有限状态预算内扩散，而更短的线索上界路线还会直接生成安全蕴含，使最终证法绕开 `count.compare`。

## 生产接线

`proof_composition.js` 现在把 `proof_liar_count_source.js`、`proof_group_parity.js`、`proof_count_difference.js` 接入默认 `Composition.registry`。校验器对所有证书公开。默认生成器带有 `liarOnly` 标记，只在 `ctx.liar === true` 时运行，`proof_operators.js` 对非 `[L]` 盘面直接跳过这些生成器，不改变普通盘、P/E/S 与扫描搜索的候选顺序。浏览器装配这三模块时，三个脚本需先于 `proof_composition.js` 加载。Node 入口由 `require` 自动完成。

`proof_operators.js` 新增生产提供者 `upperCompositions`。它从当前已发布的任意上界计数和任意长度的奇偶格组提出步骤，只使用 `count.project`、容量前提的 `count.source` 与 `count.sum`，不接收预期格组或样例形状。发现预算 `UPPER_COMPOSITION_WORK = 256` 单列，校验器没有组大小上限。

同一文件中的 `liarCompositionCandidates` 只把注册表原子生成器、`upperCompositions` 和已有的 `bool.count-implication`、`bool.transitive`、`count.remainder`、`bool.cover` 串成可重放的候选段。每一步都经当前公共注册表检查并提交，没有新增算子。闭包、蕴涵和覆盖分别使用 `LIAR_COMPOSITION_WORK = 768`、`LIAR_IMPLICATION_WORK = 512`、`LIAR_COVER_WORK = 256`，与定理和共享搜索预算分开。

当目标已有 `group-parity.tight` 推出的精确计数时，先生成由它触发的安全蕴涵、传递与覆盖。若仍不能推出目标，再回退到其它已发布上界计数。这个顺序只比较事实来源，不认识关卡号、坐标或固定形状。它让默认原例和推广真正使用奇偶计数与差值比较，同时保留来源不足时的后续搜索。

`proof_search.js` 在完成 `[L]` 的 SAT 强制性与一致性预检后，先调用统一证书队列。只有公共 `verifyProof` 接受无分支直接证明时才返回。统一队列未找到证明时，才继续原有 `[L]` 回退搜索，没有把后台枚举当作证书。

## 默认结果与验收

默认 `Prover.proveHint` 在无自定义 `generateOperators`、无手填证书的条件下自行得到：

- 原盘 `l-group-parity-original`：15 步无分支直接证书，使用授权线索 `3、9、11`，实际目标依赖包含 `group-parity.combine`、`group-parity.tight`、多格 `count.compare` 和 `bool.difference-implication`。
- 三格侧推广 `l-count-difference-promoted`：14 步无分支直接证书，使用授权线索 `6、7、10`，`count.compare` 的独有侧从两格变为三格，实际目标依赖包含奇偶与比较原子。

两份证书均由默认 `Prover.verifyProof` 重放通过，无假设、无子分支。普通 `count.source` 在 `[L]` 下仍拒绝原始数字，在普通数字对照盘面仍按原规则通过。生产文件不引用 `pattern_cases` 或 `l-group-parity-support`。

唯一验收命令：

```bash
node hint-tool/test_l_default_integration.js && node hint-tool/test_proof_composition.js && node hint-tool/test_remaining_rule_proof.js
```
