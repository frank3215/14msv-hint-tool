# M5 weighted-overlap 形式接线验收

本次在 `2a00182295069055e61577feaa33ea98ddbb1ad4` 工作树上实现形式修复。
样例来自 `5fd42c8` 的 17 条失败记录，已保存为仓库内的
`hint-tool/pattern_cases/m5-weighted-overlap-fixtures.js`。
数学审查依据见 [原审计报告](m-weighted-overlap-formal-audit.md)。

原标准样例必须读取工作树旁的扫描归档，移植后归档缺失就会失败。本次修正为
registration 通过自身目录的相对 require 加载 fixtures，所有数学验证、公开重放、
默认搜索和拒绝测试都使用这 17 条本地记录。外部归档仅在存在时核对一致性，
不存在时跳过，标准命令不依赖 `/home/cgf` 或仓库之外的数据。

fixtures 每条仅保存 `id`、最小 `input` 和必要 `expectedRoot`，后者包含 v1 根节点形状、
单步 kind、rule 及 conclusions。没有复制 stats、缓存 verified 状态或 trace。
registration 用 input 的盘面、授权 evidence 和 expectedRoot 构造最小公开证书，
事实由盘面重新解析，随后交给真实公共 Certificate 和默认 Prover 入口验证。

本次生产改动仅为 `hint-tool/proof_operators.js` 的 `inspectMath` 增加 12 行显式分支。
它接受 `kind === 'weighted-overlap'`，并同时要求状态版本为 v1、`ctx.multi === true`、
`ctx.liar` 为假。其余版本或读法直接拒绝。

分支从当前状态调用 `Weighted.inspectOverlap` 重新计算，再调用已有
`declaredAssignments` 比对声明结论。错误值、重复格和无 partial 声明的缺失结论均被拒绝。
该函数已有的显式 partial 语义保持一致，每个声明格仍必须属于重算结论并且雷空值相符。
effect 只有格子赋值，`facts` 为空，不新增持久事实，不要求或分配 step ID。

`refs` 精确记录来源和另一条授权线索的 `kind / cell / value`。这两项是盘面线索引用，
没有持久事实的 `id` 或 `scope`。`reads` 是两条线索八邻格的去重有序并集，
每项保存步骤开始时的 `cell / val`，包含已知雷、已知安全格和未知格。
effect 的 scope 由公共 State 检查能力绑定到当前状态。
`resolved` 保存真实重算结果，`provider / variant / trust` 分别为
`weighted-overlap / weighted-overlap / legacy`。

公开接受路径已经实际验证。

```text
Prover.proveHint 的默认搜索
→ Weighted.prove 生成旧 v1 weighted-overlap
→ Certificate.verifyProof
→ Certificate.inspectOperator / Operators.inspectMath
→ Weighted.inspectOverlap
→ declaredAssignments
→ State.commitChecked
```

新增的 `hint-tool/pattern_cases/m5-weighted-overlap-registration.js` 在标准样例入口内
逐条读取 fixtures 中的 17 例。独立数学核对沿用旧审计探针的局部枚举算法，
直接按盘面、八邻和 1/2 权重枚举两个授权线索的可行赋值。
它不使用 Weighted 的投影或扣减函数来证明结论，不调用网页或 Writer 渲染。

每条例子均完成以下验收。

- 由本地 input 和 expectedRoot 构造的证书通过公共 `Certificate.verifyProof` 和 `Prover.verifyProof`，
  两者的实际 trace 一致。
- `Prover.proveHint(input)` 使用默认生产入口，无偏好、无定制 registry、无手填组合。
  17 条均自行找到与记录完全相同的 v1 直接证书，11 条为 domain-intersection，
  6 条为 bound-transfer。
- 独立局部枚举支持证书中的全部结论，而非仅检查目标。证书线索与授权 evidence、
  盘面数字和事实逐项一致，总雷数保持 null。
- trace 的 scope、版本、来源、refs、局部 reads、before、after 与重算前提一致。
  没有假设、子分支或持久 fact。另用自定义当前状态 scope 验证 effect 绑定，
  检查成功提交后仍无持久 fact，重复赋值会被拒绝。
- 撤去任一授权线索后，修改证书被两个公共 verifyProof 及公共 inspectOperator 拒绝，
  默认 Prover 搜索也无法证明原目标。独立枚举确认剩余单线索允许目标取反，
  或根本没有约束目标。
- 移除 multi、启用 liar、逐个翻转声明结论、改成另外两个 region、
  删除一个结论、重复结论、注入 step scope，均被公共证书入口及公共算子入口拒绝。
  拒绝后初始状态未改变。这些证书只有一步，没有需要保留的前序步骤。
- 公共 inspectOperator 在 v2 状态以及 `multi: 1` 的非布尔上下文下拒绝该 step。
  11 条 domain-intersection 改标为不成立的 bound-transfer 后同样被拒绝。
- 原始 `Weighted.inspectOverlap` 对错误声明或移除 multi 的输入仍能返回重算信息，
  测试同时验证真实公共分支拒绝它们，防止把 kind 白名单当作完整校验。

自包含修正后重新运行一次标准命令，17 条和全部拒绝检查通过。

```bash
node hint-tool/check_pattern.js m5-weighted-overlap-registration
```

```text
PASS m5-weighted-overlap-registration · weighted-overlap · 125 ms
```

形式修复在 Operators 中新增的 12 行分支保持原样。本轮自包含修正只写 fixtures、
registration 和本文。
Operators 原有 S separator 两处修改完整保留，原差异为新增 5 行、删除 2 行。
因此整个 Operators 相对 HEAD 的合并差异为新增 17 行、删除 2 行，
其中本轮新增 12 行，无删除或改写原有内容。

本次没有改 `scan_proof_audit.js`，其现有 arithmetic 拒绝继续生效。
这 17 条通过的是形式证书检查，可读性仍按原审计结论处理，不能据此认定 simple。
没有测试或改动网页、Writer 或其他生产文件，没有重跑全量扫描，也没有提交。

标准验收完成后的收尾期间，父代理提交 C 展示变更，将 HEAD 推进到 `c6034b0`。
该提交对 `scan_proof_audit.js` 只把 renderer 版本从 18 改为 19，
未改 weighted-overlap 的 arithmetic 拒绝，也未改本次接线所用的 Certificate、
Prover、Weighted 或 Operators。验收结果对应前述命令实际运行时的工作树。
