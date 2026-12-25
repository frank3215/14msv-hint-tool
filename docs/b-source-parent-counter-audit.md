# B 完整来源链：父层只读反审计

本轮完成只读反审计，未修改 B View、B 样例、checker、共享接线或 L 文件。
原始审计对象是父层 canonical 补丁前工作树的
`hint-tool/proof_balance_source_chain_view.js`，SHA-256 为
`1b15f271753172d9412fa1bbf2447bc89ec2dc93f789360f5abf91872c24e9c4`；
执行前后哈希一致。使用外置 `b-source-parent-public.json` 中保存的 11 族
真实生产原证书，没有重新搜索、浏览器检查或重跑冻结 670 条。

结论：本轮未发现数学原子或目标的错误命题；floor/parity/cover 的已接受
正文有可核对的正向前提。发现两类需要 B 作者修复的 **P1 原证书 canonical
接收缺口**。supplied trace 的完整比较和每个原 step 的属性比较已经工作，
但它们不能替代克隆前对原始 root 容器及原 step 自身的 canonical 检查。

## P1：原 root 及其数组容器没有严格核对

位置：`checkedTrace` 第 124–130 行、`context` 第 155–160 行。
View 先对 `structuredClone(proof)` 调用 Certificate，之后只检查原 root
字段是否允许、几个字段的值，以及 imports/assumptions 是否是长度零数组。
未检查这些原数组的额外 own 字段、符号、原型及 length 描述符，也没有检查
root 自身的数据/accessor/enumerable/configurable/writable 描述符。
逐个比较 `entry.step` 与 `proof.root.steps[index]` 不会检查 steps 容器本身。

实际使用 `normal:B:5x5/[B]5x5-10-7172@r6` 的有效原证书，以下单独变异均
仍被 **原始 `Certificate.verifyProof(proof)` 接受**，且 View 仍接受一张卡：

| 原对象变异 | 实际结果 |
| --- | --- |
| `root.imports.extra={ignored:true}` | 额外字段被忽略 |
| 空 imports 数组加 Symbol own 字段 | 符号字段被忽略 |
| 空 assumptions 数组加 non-enumerable 字段 | 隐藏字段被忽略 |
| 空 imports 数组的 length 改为不可写 | 描述符差异被忽略 |
| steps 数组添加 Date-valued extra 字段或 Symbol 字段 | 容器字段未与真实完整数组核对 |
| root.direct 改为不可写 | 原 root 描述符未核对 |
| root.scope 改为返回 `"root"` 的 getter | accessor 未拒绝 |
| root.steps 改为不可配置 | 原 root 描述符未核对 |

另外，把原 imports 或 steps 数组的原型替换为自定义对象时，**原始 C 会拒绝**，
而 `C.verifyProof(structuredClone(proof))` 接受、View 也接受。steps 原型例的
原始 C 错误为 `list.flatMap is not a function`。这不是一个“C 仍接受”的数学
反例，应单列为克隆擦掉原编码差异后 View 接受原始 C-invalid 对象的问题。

建议 B 作者在克隆前检查原 root、steps/imports/assumptions 数组的完整
canonical 形状及描述符，保留原输入与完整重放的比较。无需改变数学接受范围。
本轮只记录建议，没有代写 B 文件。

## P1：原 step 的 `-0` 没有 canonical 拒绝

位置：`parseRecord` 第 232–238 行及原 `checkedTrace`。
同一有效证书的首步为：

```js
args: {
  a: {kind: 'column', index: 0},
  b: {kind: 'row', index: 0}
}
```

只令 `proof.root.steps[0].args.b.index = -0`：

- 原始 C 接受；克隆后 C 也接受；View 接受一张卡。
- 重放 step 自身保留 `-0`，所以 `same(entry.step, rootStep)` 两侧都是 `-0`，
  `Object.is` 比较没有差异。它验证了相等，未验证原 step 的 canonical 值。
- 相反，只把正常 proof 对应的 supplied trace 中 `index` 或 count value
  从 `0` 改成 `-0`，View 会拒绝。这里不是 supplied trace 的比较被放宽。

这不改变行的数学含义，也没有发现错误目标；它违反的是要求与 P/X/M/L 同样
严格的原证书 canonical 入口。应在克隆前拒绝原 step 的 `-0`，而不是削弱
`Object.is` 或归一化以后才比较。

原 step 中的 Date/Map/custom-prototype 空 args、属性描述符改变、children
数组额外字段等有效 C 变异，现有 View 已拒绝。typed-array 原 proof 在本例中
本来就被 C 拒绝，没有冒称为“C 有效但 View 漏拒”。root 的额外字段及
custom prototype 也已拒绝。

## 数学与正向正文核对

按 11 个原例分别枚举了合计 113 个合法 B 模型。模型只使用盘面已知雷/空、
proof 中与原 input.evidence 完全一致的线索和授权 total；其余可见数字只当
已知安全格，不读取数值。每个模型检查全部 count、color-difference、
group-parity、implication、bool 发表事实及目标。没有失败项。
每例的卡数、recordIndices、完整 before/after 也核对通过。

| 原例 | 族 | 模型数 | 卡数 |
| --- | --- | ---: | ---: |
| 7172@r6 | line-upper-fill | 24 | 1 |
| 7172@r20 | line-parity-fill | 1 | 1 |
| 9345@r9 | source-floor-fill | 3 | 1 |
| 9345@r10 | line-source-compare-upper-fill | 2 | 1 |
| 10690@r17 | source-line-compare-upper-fill | 2 | 1 |
| 10310@r4 | source-line-remainder-fill | 30 | 2 |
| 10310@r13 | source-remainder-implication-cover | 3 | 2 |
| 7407@r13 | source-line-project-remainder-fill | 2 | 2 |
| 8104@r9 | double-floor-remainder-fill | 15 | 2 |
| 11511@r3 | source-line-parity-compare-remainder-fill | 29 | 2 |
| 10488@r16 | two-lines-compare-upper-fill | 2 | 1 |

整线扣减：先去掉行列交点，再扣两侧各自的旗。未知格之间的差为旗数的反向差。
已检查两侧旗数不等的例型，含 10690@r17 的正负两侧均非空、差为 -1，
以及 7407@r13 的一侧为空。没有把不同旗数下的剩余格组讲成同雷数。
共享旗删除成未知格后不改变两侧差：7172@r6 删除 cell0 的旗，C 仍接受，
View 正确撇开共同格；没有错误复用旧旗数。

floor：来源格组完整落在至少两条同向、互不重叠的整线中；同向整线雷数相同。
若每线停在下一档，合起来就放不下来源所需的雷，因此每线达到当前整数下界。
方盘中行、列各自同数且总计同一批雷，行列的雷数也相同；目标整线扣掉当前
已有旗，剩余下界落在全部当前未知格上。没有用额外授权总雷数固定每线雷数。
9345@r9 与 8104@r9 的正文可以据此前提正向核对。

parity：先扣当前已知旗。明确计数取奇偶，明确正负差取奇偶时减与加同奇偶；
两输入的共同格各数两次消掉，保留对称差。tight 再核对当前格数中唯一符合
奇偶的整数。11511@r3 的两输入共同格、留下的单格和后续必要引用均完整。

cover：已有未知格组至少一雷；每个可能含雷的格都有到同一目标为雷的已证
implication，且每个格都被覆盖。因此该组实际存在的雷必定推出目标为雷。
10310@r13 的前卡正下界、后一整线关系、逐格条件及最终覆盖都存在；
没有把机器枚举作为正文或跳过条件步骤。

另外，B 本轮 remainder 只接 base exact/min 与 part exact/max 推出 min，
两组与结果互不重叠、完整分割；正文保留 base 数量与 part 上限。
未出现 L 的 exact 余量误写成仅用 part 下界的问题。

数学前提变异共 27 条：相同整线、正负未知格重叠、floor 重复线/混向/删线、
sum 重叠、错误奇偶及 cover 删除一个必要 implication。全部是 C 拒绝且 View
拒绝，没有 C 接受但 View 把错误命题讲出来的项。
另有 49 次将旗改成未知格且保持原 claims 的检查：25 次 C 仍接受，View 均接受
并按新盘面计数；这些 25 例都有非空合法模型，全部原子及目标仍成立。
其余 24 次 C 拒绝，View 也拒绝。

## supplied trace 与调用授权层

16 个 supplied trace 变异全部拒绝：partial/extra、后补空、删已知旗、
custom prototype、Date/Map/typed-array 空字段替换、额外数组字段、Symbol、
descriptor/accessor、step.scope、`-0` 及数组洞。
本轮没有发现通过 supplied trace 伪造事实或漏掉必要步骤的办法。

把有效 proof 留着，却从 input.evidence 移除 balance，并关闭 input.balance，
原 C 与 View 接受是独立证书层的预期行为。当前 Audit28 实际返回
`invalid-proof`、`evidence-boundary-failed`，原因是
`启用了 evidence 未允许的规则 balance`。这是已有
`Audit.checkEvidenceBoundary` 的 input/proof 授权责任，不计为 B View 数学漏洞。

## 75 个未解项中的一个最小现成原子链候选

只读选择 `normal:B:5x5/[B]5x5-10-10069@r13`。它在未解项中属于最短的
7 primitive 链：

```text
count.source → b.line-difference → count.compare
→ b.line-difference → count.compare → n.difference-upper-bound → count.fill
```

精确 input：

```json
{
  "N": 5,
  "rows": ["??FF?", "1F...", "34...", "FF33?", "F?..."],
  "target": {"cell": 7, "value": 0},
  "evidence": [
    {"kind": "clue", "cell": 17, "value": 3},
    {"kind": "balance"}
  ],
  "balance": true
}
```

当前 C 重放 PASS，View 仍明确拒绝为 `unsupported-multi-compare-ledger`。
未重新搜索，也未把它升级为已解决。

可读的前提关系已经存在：第 2 列无未知格且已有两面旗；第 3、4 列各有一面旗，
各自的三个未知格恰有一雷。授权的 3 周围已有一面旗，剩余四个未知格
`{12,13,22,23}` 恰有两雷，已用掉两列尚需的全部雷，所以余下 cell7、cell8
都为空。不需要其他可见线索的数值或 total。
现有证书的两次 compare 分别去掉共同格，已经把 `{7,8}` 化成零雷组；
缺口是 View 在检查完整链时统一拒绝多次 compare，而不是缺少数学原子。
这只是给后续 B 作者的候选，不在本轮修改任何共享机制或 B 写集。

## 外置证据与复现

- `/home/cgf/文档/GitHub/14msv-proof-scan-data/b-source-parent-counter-audit/audit-results.json`
  保存 11 例精确 input/proof、模型检查、全部变异 C/View 结果、实际正文、
  原始/克隆 C 的区分及 Audit 授权结果。
- 同目录 `audit.cjs` 保存每个 raw prototype/descriptor/Symbol/-0 变异的可复现
  JS 定义，避免 JSON 抹掉变异本身。
- 同目录 `unresolved-candidate.json` 保存候选原始 input、完整冻结 proof、
  当前 C/View 状态与精确缺口；`assessed-view.sha256` 保存受审版本。

```bash
node /home/cgf/文档/GitHub/14msv-proof-scan-data/b-source-parent-counter-audit/audit.cjs
```

结果：11 族、113 模型、27 数学拒例、16 supplied-trace 拒例、49 删旗变异。
10 个原 C 有效的 canonical 漏拒，以及 2 个仅克隆后 C 有效的数组原型漏拒。
未重复 L、未全量 B 回归、未提交或改动 B/shared；报告交付后停止编辑。

## 父层 canonical 补丁后的独立 snapshot 用法

数学结论保持：本次 11 族、113 模型未出现错误命题；floor、parity、cover
的前提足以正向推出正文结论。阻止旧 B 提交的是原始编码接收缺口，不能把它
误说成数学 checker 的放宽或 input 授权缺失。
旧结果必须保留：**10 个原始 C 接受的 raw canonical 漏拒**，其中 9 个在
root/根数组/描述符，1 个是原 step 的 `index=-0`；另有 **2 个原始 C 拒绝、
克隆后 C 接受的数组原型漏拒**。这两组分开保存在原 `audit-results.json`，
不通过归一化把后两项冒充成原 C 有效。

父层在 `checkedTrace` 克隆前复用 L 的完整 canonicalData，预期应拒绝全部
26 个 raw canonical 变异，包含这 10+2 个漏拒；原 11 个合法证书、25 个合法
删旗变异应继续接受，16 个 supplied-trace 与 27 个数学拒例仍应拒绝。
此为**补丁后预期**，本代理没有执行父层补丁后的验收，也没有修改 B 源码。

`audit.cjs` 现在支持 `--root`，所有 Core/Certificate/View/Audit 模块均从该
snapshot 读取；原始 11 份 input/proof 默认仍从外置审核 JSON 读取。
必须加 `--expect-canonical-fixed`：该模式不再断言旧漏洞存在，而要求所有
raw canonical 变异均被 View 拒绝；任何漏拒都会先保存结果，再以非零状态退出。
完整 supplied trace、数学与合法原例检查保持。

```bash
node /home/cgf/文档/GitHub/14msv-proof-scan-data/b-source-parent-counter-audit/audit.cjs \
  --root /tmp/父层最终snapshot目录 \
  --expect-canonical-fixed
```

也可用环境变量，显式 `--root` 的优先级更高：

```bash
B_AUDIT_ROOT=/tmp/父层最终snapshot目录 \
node /home/cgf/文档/GitHub/14msv-proof-scan-data/b-source-parent-counter-audit/audit.cjs \
  --expect-canonical-fixed
```

父层要固定使用这次原始审计中保存的证书而不依赖后续公开产物刷新，可加：

```bash
node /home/cgf/文档/GitHub/14msv-proof-scan-data/b-source-parent-counter-audit/audit.cjs \
  --root /tmp/父层最终snapshot目录 \
  --expect-canonical-fixed \
  --source /home/cgf/文档/GitHub/14msv-proof-scan-data/b-source-parent-counter-audit/audit-results.json \
  --out /home/cgf/文档/GitHub/14msv-proof-scan-data/b-source-parent-counter-audit/audit-results-final.json
```

fixed 模式默认写同目录 `audit-results-final.json` 和
`audit-results-final.view.sha256`，保留原 `audit-results.json` 与原受审哈希。
stdout 显示实际 auditedRoot、expectation、outputPath 和 View 哈希，避免误验
主工作树。`--out` 可以指定其他绝对 JSON 路径；`--source` 同时支持原公开报告的
familyRepresentatives 与原审计报告的 baselineInputAndProofs。

原模式仍用于复现补丁前漏拒，不应拿它验补丁后代码；`--help` 不加载仓库模块。
本轮仅检查脚本语法与 help，用法已准备好，未重跑 670、L 或父层 snapshot。
