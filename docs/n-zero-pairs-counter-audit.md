# [N] 零线对子相消与 strictView 独立反审计

审计日期：2026-12-25（UTC+08:00）。本记录在最新工作树上重新执行了默认入口、
公共回放、独立模型枚举、审计边界和浏览器图卡检查。以下结论只针对所列快照；
`human-review-required` 仍然保留，机器重放不等于最终人工验收。

## 固定快照

```text
f4a1d3528610d4ed02b5f19aa76cff67d25866722365209b0d89b2234cb7be9e  n6-11003-r3-parent-current.json
c96a25ec7b0634e33ece69177d6e45576c4011dcb83c527d478d0a46362d01f3  n-three-pairs-promoted-parent-current.json
34f1b2f6ce91e1391b9ff484c63238574006aeaf5047278420d4ed039c38873f  n-zero-pairs-parent-current-review.html

4378f46e5d2832473cd76d88449da9deece7f7596e16f45ed8ba713409c13288  hint-tool/proof_n_zero_pairs_view.js
3f626b4db2076abf36d86e512b974192ada55ad121c25234309accaba439067c  hint-tool/proof_group_parity.js
22b27c810967f0dae7bb68c25cf11c613eb43fc81529cd82a80171584b9818b0  hint-tool/proof_color_difference.js
04c15f05df05156f9f83a0ec53aef2e63b2f7b4b69e98937b7180b1e6d8669c6  hint-tool/proof_certificate.js
1ac4d491a66641559a383db0e03f55762f50e8ac6c92d08817847f06dade3a32  hint-tool/proof_search.js
2068712945de8579e08f74a355a838c63c9c6b364d2f6ef3c552678a93e7e815  hint-tool/scan_proof_audit.js
5599ecfe7f318fab0bdddcc6335d8590a04776e450bd6c5ea031a7fdadbb29bf  hint-tool/proof_render.js
dbef70b53c01c858491a00c746f351b3203455a81e32ba34c1145dac4280822a  hint-tool/proof_algebra_view.js
```

外部产物位于 `../14msv-proof-scan-data/`。两个 JSON 里的原输入与当前无
`options` 公共入口生成的证书根节点一致。

## 结论

- **零对相消数学成立。** [N] 的 0 线索要求相邻浅、深两色雷数相同。strictView
  只在所有参与线索的已知旗在两色中平衡、每个来源线索给出非空且完整的浅深
  未定组、这些组互不重叠并都落在目标零线索内时接受；略去这些对子后必须只剩
  一种颜色。此时目标零线索的另一色已无未知格，剩余同色格的雷数只能为 0。
- **默认公共入口与公共回放通过。** 两例均从外部原输入不传 `options` 调用
  `Prover.proveHint`，`total:null`、`mode:"direct"`，公共
  `Certificate.verifyProof` 回放通过，依赖步骤与外部证书根节点完全一致。
- **独立模型与最小证据通过。** N6 授权变量为 `[2,8,12,13,14]`，有 4 个模型；
  N5 授权变量为 `[6,7,8,11,13,16,18]`，有 8 个模型。所有模型目标都为空；
  删去任一授权零线索后，都存在目标为雷的见证，公共默认入口也不再出证。
- **strictView 不会把任意网络误认成逐对相消。** 真实 8527 R3 的默认双步
  `n-network-cancel` 证书能公共回放，但含非零线索，strictView 拒绝，audit
  保持 `unreviewed`。全零但来源组不是目标星形覆盖的 4×4 网络也能公共回放，
  strictView 以“来源浅深组必须两两不交并落在目标零线索内”拒绝，audit 同样
  保持 `unreviewed`。
- **已知旗支持正确。** 目标零线索周围一浅一深两面旗时通过，末卡写“浅、深
  两色的旗一样多”；来源零线索周围一浅一深两面旗时也通过，首卡写“周围浅、
  深两色的旗一样多”。旗数不平衡的反例即使公共回放成功，strictView 也明确
  拒绝，不会虚称两色未知雷数相等。
- **文本与图卡颜色已通过当前源码检查。** 文本不再使用“组B”等写法，单格写
  “浅色格B／深色格C”，末卡把目标标为 A，标题为“A为空”。只有参与该卡推理
  的格获得字母和底色：浅色为蓝底、深色为橙底，图下写明
  “蓝底为浅色，橙底为深色；同一字母的格属于同一组”。

## 零对相消的数学范围

checker 着色下，每条 0 线索满足

```text
浅色已知雷 + 浅色未知雷 = 深色已知雷 + 深色未知雷。
```

strictView 只接受每条相关 0 线索的浅、深已知雷数相等（`fixed = 0`）的情形，
所以每条来源零线索的浅、深未知雷数也相等。设目标零线索的未知格分为浅色组
`L` 与深色组 `D`，则目标自身也给出 `|L 雷数| = |D 雷数|`。所有来源线索必须
各自提供完整的 `(light, dark)` 未知格对，且所有组对两两不交并包含在目标
邻域中。把这些等雷数对一起略去后，若一种颜色已无余格，另一种颜色的余格
雷数只能是 0；若两色都仍有余格，strictView 不把奇偶或一般网络结论冒充
“逐对相消”。

v2 的组链还独立核对 `n.color-balance` 的精确 0 差、所有 combine 的对称差与
奇偶、tight 的精确 0 收束及 count-fill 的最终空格。tight 在当前 strictView
只允许单前提；在没有区间上界时，只有一格且奇偶为 0 才能收束为恰有 0 雷。
它不是把一般的偶数奇偶关系直接读成“全空”。v1 只接受恰好一条
`n-network-cancel`，并重算网络分组、固定偏移、唯一空钉定组、结论和
after 状态；宽网络和交错网络只保留普通渲染/审计路径。

## 两例实测

### N6-11003 r3

盘面 `00...1/00...1/....11/10..../...1../..1...`，目标 `14` 为空，最小
证据为零线索 `1、6、7`。当前默认入口得到 v2、direct、7 步、0 假设、
`total:null`：

```text
n.color-balance ×3
group-parity.combine ×2
group-parity.tight
count-fill
```

strictView 识别出来源对为 `(2,8)`、`(12,13)`，目标余格为 `[14]`（浅色）。
独立穷举 5 个授权变量的 4 个模型，雷集为
`{}、{2,8}、{12,13}、{2,8,12,13}`，目标 14 全为空。删线索 1、6、7 时，
允许目标为雷的见证分别为 `[8,14]`、`[13,14]`、`[14]`。

公共图卡实际 2 张：首卡“两对浅深格各自雷数相同”，末卡“A为空”。末卡组为
`B:blue[2]`、`C:orange[8]`、`D:blue[12]`、`E:orange[13]`、`A:blue[14]`。

### N5 三对四零推广

盘面 `?0???/?...0/?.0.?/0.?.?/?????`，目标 `18` 为空，最小证据为零线索
`1、9、15、12`。当前默认入口得到 v1、direct、1 步 `n-network-cancel`、
0 假设、`total:null`。

strictView 识别出来源对为 `(6,7)`、`(8,13)`、`(16,11)`，目标余格为 `[18]`。
独立穷举 7 个授权变量的 8 个模型，即三对各自同为空或同为雷的
`2^3` 种组合，目标 18 全为空。删线索 1、9、15、12 时，允许目标为雷的
见证分别为 `[7,18]`、`[13,18]`、`[11,18]`、`[18]`。

公共图卡实际 2 张：首卡“三对浅深格各自雷数相同”，末卡“A为空”。末卡组为
`B:blue[6]`、`C:orange[7]`、`D:blue[8]`、`E:orange[13]`、
`F:blue[16]`、`G:orange[11]`、`A:blue[18]`。

两例公共 audit 均为 `verified-simple-candidate`，带
`checked-readable-relation:*`、`simple-direct-candidate`，同时明确保留
`human-review-required` 与 `needsHumanReview:true`。

## 边界与拒绝测试

- **8527 R3 复杂网络：** 21 条线索（含非零读数）的默认入口仍出 v1 双步
  `n-network-cancel` 证书，目标 37 为空，公共回放通过；strictView 拒绝
  “只接受读数为 0 的线索”，audit 为 `unreviewed` 并带
  `hidden-numeric-enumeration`。
- **全零非星形网络：** 4×4 `00.0/..../..../....`，线索 `0、1、3`，目标 7
  为空。默认入口给 v2 七步证书且公共回放通过；strictView 拒绝，audit 保持
  `unreviewed`。
- **证据边界：** 把 N6 输入 evidence 少给一条或多给一条后，把当前证明交给
  `Audit.auditProof`，均得到 `invalid-proof` 和
  `evidence-boundary-failed`。严格视图本身以证书声明的 `proof.clues` 为
  作用域；最小证据等式由生产入口与公共 audit 守住，扫描/展示不能绕过
  audit 把自报线索当授权证据。
- **伪造字段：** 现有专项覆盖 total、其他规则、imports、assumptions、
  branches、额外/未授权线索、groups/fixed/pins、结论、trace 和未解释算子，
  均被拒绝。

## 已知旗与末卡重标

- N5 原盘：三个来源线索周围都无旗，目标线索也写“周围没有旗”；`A`
  是目标 18，标题“A为空”。
- 目标带平衡旗：7×7 例子中线索 24 周围有一浅一深两面旗（格 18、25），
  公共 trace 实际读取两面旗；末卡写“线索③周围浅、深两色的旗一样多”。
- 来源带平衡旗：在 N5 盘面加入格 0（浅）和格 5（深）两面旗后，公共
  `n-network-cancel` 回放读取两面旗，首卡写
  “线索①周围浅、深两色的旗一样多；它看到的浅色格B和深色格C雷数相同”。
- 不平衡旗：7×7 反例有一面深旗且没有浅旗，公共证明仍能回放，但
  strictView 以“零线索周围的已知旗在两色中不平衡”拒绝。不会把带偏移的
  一般网络关系冒充两色未知组相等。
- 两例所有卡面均不含 `组[A-Z]` 形式；同一格跨卡字母和底色不变，末卡目标
  重新标为 A 且保留浅色蓝底。

## 浏览器图卡检查

把当前公共 `renderProofHtml` 输出放入页面原有证明样式后用无头 Chrome 检查：

- N6 两张卡的蓝底格实际计算样式为 `rgb(32, 74, 118)`、字色
  `rgb(198, 228, 255)`；橙底格为 `rgb(116, 61, 37)`、字色
  `rgb(255, 218, 192)`。
- N6 图中有 B/D 两个蓝底字母格、C/E 两个橙底字母格；末卡目标 A 同时为
  蓝底和绿框空结论。N5 为 B/D/F 三个蓝底、C/E/G 三个橙底，末卡目标 A
  为蓝底空结论。
- 图下实际可见“蓝底为浅色，橙底为深色；同一字母的格属于同一组”，
  两例各 2 张卡，1100px 视口下无横向溢出。浅深颜色只加在参与该张卡推导的
  格上，没有给未参与格随意染色。

外部 `n-zero-pairs-parent-current-review.html` 的哈希仍是
`34f1b2f...`，生成时间早于当前 06:35 strictView；它没有新的蓝/橙底色和图例。
这属于父层展示产物需要重新导出，不是当前生产 renderer 的缺口。父层应以
当前源码重新生成审核 HTML 后再做最终 browser 复核。

## 未改内容

本反审计只更新了本文档；未修改 strictView、search、certificate、audit、
algebra/render、外部产物或共享 Wiki，也未启动扫描。
