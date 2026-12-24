# P 开弧最大值饱和算子独立反审

## 结论（实现收尾后）

**可接入。** `bool.wall2-open-arc-max-fill` 的数学命题和 checker 判断独立反审通过；父代理已完成共享注册、完整 trace 渲染分派、可读性审计和浏览器脚本接线。当前无 options 的默认 `Prover.proveHint` 在原盘与三弧推广上都返回 v2 直接证明，公共 `verifyProof`、文本/HTML 渲染和审计均通过，原、推广各呈现两张卡。

收尾核对结论如下。

1. **数学与边界正确。** checker 对一段或多段、奇偶长度、跨环 `7→0`、已知旗子、完整未知环、已知空格/盘外切口、未定区域和精确 evidence 的判断成立；不读取其他数字读数、总雷数或 `ctx.adj`。
2. **去重范围正确。** 父代理把生产 `generate` 收窄为只发布至少两条开弧的候选；单条奇数开弧留给既有 `bool.wall2-odd-arc-fill`。新 checker 仍保持通用一段/多段判断，这项限制不属于数学前提。
3. **图卡足够简单且自足。** View 只用公共 `ProofWriter`，每个合法 trace 步骤拆成两张卡：第一张标题为“每段都达到最多雷组”，只写断开的各段、每段最多几组与读数恰好达到合计，`conclusions` 为空且 `after === before`，不提前标出最终雷空；第二张标题为具体的“A是雷/为空”，重复线索、各段单格字母和必要区色，再讲奇数段雷空交替并标出 trace 实际结论。两张卡都不依靠隐藏枚举或未证明上限。
4. **公共验收通过。** 原例和推广都由默认 `Prover.proveHint(publicInput)` 找到新算子证书，由公共 `verifyProof` 重放；公共文本/HTML 均渲染两卡；`scan_proof_audit.auditProof` 均返回 `verified-simple-candidate`、`renderedCardCount: 2` 与 `checked-readable-relation:bool.wall2-open-arc-max-fill`。同命令 `reject` 已保留并实际拒绝。

## 首轮反审发现及处理状态

首轮独立反审快照提出四项修改；它们均已落实并在收尾后复验。

1. **同命令拒绝测试。** `hint-tool/pattern_cases/p5-8092-r1.js` 已增加 `{op, change}` 形式的 `reject`：保留授权线索 `19=3`，只把第五行改成 `1...?`，使剩余各段最多只能形成 2 组雷。`node hint-tool/check_pattern.js p5-8092-r1 p5-8092-r1-promoted` 已在真实生产注册表中确认原声明被拒绝。
2. **图卡切口用词。** View 已统一写成“已知空格或盘外空位”，图下注释分别列出“盘外空位在……”和“已知空切口在……”，两张卡都保留。
3. **Wiki 一般命题。** `docs/p-arc-max-saturation-wiki-fragment.html` 已补上“环上没有已知雷”，并明确本步核对授权线索读数、环上的已知空格或旗子及盘外位置，其他数字格的读数不参与。
4. **研究文档前提。** `docs/research-p5-8092-r1.md` 已把“环上没有已知雷”“已知空格或盘外空位”的条件写全，并记录默认入口、两卡实现和生产去重结果。

共享接线已由父代理完成：`proof_composition.js` 注册算子，`proof_algebra_view.js` 按完整 trace 调用本视图，`scan_proof_audit.js` 通过实际渲染检查认可 readable 关系，页面脚本与 Wiki 条目也已接好。

## 数学与边界核对

设授权 `[P]` 线索的八邻环中，盘外位置和已知安全格为零切口，环上又没有已知雷。所有未定格被切成互不相接的开放段，长度记为 `L_i`，各段形成的雷组数记为 `g_i`。

一段连续未知格要形成 `g` 组雷，至少需要 `g` 颗雷和 `g-1` 颗组间空格，所以至少占 `2g-1` 格。于是 `g_i ≤ ceil(L_i/2)`。切口是安全位，段与段之间的雷组不能相连，因此线索读数等于 `sum(g_i)`。

当读数等于 `sum(ceil(L_i/2))` 时，每个 `g_i` 都达到自己的最大值。若 `L_i=2m-1` 为奇数，达到 `m` 组时 `2m-1` 格只够放置 `m` 颗单雷和 `m-1` 个单空格，首尾不能留空，排法唯一为“雷、空、雷……雷”。偶数段即使达到 `ceil(L/2)` 也不逐格固定，例如两格一组可以是“雷、空”“空、雷”或“雷、雷”。实现只在饱和后对奇数段发出逐格结论，完全正确。

边界核对结果如下。

| 条件 | 实现行为 | 结论 |
| --- | --- | --- |
| 已知旗子或状态 `1` 在环上 | `analyze` 直接返回 `null` | 正确。已知雷可能连接两侧雷组，不能继续把两端当作零切口。 |
| 完整八格全未知，没有切口 | `starts` 为空，不形成开弧 | 正确。不能套用有界奇数弧的首尾判断。 |
| 未知弧跨槽 `7→0` | 起点用 `(k+7)%8`，延伸用模 8 | 正确。`[3,0,1]` 边界样例按环序得到目标 `0` 为空。 |
| 偶数长度弧饱和 | 计入最大组数，但不生成该弧的逐格声明 | 正确。 |
| `?` 已知安全格 | `parseRows` 为 `0`，作为切口 | 正确。 |
| 总雷数和 `ctx.adj` | 算子完全不读取 | 正确。 |
| evidence 授权 | 只接受 `ctx.clues` 中唯一同格同值线索，并核对盘面该格数字 | 正确。其他数字格只作为安全状态，不读取数字。 |

独立模型枚举使用 `N=2` 和 `N=3` 的全部线索位置，把环上的每个位置分别设为未定或已知安全，盘外固定为零，再遍历读数 `0..4`。这覆盖无切口完整环、多种盘外切口、已知空格切口和跨环段，共 `2,240` 个位置与读数组合。对每个被测结论，另行枚举全部 256 个环掩码，只保留遵守已知状态和读数者。结果是检查了 `840` 次算子发出的逐格判断，错误结论 `0` 次，饱和奇数弧中被所有合法掩码共同固定却漏发的格也为 `0` 次。

直接 checker 拒绝矩阵还确认：完整未知环、环上旗子、偶数段单格、读数未饱和、evidence 读数不符、重复 evidence、错误雷空值和已知格声明全部返回 `false`。原盘合法目标声明返回 `true`。收尾支持脚本再次覆盖这些拒绝方向，包括偶数段逐格拒绝、撤去关键未知格后的同命令拒绝、错误声明、额外声明、带前提声明和已知雷环拒绝。

## 与现有原子的关系

既有 `hint-tool/proof_wall2_simple.js` 只有两个 `[P]` 原子。

- `bool.wall2-zero-safe` 只处理读数 `0`。
- `bool.wall2-odd-arc-fill` 要求环上全部未知格恰好组成一条奇数开弧，并且 `check` 强制 `premises.length === 0`。它不消费“某条弧达到最大组数”的中间结论，遇到原盘的两条开弧直接不产生声明。

`Composition` 的 `count` 理论统计被选格组中的雷数，命题主体是 `cells/side/value`，没有“连续雷组数”的理论或原子。因此不能把本算子改写成现有 `count.sum`、`count.tight`、`count.fill` 加 `wall2-odd-arc-fill` 的组合；若坚持这种做法，需要先新增“开弧最多贡献若干雷组”的命题和通用组数饱和理论，再改写 `wall2-odd-arc-fill` 使它接受该前提，新增关系反而更多。通用格组计数饱和也不能直接表达段内连续雷组数，因为相邻两组之间必须至少隔一个空格，组数不是格组中雷数的简单上下界。

新算子确实表达了一个现有原子无法组合出的多开弧饱和关系。它不限定固定盘面形状，弧数、长度、朝向和目标位置都可变。单条奇数开弧是其特例；按最终去重设计，生产 `generate` 只发布至少两条开弧的证书，单条奇数开弧继续走旧 `wall2-odd-arc-fill`，避免两条生产路径重复。checker 仍接受一段或多段，数学前提不因生产去重而收窄。

三弧推广盘的三条弧为 `[0]`、`[2,5,8]`、`[6]`，上限分别为 `1、2、1`。少用任意一条弧的上限，其余上限之和都小于读数 `4`，所以三条弧都实际参与饱和。原盘两条弧的上限 `1、2` 也缺一不可。证书把同一线索的全环判断作为一步，盘面条件本身确实要求各段共同饱和。

## 两卡图卡与 Wiki 核对

原先一张卡有八段，读起来过长；现由同一完整合法 trace 严格渲染为两张卡，两卡都取自同一个已核对步骤，作用域均为 `root`，角色均为 `derive`，没有手填步骤或混入其他作用域。

- **第一张卡：** 标题固定为“每段都达到最多雷组”，这是真正的数量结论。正文只讲断开的各段、每段格数与“最多形成几组雷”，并用“每组至少占一格、相邻两组至少隔一个空格”说明上限，随后说明各段上限合计恰好等于线索读数，所以每段都必须达到自己的最多组数。该卡的 `conclusions` 为空，`after` 等于步骤前盘面，图卡不出现最终“是雷/为空”，也不提前讲奇数段交替。
- **第二张卡：** 标题严格写成具体目标结论“A是雷”或“A为空”。正文重新写出授权线索读数、各段格数与最多组数，说明奇数长度段达到最多组数时只能从雷开始、按“雷、空、雷……”交替，再逐格列出实际结论并点明目标结论。
- **独立性：** 两张卡都按环序标出每段单格字母，多格未知段整段染色，并显示授权线索编号；第二张卡重复这些线索、字母与必要区色，读者无需回看第一张卡即可独立核对。图下注释在两张卡中都分别写出盘外空位和已知空切口的方向。
- **严格性：** `render` 只接收完整连续的根作用域 trace，核对版本、状态、目标、起止盘面、假定盘面、连续步骤、读取记录、声明后的盘面、子证明和导入/假设。传入单步、状态不连续、错误盘面、未解释步骤、根含子证明或证明盘面被篡改都会失败，不能按当前算子名筛选后忽略其余步骤。

卡面没有把枚举或算式藏进正文，也没有未证明的上限：雷组上界来自每组的至少一格雷与必要间隔，奇数段逐格唯一来自格数恰好被“雷”和单空格占满。公共 `ProofWriter` 负责字母、染色、线索编号和渲染。Wiki 片段给出同样的适用前提、上限理由、偶数段反例和读取边界；直接证明仍留在盘面卡片中。

## 实际命令与证据（最终实现）

### 通用单命令

```bash
node hint-tool/check_pattern.js p5-8092-r1 p5-8092-r1-promoted
```

实际输出：

```text
PASS p5-8092-r1 · bool.wall2-open-arc-max-fill；关键前提移除后拒绝 bool.wall2-open-arc-max-fill · 44 ms
PASS p5-8092-r1-promoted · bool.wall2-open-arc-max-fill · 6 ms
```

原例的 `reject` 保留授权线索 `19=3`，只把第 5 行改成 `1...?`，令剩余开弧最多形成 2 组雷；同一条命令实际重放并确认原声明被拒绝。

### 专项支持命令

```bash
node hint-tool/pattern_cases/p5-8092-r1-support.js
```

实际输出：

```text
PASS 原盘 p5-8092-r1 · 2 段 / 上限 3 · 2 卡：每段都达到最多雷组 → A是雷
PASS 推广 p5-8092-r1-promoted · 3 段 / 上限 4 · 2 卡：每段都达到最多雷组 → A为空
DEFAULT ENTRY 已接入：原推广 P.proveHint、公共 verify/render 与 audit 均通过，各 2 卡。
PASS P 多开弧最大值饱和、原例、三弧推广、拒绝测试、图卡与 UMD；冻结第 2 行已精确核对
```

支持脚本的正例发现只调用不带 options 的 `Prover.proveHint(publicInput)`，随后调用公共 `Prover.verifyProof`；sidecar 自定义 registry 只出现在明确标注的独立拒绝断言中，不参与正例搜索、选路或公共证书验收。脚本还检查：

- 两张卡的标题、卡序、第一张不提前标出雷空、第二张独立重复线索/字母/区色并标实际结论；
- 公共文本/HTML 对原例和推广都产生两张卡，audit 均为 `verified-simple-candidate`、`renderedCardCount: 2`；
- 偶数段逐格拒绝、撤去关键未知格后的拒绝、无总雷数/无 `adj` 代理、UMD 装载；
- 公共 `render` 拒绝单步、状态不连续、错误盘面、错误读取、根子证明、假定盘面被改及夹入未解释 `count.fill` 的 trace；
- 单弧去重：三格单开弧时新 `generate` 不发布候选，新 `check` 仍接受一段饱和，默认入口返回既有 `bool.wall2-odd-arc-fill`。

### 默认入口与去重的结构化输出

无 options 直接调用 `Prover.proveHint`、公共 `verifyProof`、`renderProofText/Html` 和 `auditProof` 的实际结果：

```json
{
  "original": {
    "ok": true,
    "mode": "direct",
    "steps": 1,
    "op": "bool.wall2-open-arc-max-fill",
    "verify": true,
    "verifyErrors": 0,
    "cards": 2,
    "titles": ["每段都达到最多雷组", "A是雷"],
    "classification": "verified-simple-candidate",
    "flags": [
      "formal-verified",
      "evidence-boundary-verified",
      "certificate-v2",
      "mode-direct",
      "checked-readable-relation:bool.wall2-open-arc-max-fill",
      "simple-direct-candidate",
      "human-review-required"
    ],
    "renderedCardCount": 2,
    "textOrder": true
  },
  "promoted": {
    "ok": true,
    "mode": "direct",
    "steps": 1,
    "op": "bool.wall2-open-arc-max-fill",
    "verify": true,
    "verifyErrors": 0,
    "cards": 2,
    "titles": ["每段都达到最多雷组", "A为空"],
    "classification": "verified-simple-candidate",
    "flags": [
      "formal-verified",
      "evidence-boundary-verified",
      "certificate-v2",
      "mode-direct",
      "checked-readable-relation:bool.wall2-open-arc-max-fill",
      "simple-direct-candidate",
      "human-review-required"
    ],
    "renderedCardCount": 2,
    "textOrder": true
  },
  "dedup": {
    "singleArc": [[0, 1, 2]],
    "newGenerateCount": 0,
    "newCheckerAcceptsOneArc": true,
    "defaultOneArcOp": "bool.wall2-odd-arc-fill"
  }
}
```

公共正文中，第一张卡位于“第 1 步：每段都达到最多雷组”，其正文不含“是雷”或“为空”；第二张卡位于“第 2 步：A是雷/为空”，并包含 `所以A是雷/为空`。公共审计均没有 `text-enumeration`、隐藏枚举、渲染失败或证据边界失败标记。

### 独立模型与 checker 证据

独立模型枚举脚本再次对当前 checker 执行：对 `N=2,3` 的每个线索位置枚举环上已知安全/未知状态与读数 `0..4`，再枚举全部 256 个环掩码筛选合法解。

```text
{"cases":2240,"claimChecks":840,"badClaims":0,"missedFixed":0}
```

首轮直接 checker 拒绝矩阵（checker 数学未改动，收尾支持脚本继续覆盖同类拒绝）的结果为：

```json
{
  "validOriginalClaim": true,
  "fullUnknownRingRejected": false,
  "flagOnRingRejected": false,
  "evenArcCellRejected": false,
  "nonsaturatedRejected": false,
  "mismatchedEvidenceRejected": false,
  "duplicateEvidenceRejected": false,
  "wrongClaimRejected": false,
  "knownCellRejected": false
}
```

冻结第 2 行只读核对结果如下，证明输入键只有 `N、evidence、p、rows、target`，没有总雷数：

```json
{
  "id": "normal:P:5x5/[P]5x5-10-8092@r1",
  "N": 5,
  "rows": ["...11", "1.2..", ".2.2.", "....3", "1...."],
  "target": {"cell": 14, "value": 1},
  "p": true,
  "evidence": [{"kind": "clue", "cell": 19, "value": 3, "p": true}],
  "proverInputKeys": ["N", "evidence", "p", "rows", "target"],
  "evidenceSha256": "1a4e0549282281eb194c21672720e3e2e32d2dc56f6ce353c105ee33edb80691"
}
```

收尾后关键文件 SHA-256：

```text
3c15ef1dcfd9c37322f2a30b51cac638bb7a31166eb4b589e8d8463e0f2d3259  hint-tool/proof_p_arc_saturation.js
d1eb5d6d266b43b22918cd06ffab8b48067cbc2403b207230044c03a7a596926  hint-tool/proof_p_arc_saturation_view.js
f8713b1ed8005af56f08d9c0b18452c4947a8a1a29c77833839e3efbb9b19cb8  hint-tool/pattern_cases/p5-8092-r1.js
894df85254481f1881f5a506a4b55b2555688830aa342d68636200889c519780  hint-tool/pattern_cases/p5-8092-r1-promoted.js
e426e6d9b540646098d5c934ed54f1762b281c72da9ff6041b8ab4889e245c0f  hint-tool/pattern_cases/p5-8092-r1-support.js
2345f9235c129e99b29b79569bbd5dbb65fd43fd1f6d0f83e7845402bf640789  hint-tool/proof_wall2_simple.js
5c8f3ab5bb2680a7a33fae624c48bd5994678e6d0d8629a7d2083634cc2c0d93  docs/research-p5-8092-r1.md
c61b5fd48082f94d5dc45aaab48270b4e405efb11f4b9947db8c613285061123  docs/p-arc-max-saturation-wiki-fragment.html
```

关闭新算子的首轮基础组合搜索曾返回 `{"status":"open"}`，确认原盘不能由既有原子直接组合完成；加入多开弧饱和算子后，默认入口由统一算子搜索直接产生一步新证书。
