# Q5-12145 round 18：默认入口改为正向搜索后得到两卡直证

**可変命题。** 若若干互不相交的未知格组各至少含有所需数量的雷，而这些数量之和已经等于全部未知格中剩余的雷数，则这些格组外的未知格全为空；组数、每组的位置和大小、各组所需雷数以及总雷数都可以改变。

研究源为 `/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/244e0c7bbf45f76c.json`，关卡 `[Q]5x5-10-12145@r18`，目标为编号 `10` 的安全格，即 `(2,0)`。盘面如下。

```text
F312F
F?F3?
.F?3F
.?3F?
.?F3F
```

精确证据只有 `[{kind:"quad"},{kind:"total",value:10}]`。数字格只作为已知安全格，`proof.clues` 为空，不读取任何数字。

## 原盘推理

盘面已有九面旗。总雷数为十，所以三个未知格 `{10,15,20}` 中恰有一颗雷。

以编号 `15` 为左上角的 2×2 方块是 `{15,16,20,21}`。其中 `16、21` 已经翻开，没有旗。按 `[Q]`，未知的蓝区 `{15,20}` 至少有一颗雷。总雷数只允许再放一颗雷，因此蓝区外唯一未知的绿框 `A`，也就是目标格 `10`，必为空。

以前写过的两条原盘来源仍然成立。

| 来源 | 结论 |
| --- | --- |
| `total` | `{10,15,20}` 恰有一颗雷 |
| `quad top=15` | `{15,20}` 至少有一颗雷 |

根搜索先写出方块来源，再由 `bool.unique-intersection` 将它与总雷数合起来，直接得到 `10` 为空。这只用到原题的两项证据，没有新增专用几何算子。

## 修复前的历史记录

修复前，默认 `P.proveHint` 虽然公开重放通过，却返回旧的反证路径：假设目标格 `10` 为雷，得到 `total-unit → quad-conflict`，审计分类为 `structural-refutation/cases`。旧正文使用坐标和“反证、假设、矛盾”，没有经过公共 `proofwriter`，捕获到的图卡数为零。

当时的六种探测只用于定位缺口，现已改为历史描述，不再作为当前硬断言。

| 修复前调用 | 当时结果 |
| --- | --- |
| 默认 `P.proveHint` | 旧反证 `total-unit → quad-conflict` |
| 普通偏好 `avoidRefutation/avoidArithmetic/avoidCases` | 仍是同一旧反证 |
| `atomicOnly:true` | 新图卡根反证，正文出现反设、矛盾和上下界措辞 |
| `atomicOnly + avoidRefutation` | 标为直证，但步骤是 `cases`，正文含分支假设与矛盾 |
| `atomicOnly + avoidRefutation + avoidCases` | 仍返回同一张 `cases` 卡 |
| `atomicOnly + avoidRefutation + maxDepth:0` | 当时只有这条非默认入口得到两步正向直证 |

这些探测把问题定位在选择与调度。生成器本来已经能给出方块来源和下一步 `bool.unique-intersection`，公共校验器也能接受完整两步链。默认混合搜索却让直证与反证同分，且 `maxDepth=1` 的分类结构会继续消耗搜索工作量。

父级随后只改了默认正向选择：

```text
discoverUnified(preferConnDirect || preferQuadDirect)
```

于是 `preferQuadDirect` 也进入 `discoverUnified(true)`，只跑正向搜索并把深度设为 `0`。默认入口现在稳定返回以下目标依赖链。

```text
source(quad 15)      → {15,20} 至少有一颗雷
bool.unique-intersection → 与总雷数合用，得到 A 为空
```

## 当前实际正文

默认 `P.proveHint` 经公共 `P.renderProofText` 输出的正文如下。

```text
定理：目标必为空。
第 1 步：蓝区至少有 1 颗雷。按 [Q]，每个 2×2 方块至少有一颗雷。蓝区、橙区是这样的方块。其中橙区已知是空。其余未知格蓝区至少有 1 颗雷。
第 2 步：绿框 A为空。由总雷数，蓝区、绿框 A恰有 1 颗雷。 由结论 1，蓝区至少有 1 颗雷。 因此绿框 A为空。
综上，目标必为空。
```

正文没有反证、假设、分类、枚举、算式、名额或容量措辞。“2×2”只表示方块形状。

## 当前 `proofwriter` 数据

`find` 对同一份已重放证书分别调用公共 `P.renderProofHtml` 与 `P.renderProofText`。两次调用都经过 `View.createProofWriter`，每份各生成两张卡，且两张卡与实际目标依赖链的两步一一对应。两次渲染的卡数据完全相同。

```json
[
  {
    "title": "<span class=\"wr-token wr-blue\">蓝区</span>至少有 1 颗雷",
    "text": "按 [Q]，每个 2×2 方块至少有一颗雷。<span class=\"wr-token wr-blue\">蓝区</span>、<span class=\"wr-token wr-orange\">橙区</span>是这样的方块。其中<span class=\"wr-token wr-orange\">橙区</span>已知是空。其余未知格<span class=\"wr-token wr-blue\">蓝区</span>至少有 1 颗雷。",
    "letters": [],
    "regions": [[15, "blue"], [20, "blue"], [16, "orange"], [21, "orange"]],
    "clues": [],
    "newCells": []
  },
  {
    "title": "绿框 <b>A</b>为空",
    "text": "由总雷数，<span class=\"wr-token wr-blue\">蓝区</span>、绿框 <b>A</b>恰有 1 颗雷。<br>由<button type=\"button\" class=\"proof-ref\" data-proof-ref=\"1\" aria-label=\"跳转到结论 1\">结论 1</button>，<span class=\"wr-token wr-blue\">蓝区</span>至少有 1 颗雷。<br>因此绿框 <b>A</b>为空。",
    "letters": [[10, "A"]],
    "regions": [[15, "blue"], [20, "blue"]],
    "clues": [],
    "newCells": [10]
  }
]
```

单格目标 `10` 只在结论卡标为字母 `A`。蓝区 `{15,20}` 在两卡中保持同色，橙区 `{16,21}` 在第一张卡中标为已知空位。精确证据不含线索，所以两卡的 `clues` 都为空，没有线索序号。结论卡只填写新推出的目标格 `10`。

## 独立样例与推广

标准样例位于 `hint-tool/pattern_cases/q5-12145-r18.js`。其 `find` 只传入原题精确证据，调用默认 `P.proveHint`，再用公共校验器重放，并检查 `proofwriter` 从同一证书和目标依赖链生成 HTML 与文本卡片。

负例只保留两项当前检查：从精确证据中删去 `quad` 或 `total` 后，默认入口都不能推出目标为空。旧失败探测以 `historicalFindings` 保存为描述，不再运行六种预算或手工拼接证书。

```bash
node hint-tool/check_pattern.js q5-12145-r18 q5-disjoint-lower-fill q-three-disjoint-lower-fill
```

推广直接复用现有 [q5-disjoint-lower-fill.js](/home/cgf/文档/GitHub/14msv-hint-tool-proof-scan/hint-tool/pattern_cases/q5-disjoint-lower-fill.js) 与 [q-three-disjoint-lower-fill.js](/home/cgf/文档/GitHub/14msv-hint-tool-proof-scan/hint-tool/pattern_cases/q-three-disjoint-lower-fill.js)。前者验证两组，后者由同一个 `find` 验证三组且任一组都不能删去，没有另造定理测试。

本次只修改本文和该独立样例。共享搜索、组合器、校验器、渲染器与 Wiki 均未再修改，也没有提交。
