# W5-10324 r1 的独立四卡展示原型

本轮实现了 `hint-tool/proof_wall_readable.js` 和五个
`hint-tool/pattern_cases/w5-wall-arcs-readable*.js` 样例。只修改这些新文件和本文。
模块尚未接入生产搜索、生产 renderer、wall planner 或 auditor。

原型 `findRoot` 和公共重放通过，表示现有 `wall-unit` 证书能够支撑四卡展示，
不表示 `P.proveHint` 已经选中新模块，也不表示网页已显示四卡。
此前通过替换 `P.renderProofText` 字符串得到的审计结果不能检验真实展示接入，
本轮不再把它列作验收，也没有替换或修改 auditor。

## 原盘和精确证据

研究记录为
`/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/d63d49fa3f0586c2.json`。
目标 `cell=17` 的零基坐标为 `(3,2)`，结论为空。

```text
....F
..bc.
.....
...ba
.....
```

最小证据只有 `clue 18 = 12` 和 `clue 19 = 11`。
其他数字格只贡献已经翻开、因此安全的状态，不读取它们的数值。旗 4 不在这两个环上，
本例不需要它。全盘总雷数没有进入推导。

`W` 的语义已经由仓库 decoder 和已提取的游戏 IL 核实。八邻环从左上开始顺时针排列，
首尾相邻，越界位置为空。读数中的每个数字是一段连续雷的长度。
`12` 是一颗单雷和一段两连雷，`11` 是两颗在环上互不相邻的单雷。
语义来源为 `hint-tool/game_clue_decoder.js`、`hint-tool/engine.js`，以及
`14msv-proof-scan-data/external/analyzer-symbols-tapa.json` 中的
`TapaTemplate..cctor` 与 `variants-puzzlegrid.json` 中的 `PaintCell`。

```text
环 18「12」
12 — 13 — 14 — 19空 — 24 — 23 — 22 — 17 — 回到12

环 19「11」
13 — 14 — 板外空 — 板外空 — 板外空 — 24 — 23 — 18空 — 回到13
```

公共弧是 `{13,14}`、`{23,24}`。独有弧沿环排列为 `22—17—12`。

## 通用关系与明确边界

前提是一条墙线索显示若干互不相邻的单雷，其所有非空位置分成若干条短弧，
每条短弧都包含一格或两格，且短弧条数恰等于单雷数。
这些短弧必须全部位于另一条墙线索的环上，并且在另一环里仍保持各自相邻，彼此不接触。

另一环除这些公共短弧和已知空格外，只剩一条连续独有弧。它的雷数比公共短弧的条数多一，
并且要求存在一段非单雷。目标在独有弧内部，两侧邻格都在同一独有弧里。

由源线索，每条短弧至多一雷，而所有短弧一共必须放满所需的单雷，所以每弧恰一雷。
另一环中公共弧已经包含这些雷，独有弧恰有最后一雷。
各公共弧和独有弧内部都至多一雷，公共弧之间又不相接，因此连续双雷只能跨过公共弧与
独有弧的交界。独有弧里的那一雷在交界端点，独有弧内部的格全空。

公共弧长度至多二是有数学理由的前提。一格或相邻两格最多放一颗互不相邻的单雷。
三格弧已经可能在两端放两颗，不能用同一张“每弧至多一雷”卡解释，模块明确拒绝。
独有弧长度至少三使它存在内部目标，长度上限只来自游戏本身的八邻环。

实现没有匹配字面读数 `11`、`12`，也没有固定公共弧条数。设公共弧条数为 `k`，
源线索必须给出 `k` 个单雷，接收环必须有 `k+1` 颗雷且要求非单雷段。
在上述分弧关系下，连续段至多长二，所以接收线索只能有一段长度二和其余单雷。
这从关系推出原盘的 `11/12`，也容许推广例的 `1/2`。

模块仍有明确适用边界。它只说明两条线索间的这种短弧关系，不组合三条以上线索的联合推理，
不支持一般长公共弧或多颗独有余雷。生产上下文可以包含任意多条当前授权线索，
finder 从中遍历两线组合，inspect 用明确引用只取实际选中的两条。
这不等于通用覆盖任意墙线索结构。

## 四张朴素卡

实际图卡通过公共 `View.createProofWriter` 生成。多格组用色区，单格用字母，
线索编号沿用上下文证据顺序。以下用格号复述，便于对照原盘。

**公共两弧各有一颗雷。**

线索 19 的「1 1」表示两颗互不相邻的单雷。已翻开的格 18 为空，三个板外位置也为空。
其余位置分成相邻的 `13—14`、`24—23` 两弧，每弧至多一雷。
两弧一共要放两颗单雷，所以各有一颗。

**独有弧恰有一颗雷。**

线索 18 的「1 2」在环上共有三颗雷。公共两弧各有一颗，已经有两颗在公共格里。
其余能放雷的位置只剩 `22—17—12`，所以这里恰有最后一颗雷。

**双雷段必须跨过两条交界。**

公共两弧各只有一雷，独有弧也只有一雷，各弧内部都不能连成双雷。
在环 18 上，这些弧能相接的边只有 `12—13`、`22—23`。
「1 2」要求一段双雷，所以它必须跨过这些交界，独有弧里的这一雷在端点 12 或 22。

**目标为空。**

独有弧只有一雷。跨边界双雷的这一雷在两端，所以中间格 17 为空。

第一卡把源环的每个已知空格都用 `api.cell` 点名，并在小棋盘上标字母。
原盤源环的已知空格是线索格 18，promotion 中还包括刚刚推空的格 14。
这些格的安全状态来自 replay 的 `before`，没有借它们的数字读数。

前三卡的 `conclusions` 为空，`after` 与同一个 `before` 完全一致。
最后一卡才填写该 `wall-unit` 步骤的安全结论。
模块拒绝原步骤中存在四卡没有解释的其他雷空结论，以避免部分替换卡面后藏掉结论。
独有弧较长时，最后一卡把原步骤确认的多个内部安全格逐个用字母写出。

## 原型接口和展示核对

模块导出 `prototype: true`。

```js
const Wall = require('./hint-tool/proof_wall_readable');

// 搜索只返回现有 wall-unit 步骤及选中的两条引用。
const found = Wall.findPresentation(ctx, before, ctx.target);
// found = { step, refs: { source, receiver }, evidence }

// 从 before 和明确选中的实际证据重新核对，不相信保存的弧组。
const witness = Wall.inspect(ctx, before, found.step, ctx.target, found.refs);
const shown = Wall.render(ctx, before, found.step, { first: 1, refs: found.refs });
// shown = { witness, cards, html, text }
```

`ctx.clues` 是当前授权线索目录，不是全盘数字扫描结果。
如果另有 `ctx.evidence`，所选两条的格号和读数必须确实在其中。
额外授权线索或规则可以存在，但不用于这条关系。
返回的 `evidence` 只含实际选中的两条墙线索。

`inspect` 重算源环的短弧、公共弧在另一环中的相邻关系、独有弧、交界边和内部目标，
并调用现有 `Core.inspectWall` 与 `Core.wallConclusions` 检查原 `wall-unit` 结论。
这些调用仅使用所选两条，未实现新的数学 checker 或新算子。

`findRoot` 是暂时的、未挂接的原型入口。它首先使用上述 finder。
已有旗尚未把源弧另一格推空时，它可以先产生一条现有单环 `wall-unit`，
再在该前步之后的状态寻找四卡展示。它最多尝试一条前置步骤，这是单列的搜索预算，
不是数学上的弧长或线索数限制。

样例从同一个 `findRoot` 自行找证，没有给 finder 手填弧组或答案。
随后先通过公共 `P.verifyProof`，再重放前步取得展示的 `before`。
样例还用独立的八位置循环雷段 oracle 检查每条短弧恰一雷、独有弧恰一雷、
双雷确实跨交界及内部格空。oracle 只验证证据，不生成正文。

## 推广与验收

| 样例 | 关键变化 | 原型实际结果 |
| --- | --- | --- |
| `w5-wall-arcs-readable` | 原始最小证据和目标 17 | 一条两环 `wall-unit`，四卡 |
| `w5-wall-arcs-readable-promoted` | 公共弧中格 13 已有旗，单环前步推空 14 | 公共弧从两格缩为一格，重算后四卡 |
| `w5-wall-arcs-readable-long` | 两中心相隔两行，公共弧是两面旗，独有弧变为五格，目标偏离弧中点 | 单环 `wall-unit` 推出三个内部格空，四卡 |
| `w5-wall-arcs-readable-single` | 只剩一条公共弧，源读数为 1、接收读数为 2，独有弧变为七格 | 单环 `wall-unit` 推出五个内部格空，四卡 |
| `w5-wall-arcs-readable-catalog` | 当前授权目录加入另一条数字线索 | 仍只选 18、19，不把第三条写进推导 |

最后一个样例把第三条线索的读数设为一读取就报错的 getter，带明确引用的 inspect 和 render
仍正常完成。finder 也在有效组合上返回，没有把第三条读数作为目标推理的一部分。
图中未使用的数字格仍可显示其盘面数字，它们没有线索编号，也没有对应读数前提。

样例检查 HTML 与文字来自同一组公共 writer cards，前三卡完全不修改盘面，
只有最后一卡标出本步新安全格。源环已知空格、线索编号、单格字母及整组颜色都核对了
card 数据。正文没有算式、名额、容量、目标假设、分类或“逐格对齐”。
本轮没有做浏览器布局验收。

负向检查包括删除选中线索、从显式 evidence 中撤去一条选中线索、向步骤注入另一线索引用、
篡改目标结论、预先填写目标、撤去源环已知空格，以及将源读数改为 1 或接收读数改为 13。
这些情况均不能按原关系展示。独有弧端点也不能由此关系证空。
额外授权总量不会触发拒绝，模块只是忽略它。

唯一验收命令已通过。

```bash
node hint-tool/check_pattern.js w5-wall-arcs-readable w5-wall-arcs-readable-promoted w5-wall-arcs-readable-long w5-wall-arcs-readable-single w5-wall-arcs-readable-catalog
```

```text
PASS w5-wall-arcs-readable · wall-unit
PASS w5-wall-arcs-readable-promoted · wall-unit → wall-unit
PASS w5-wall-arcs-readable-long · wall-unit
PASS w5-wall-arcs-readable-single · wall-unit
PASS w5-wall-arcs-readable-catalog · wall-unit
```

## 生产 wall-unit 的最小 hook

本轮没有修改任何锁定文件。后续接入须做展示和卡数两处一致的选择。

第一处是 `proof_render.js` 的 `wallUnitCards` 入口。
把独立模块作为 UMD 依赖注入，用实际的 `stateBefore`、已校验的 `step` 和真实证据目录
调用 `Wall.render`。返回非空时，HTML 使用 `writer.html`，调试文本使用同一批 cards 的
`title`、`text`。返回空时继续现有 planner。
不要用未来状态、证明的最终 facts 或手填展示计划替代 replay 的 before。

```js
// 在 wallUnitCards 的原有签名内，示意最小展示选择。
const writer = View.createProofWriter(proof);
const shown = WallReadable.render(proof, state, step, { first, writer });
if (shown) {
  return shown.cards.map(card => opts
    ? writer.html(proof, [card])
    : { outcome: stripTags(card.title), text: stripTags(card.text) });
}
// 原有 wallUnitCards 逻辑继续。
```

`stripTags` 在此示意把公共 writer 已解析的 HTML 文案转成调试文本。
它不能提供另一套推理文字。Node 依赖与网页脚本加载也需要同步注入新模块。

第二处是 `proof_certificate.js` 的 `cardCount`。
同样用真实 before 调用 `WallReadable.inspect`，能接受这组展示时返回四张，
其余情况继续现有 `WallCardPlan.plan`。
否则第一步实际显示四张，后续步骤仍按旧七张编号，复杂度统计也会失真。
这处只调整展示宽度，不改变 `wall-unit` 的数学校验。

接入以后再从真实 `P.proveHint` 返回的证书验证 HTML、调试文字、后续步骤编号和审计结果，
并做一轮代表盘的浏览器检查。本轮通过的是独立原型入口和公共证书重放，
没有声称生产默认选择或网页显示已经完成。

## 父代理接入复核

父代理已接入实际 `wallUnitCards`、公共 `cardCount` 与两个网页依赖。原盘及独有弧变为五格的推广盘，默认 `P.proveHint` 自行找到本关系，经公共重放后分别显示四卡，复杂度也是四卡；实际浏览器图文已核对。命令 `node hint-tool/check_pattern.js w5-wall-arcs-readable w5-wall-arcs-readable-long` 通过。旗子推广盘默认采用更短的旧 `wall-chain`，未强制改变其排序；其原型四卡验收仍保留。
