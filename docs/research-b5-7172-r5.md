# B7172 r5：共同格至多一雷，A 是雷

精确输入为 `rows=['FF22?','??..F','2....','.....','.....']`，
目标 `{cell:15,value:1}`；仅授权 `clue10=2` 与 `balance`，无 total。
其他数字只作为已知空格，不读取其值。原例下载真值独立核对通过。

## 通用性质与原子选择

一个已数出的格组还要的雷，扣掉已发表关系给共同格的上限后，恰好填满剩余格，
则剩余格全是雷。格组长度、雷数和 B 线方向可变；计数可来自当前作用域的
已发表 count 或 legacy bound，差分可来自已发表 exact color-difference，
不要求直接数字来源。

原例的授权线索看到 `{11,15,16}`，还要2颗雷。第一行只有两面旗；
第二列有一面旗，剩余未知格为 `{11,16,21}`。B 使两线雷数相同，
双方去掉同样多的旗后，该格组还要1颗雷。因此共同格 `{11,16}` 至多1雷，
余下的1颗只能在目标15。

父提出的直接差分方向也是成立的：两个 exact 来源相消得到15比21多一雷。
旧 `proof_balance_difference_recipes.js` 的 `finish` 只考虑上界为0的格组。
由该差分得到21空后，原线索的格组不含21，旧 finish 无法把其剩余部分填满。
这不要求新增数学原子：复用原始 B 差分的非零上界，投影到共同格，再扣线索即可。

新候选的公开步骤为：

```text
count.source
b.line-difference
n.difference-upper-bound
count.project
count.remainder
count.fill
```

没有私有 closure、定制 runtime/registry、反设或分类。候选只是上述既有原子的
组合，所有候选逐步经过公共 inspector，完整证书再由公共 verify/replay 核验。

## 真正推广与验收

推广将 cell6 从已知空改成未知，盘面为
`['FF22?','?...F','2....','.....','.....']`。它同时进入授权线索和 B 列关系：
共同格从 `{11,16}` 变为 `{6,11,16}`，三格仍至多1雷。新增格实际参与上界投影和
余量步骤；不是旋转或添加无关线索。同一新生产候选入口自行找出两例六步证书。

唯一专项：

```bash
node hint-tool/check_pattern.js b5-7172-r5 b5-7172-r5-promoted
```

退出0。`support.find` 两例各调用一次真正的无 options `P.proveHint`，直接返回其
实际 `proof.root`；随后公共 verify。父完成共享接入后的本次专项：
默认原例6步、1118 ms，推广6步、819 ms，均使用上述六步链；
独立候选两例各6步、2 ms。未传 options，也未扩大公共搜索预算。

support 直接对默认返回的证书调用 `P.renderProofHtml` 和 `P.renderProofText`，
核对 HTML 的实际卡号和文本的步骤号均为 `[1,2]`，两者都包含同样的事实标题。
随后以精确输入和真实默认结果调用 `Audit.auditProof`：
两例均 `verified=true`、`classification=verified-simple-candidate`、
`renderedCardCount=2`、`unmet=[]`，Audit 文本与公共文本完全一致。
两卡为「蓝区至多有1颗雷」「A是雷」。

此前独立 View HTML 检查漏掉了公共 Algebra 写出器的 `role/scope` 接口。
父已在共享适配补齐这两个字段；本次 support 覆盖实际公共渲染路径，
若再次缺失字段导致写出器异常，专项会直接失败。首轮新增测试将含色区标签的
HTML 标题直接与纯文本比较而失败；修正为去除标签后，同一专项两例通过。

独立 B 数学定义枚举原例14个、推广19个布局，每个中间命题都成立，
目标均雷、对侧21均空。删除授权线索、降低授权读数后都有目标空的 B 布局；
删除 B 时有符合授权线索的目标空布局。改未授权数字值后原证书仍通过。
原例还核对已下载 normal[B] 真值，推广为合成样例，不宣称下载或 IHS 排名。

公共前序先发表真实 count 和 B exact 差分，再由新模块续接剩余四步，
不重复发表来源；公开重放通过。移除上界、投影或余量的一条真实前提时，
此前步骤仍成立，待测步骤由原公共校验器拒绝。数学接受条件未改。

## View 终态

`View.render(proof, trace)` 返回 `analysis/writer/cards/html/text`，其中 writer 就是
生成两卡的同一个公共 Writer，Algebra 可直接复用；重新生成 HTML/text 与返回值一致。

View 先要求完整 direct root、空 imports/assumptions、无子分支和六个真实原子，
再调用公共 verify，对其完整 trace 做稳定比较。对象键顺序无关，
root 的 target/status/finish/before/assumed/after，以及每步的 reads/refs/已解析前提/
发表事实/前后状态/children 均纳入比较，不接受裸数组或片段。

展示结构另核对：开放线的未知格恰好是 G 与 other，G 恰是上界格组与授权线索的
共同部分，rest 恰好只有目标，source 的已验证余雷为2、共同格上界为1，
步骤依赖确实是 source/line → upper → project → remainder → fill。
线选择器、G、other 全部从证书读取，G/other 可变长；单格用字母，多格用颜色。

终态专项两例各45项完整 View 拒绝检查通过，另有6×6、other两格的同入口候选/
公共重放/Writer展示核对通过，不调用额外默认搜索。未改数学校验器或共享 source。

## 共享接点与当前边界

新模块：

```js
FillRecipes.generate(ctx, snapshot, objective, {
  lineCandidates, // Source 现有纯单步 B 线候选
  stats,          // 可选，仅报告发现工作量
  budgets         // 可选，仅发现预算
})
```

默认发现预算独立列为 seeds=128、combinations=4096、candidates=2，
不是数学组长上限。没有改变公共搜索预算。

父已在 BalanceCountSource 的 Node/浏览器 factory 加载新模块，
并在雷目标的 parity 调用之前接入：

```js
yield* FillRecipes.generate(ctx, snapshot, objective,
  { lineCandidates, budgets: { candidates: 1 } });
```

新模块只依赖 ColorDifference，不依赖 Source，不引入 Source require 循环。
浏览器加载顺序为 ColorDifference → DifferenceFillRecipes → BalanceCountSource。
不需新增 checker 或改 registry/Operators/Search。本轮没有改共享 count-source；
由现有公共入口验得原例与推广都已实际采用六步候选。

HTML 位于 `../14msv-proof-scan-data/b-r5-readable.html`，展示两例默认返回证书的
真实公共 HTML，并附同一证书的公共文本，未以独立 View 输出替代公共渲染。

本轮仅修改 `hint-tool/pattern_cases/b5-7172-r5-support.js` 与本文档，
并刷新外部 HTML。共享适配由父完成，本轮未改共享文件、未 stage/commit。

精确新增写集：

- `hint-tool/proof_balance_difference_fill_recipes.js`
- `hint-tool/proof_balance_difference_fill_view.js`
- `hint-tool/pattern_cases/b5-7172-r5.js`
- `hint-tool/pattern_cases/b5-7172-r5-promoted.js`
- `hint-tool/pattern_cases/b5-7172-r5-support.js`
- 本文档

另输出外部 HTML。未改已有 B、shared、Algebra/audit/UI、冻结扫描或其它 agent 文件，
未 stage/commit。
