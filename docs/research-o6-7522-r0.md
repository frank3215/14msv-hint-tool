# O6-7522 r0：`[O]` 板内雷须沿正交雷路通到边缘，目标为空

最终状态：沿用既有 `bool.outside-neighbor-cover` 校验器，新的朴实视图已接入公共输出。原盘与需两条线索的推广盘都从默认 `P.proveHint` 找到一张卡；标题为“A 为空”。

研究对象是
`/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/569e8302b1a0b296.json`。
关卡为 `[O]6x6-14-7522@r0`，默认目标是 `cell=28`，结论为空。盘面为：

```text
......
3.....
......
....?.
?.3...
....1.
```

严格证据只有线索 `cell=34=1` 与 `[O]`。盘面上的其余数字只提供“该格已经翻开，因此安全”这一事实，没有读取它们的读数；本盘不读取总雷数 `14`。

## 默认证明与基线限制

按默认生产入口 `P.proveHint(input)` 计算，第一且唯一的直接证书是单步
`bool.outside-neighbor-cover`：

```text
bool.outside-neighbor-cover
前提：线索 34=1
结论：cell 28=0
```

`P.verifyProof` 公共重放通过，`assumptions=[]`，没有子分支，`proof.total=null`。读取链只有目标的正交邻格 `cell=22`、`cell=34` 的已知安全状态，以及授权线索 `34` 所给出的未定邻格组。

基线研究记录中的自动审计仍判为失败。原因不是数学或证据越权，而是
`hint-tool/scan_proof_audit.js` 会按算子名前缀 `/^bool\.outside-/` 把这一单步归入
`avoidAttention`，记录为 `attention:bool.outside-neighbor-cover`。本轮范围不改共享审计；这里解决的是“读者能否对着盘面逐步复述”这一展示问题。

## 盘面事实

目标 `28` 位于 `(4,4)`，在板内，不在边界。它的四个正交邻格是：

| 方向 | 格号 | 重放前状态 | 展示名称 |
| --- | --- | --- | --- |
| 上 | 22 | `?`，已知安全 | B |
| 左 | 27 | `.`，未定 | C |
| 右 | 29 | `.`，未定 | D |
| 下 | 34 | 线索 `1`，已知安全 | 线索 ① |

线索 `34=1` 的八个邻格中，尚未翻开的五格是
`{27,28,29,33,35}`，它们恰有 1 颗雷。这五格给成一整块蓝区，包含目标
`A=28`、左邻 `C=27` 和右邻 `D=29`。因此这三格中最多只有一颗雷，
`A` 不能和 `C` 同时为雷，也不能和 `D` 同时为雷。

按 `[O]`，棋盘边缘上的雷本身已经通到边缘，不需要另有相邻雷；板内的一颗雷必须在上、下、左、右四格中至少有一格也是雷，才能沿正交雷路通到棋盘边缘。`A` 在板内，上、下邻格是已知安全格，左、右邻格虽然本身仍可能是雷，却都不能与 `A` 同时为雷。这些邻格没有一格能与 `A` 同时接成雷路，因此 `A` 必为空。

## 通用命题

设棋盘是任意 `N×N` 的 `[O]` 局面，`A` 是一个板内未定格。棋盘边缘上的雷本身已经通到边缘，不需要另有相邻雷；板内的一颗雷必须至少有一颗正交相邻的雷，才能沿正交雷路通到边缘。若 `A` 的每个正交邻格 `x` 都满足下面两项之一：

1. `x` 已经是盘面上的已知安全格；
2. 存在已校验的计数事实，该事实的未定范围同时包含 `A` 与 `x`，并且该事实的读数扣除范围内已知雷后为 1；事实为上界时，这组未定格至多有 1 颗雷，事实为等值时，这组未定格恰有 1 颗雷；

那么 `A` 必为空。

每个计数前提都覆盖 `A` 的至少一个未定正交邻格，使该邻格不能与 `A` 同时为雷；其余正交邻格须为已知安全格。因此四个方向上没有任何一格能与 `A` 同时接成雷路，`A` 作为板内格必为空。未定的正交邻格本身仍可能是雷，只是不能与 `A` 同时为雷。

前提数量可以在 1 到 4 之间变化，每组可以包含一个或多个 `A` 的正交邻格，组的大小、棋盘尺寸和朝向都可变。现有生产原子 `bool.outside-neighbor-cover` 登记这一命题；它接受可变长的前提集合，校验器和搜索都不依赖原盘形状。本视图独立重算时只接受扣除已知雷后 `remainingValue === 1` 的证书；余值为 0 的局面已有 `count.fill` 呈现，本视图不扩展这一范围。

## 失败尝试与定位

先检查能否用已有 `[O]` 原子或组合得到更简单、且不依赖 `outside-*` 的证书。实际运行了以下 6 组实质尝试，均没有找到替代链。

| 尝试 | 实际运行结果 | 为什么不能采用 |
| --- | --- | --- |
| 1. `atomicOnly: true` 的统一入口 | 返回单步 `bool.outside-mine-edge-cut`，结论同样是 `28=0` | 仍属 `bool.outside-*` 高观察负担族；正文改用“雷路到不了”的封边说法，没有比四邻覆盖更直接 |
| 2. 强制 `outside-path-quota` | 返回单步 `bool.outside-path-quota` | 同样命中 `outside-*` 分类，而且需要讲路径占位，读者还要理解路径与余位，比眼前四邻更重 |
| 3. 2×2 与转角族 | `outside-corner-majority`、`outside-split-face`、`outside-placement`、`outside-corner-cover`、`mixed-corner-cover` 全部返回 `null` | 目标周围的四个 2×2 方块都只有一格已知安全角，没有可定值的棋盘格锚点，无法通过“2×2 不雷空交错”单独定下目标 |
| 4. 雷路出口、绕行与剩余出口族 | `outside-quota-exit`、`same-state-fill`、`outside-detour`、`outside-residual-exits`、`side-coverage` 全部返回 `null`；队列只给出 `27 有雷 ⇒ 21 有雷` 等条件中间结论 | 这些原子需要已知雷、路径锚点或两个已定格关系；本盘没有已知雷落在目标一侧，也没有第二出口可闭合，条件结论接不到目标为空 |
| 5. 多轮原子组合 | 统一生成队列首轮产出 14 个候选。排除直接给目标定值的步骤，把所有能通过 `O.inspectOperator` 的中间结论写回状态并重新生成；跑到 60 轮时共提交 56 条非目标结论（`implication.corner-exclusion`、`implication.outside-mine-gate`、`bool.transitive`、`count.outside-safe-cut`、`count.side-coverage`、`source`、`sum`、`source-cover` 等），每轮最多读取 1000 个候选。最后命中 `28=0` 的 59 个候选中，算子仍只有 `outside-neighbor-cover`、`outside-mine-edge-cut`、`outside-path-quota` 三类 | 队列已经生成的条件结论如 `21 有雷 ⇒ 28 为空`、`23 有雷 ⇒ 28 为空` 都没有前提能推出 `21` 或 `23` 有雷，无法与覆盖、余量或蕴含应用接成新的目标链；在本次生成预算内，没有出现新的非 `outside-*` 目标证法 |
| 6. 不加 `[O]` 或去掉线索 34 | 只给线索 `34=1` 时，`P.proveHint` 返回 `ok=false`，原因是“存在反例盘面”；只给 `[O]` 时也返回反例；两者同时保留才返回直接证书 | 纯计数不能决定目标，因为目标可以是该组唯一的一颗雷；没有线索时，`[O]` 也不能把内部的四个方向同时封住。两项前提都实际参与推导 |

上述定位说明：当前缺口不在缺少另一个形状算子，而在 `bool.outside-neighbor-cover` 现有卡面把“目标与同组邻格不能同时为雷”压成一句，读者需要自己拆开。通用算子本身可以保留，改为独立视图逐方向写出即可。

## 新增通用卡与展示约束

新增 `hint-tool/proof_outside_neighbor_cover_view.js`，UMD 全局名
`HintProofOutsideNeighborCoverView`。它只依赖 `proof_core.js`、`outside_rules.js` 和公共 `proof_view.js`，不依赖共享代数视图，也不读取未被证据授权的数字格。

`inspect(proof, entry)` 根据重放前的 `before` 状态独立重算：

- 目标必须在板内，四个正交邻格完整存在；
- 每条前提扣除已知雷后必须只剩 1 颗雷，并且必须覆盖目标的至少一个未定正交邻格；
- 原始线索前提必须与授权读数及当前盘面状态一致；
- 已发表计数前提的 `fact` 必须与其计数命题一致；
- 每个正交邻格要么已知安全，要么被某条前提覆盖；
- 读取记录必须与本地重算一致。

卡片用公共 `View.createProofWriter` 生成，正文为：

```text
第 1 步：绿框 A为空。按 [O] 的「内部雷没有四邻出口」，棋盘边缘上的雷本身已经通到边缘，不需要另有相邻雷；板内的一颗雷必须在上下左右四格中至少有一格也是雷，才能沿正交雷路通到棋盘边缘。 A的上方有B，下方是线索 ①；这两格已知安全，这两个方向没有雷。 由线索 ①，蓝区恰有 1 颗雷。A与左侧C、右侧D都在蓝区里，所以A不能和C同时为雷，也不能和D同时为雷。 A的上、下方向是已知安全格，左、右方向上的格不能与A同时为雷。未定的邻格本身仍可能是雷，但这些邻格没有一格能与A同时接成雷路。因此绿框 A为空。
```

目标固定获得字母 `A`；其余单格按方向获得 `B、C、D`，线索使用编号 `①`，计数格组用公共 writer 染色。标题直接写结论「绿框 A为空」。正文只说雷、空、已知安全、正交邻格和同组关系，不使用“名额”“容量”“份额”或“配额”，也不出现枚举、搜索、假设、反证或分类措辞。

## 关键条件变化推广

推广盘是：

```text
.....
.1?1.
.....
..?..
.....
```

目标是 `cell=12`，上、下邻格 `7、17` 为已知安全的 `?`，证据是线索 `6=1`、线索 `8=1` 和 `[O]`。这一推广把原盘的一个格组改成两条独立计数前提：

- 线索 ① 的未定邻格 `{0,1,2,5,10,11,12}` 同时包含目标 `12` 与左邻 `11`；
- 线索 ② 的未定邻格 `{2,3,4,9,12,13,14}` 同时包含目标 `12` 与右邻 `13`；
- 两条线索交叠成橙区，各自独有部分分别染色，目标 `A` 位于橙区，左邻、右邻各由一条线索挡住。

生产入口 `P.proveHint` 在同一棋盘上自行找到单步
`bool.outside-neighbor-cover`，两条线索都出现在证书前提中。撤去线索 ① 时，可以用雷 `{0,5,10,11,12}`，目标与左邻同时为雷并沿 `11→10→5→0` 接出板边；撤去线索 ② 时，可以用雷 `{12,13,14,19,24}`，目标与右邻同时为雷并沿 `13→14→19→24` 接出板边。因此任何一条线索单独留下都不足以排除目标为雷，实际运行同一生产入口时也都返回“存在反例盘面”。两条线索缺一不可，变化的条件确实参与了推导。

新视图在这个推广盘上输出同一张单卡，目标仍为 `A`，两个未知正交邻分别获得单格字母，线索 ①、② 都有编号，三个染色区覆盖两组与交集，标题仍直接写「绿框 A为空」。

## 前提拒绝

- 原盘把唯一线索读数从 `1` 改成 `2` 后，剩余组允许目标与邻格同时为雷，原 `bool.outside-neighbor-cover` 步骤被 `O.inspectOperator` 拒绝。
- 推广盘把线索 ② 的读数从 `1` 改成 `2` 后，同一生产算子被拒绝。
- `o6-7522-r0-support.js` 还在公共重放条目上移除 `[O]`、逐条移除前提、把某条前提的余雷数从 1 改成 2，新视图的独立重算分别以缺 `[O]`、未覆盖方向、余雷数不符拒绝，不会把缺前提的证书画成合法卡。

## 父代理接入钩子

本轮只新增独占文件，没有修改共享文件。父代理接入默认网页与文本渲染时：

1. 在 `hint-tool/proof_algebra_view.js` 的 Node 工厂依赖中加入
   `require('./proof_outside_neighbor_cover_view.js')`，把返回值命名为
   `OutsideNeighborCoverView`；浏览器工厂同步加入
   `root.HintProofOutsideNeighborCoverView` 及参数。
2. 在 `checkedTreeCards` 原来的图卡分派处（当前在
   `hint-tool/proof_algebra_view.js:1016` 至 `1018` 一带）先调用：

```js
const outsideCover = colorEntry && OutsideNeighborCoverView?.handles(colorEntry.step.op)
  ? OutsideNeighborCoverView.card(proof, colorEntry, {
      number: descriptor.number,
      writer,
      reference: ref => reference(ref, descriptor),
    })
  : null;
const card = outsideCover?.card || domino?.card || snake?.card || prefix?.card ||
  eye?.card || wall2?.card || cross?.card || finish?.card || color?.card ||
  writer.card(/* 原有默认卡 */);
```

3. 浏览器页面在 `proof_view.js`、`outside_rules.js`、`proof_core.js` 之后、
   `proof_algebra_view.js` 之前加载
   `proof_outside_neighbor_cover_view.js`，并把它加入页面脚本就绪列表。

接入后 `P.renderProofHtml` 与 `P.renderProofText` 会直接显示这张卡；当前独占验收通过 `CoverView.render` 与生产公共 writer 生成同源 HTML/文本，父代理无需改动算子、校验器、搜索或 Wiki。

## 新增文件与验收

- `hint-tool/proof_outside_neighbor_cover_view.js`
- `hint-tool/pattern_cases/o6-7522-r0.js`
- `hint-tool/pattern_cases/o6-7522-r0-promoted.js`
- `hint-tool/pattern_cases/o6-7522-r0-support.js`
- `docs/research-o6-7522-r0.md`

一条验收命令：

```bash
node hint-tool/check_pattern.js o6-7522-r0 o6-7522-r0-promoted
```

两个样例都由同一个默认生产入口 `P.proveHint` 自行找到单步
`bool.outside-neighbor-cover`，经公共 `P.verifyProof` 重放，再用独占视图检查可读卡面；两个 `reject` 分别验证改大线索读数后，扣除已知雷的余值不再为 1 时公共算子拒绝。验收输出为：

```text
PASS o6-7522-r0 · bool.outside-neighbor-cover；关键前提移除后拒绝 bool.outside-neighbor-cover
PASS o6-7522-r0-promoted · bool.outside-neighbor-cover；关键前提移除后拒绝 bool.outside-neighbor-cover
```
