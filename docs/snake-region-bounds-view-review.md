# [S] 两片雷数完整链 View 交付

本轮只新增以下四个文件：

- `hint-tool/proof_connected_region_bounds_view.js`
- `hint-tool/pattern_cases/snake-region-bounds-view-support.js`
- `docs/snake-region-bounds-wiki-fragment.html`
- 本说明。

旧 S 小片区 View 已由父代理审查并提交 `6e7e62c`，本轮未编辑旧文件。
未修改数学算子、RegionBounds 配方、公共 Algebra、页面、Wiki 或模块登记，
未使用浏览器、替换 registry、monkeypatch 或枚举，未提交。

## 真实输入与完整证明

专项从无 options 的 `Prover.proveHint(input)` 搜索两个真实输入，再用公共
`Certificate.verifyProof(proof)` 重放。存在 DATA 文件时，专项同时逐字段
核对输入与 `s-region-bounds-current-production.json` 中保存的输入，
并核对生产 `root` 与保存的真实 `root` 一致；未手填证明或挑选组合。

- 原盘 `normal:S:5x5/[S]5x5-10-12508@r9`：N=5，目标 cell=9 是雷，
  rows 为 `??1.. / ??1.. / 11?3. / ..... / .....`。
- 真推广：N=11，目标 cell=16 是雷，两个 2×6 未知片由唯一四邻跨边连接。
  每片各有三个互不相交的 2×2；任何一个块缺失都会使该片仍可放下十雷。
  三块是这份推广的实际证明条件，不是生产 View 的匹配数量上限。

两例 evidence 都严格为 `[snake, total=10]`，未授权数字线索。
搜索输入保持不变，生成 proof 的 clues 为空、total=10、snake=true，
未启用其他规则或数字读法。原盘的数字格只作为盘面已知安全格参与几何。

## 实际图卡与原子归属

| 案例 | 原子步骤 | 实际图卡 | 每卡 recordIndices |
| --- | --- | --- | --- |
| 原盘 | 10 | **4** | `[0,1,2]`、`[3,4,5]`、`[6,7]`、`[8,9]` |
| N=11 真推广 | 13 | **5** | `[0,1,2,3]`、`[4,5]`、`[6,7,8]`、`[9,10]`、`[11,12]` |

原盘卡序：

1. 读取授权总雷数；下方两个色块各至少留一个空格。每个 2×2 全是雷会
   围成小闭环，不能属于 [S] 的蛇，因此每块至多三雷。
2. 下方十一格中至少两个空，至多九雷，放不下全部十雷；上方四格至少一雷。
   同卡覆盖剩余三格的普通位置上界、sum 与 remainder。
3. 上方只有四格，放不下全部十雷；下方至少六雷。
   同卡覆盖普通位置上界与 remainder。
4. 两片都有雷，只有 A–B 一条四邻跨边；连接必须经过目标 A，因此 A是雷。
   separator 与 fill 合卡，保留两个原子步骤的归属。

推广卡序：

1. 下片三个 2×2 各至少一个空。
2. 下片十二格至少三个空，至多九雷，所以上片至少一雷。
3. 上片三个 2×2 各至少一个空。
4. 上片同样放不下十雷，所以下片至少一雷。
5. 两片之间唯一四邻跨边经过 A，因此 A是雷。

分组依据实际完整 trace 中的连续块来源、上界依赖树、两条 remainder
与最后 separator/fill。未按关卡、绝对坐标、两块或三块数量匹配答案；
块数量和不相交上界集合可以变化，不以原子数限制卡数。

图卡由公共 `ProofView.createProofWriter` 生成。单格由公共字母标记，
目标保留 A，格组使用公共组色；颜色名称以各张卡的实际配图为准。
授权总数写明来源，未把棋盘上的其他数字变成线索前提。
正文采用“每块至少留一个空”“这一片放不下全部雷”说明关系，
没有长扣减算式或“名额／容量”等抽象表述。

## 完整证书、必要性与严格时序

所有公开 View 入口 `render / inspect / analyze / inspectTrace / html / text`
都由 View 自行调用 `Certificate.verifyProof(proof)`。公共重放未通过就拒绝；
随后逐字段比较 supplied trace 与完整公共 trace：

- 保留字段是否存在、数组次序、空槽和额外字段；
- 核对根 imports、assumptions、finish、before、assumed、after；
- 核对每步 scope、index、step、facts、refs、reads、premises、
  before、after 和其余公共记录字段；
- 不允许末步或根 after 被后置补空、补雷。

公开 `Certificate.directGoalSteps` 必须返回原 trace 的全部原子索引。
一个合法但未进入目标推导的额外 source 也会被 View 拒绝，绝不先过滤后渲染。
每个原子 record 都出现在 items 的 records 中，每个步骤在卡片
recordIndices 中按原顺序出现恰一次。未支持的算子、来源、分支、
导入、假设、额外步骤和不完整收尾都不能被吞掉。

每卡 before 对齐首个覆盖步骤的 before，after 对齐最后覆盖步骤的 after。
所有计数中间事实保持重放的未知状态；只在最后 fill 后把 A画成雷。
专项还逐卡解析公开 HTML 的整盘状态，比较所有格子而非只比较目标。
separator 的两片几何另外按四邻重建，核对唯一跨边确实经过目标；
几何重建没有给目标预设雷空值。

## 本轮适用范围

已校验的 [S]、授权总数、v2 根作用域直接证明；目标为雷，
无已授权数字线索与其他数字读法。支持的完整步骤为：

`count.source / count.snake-block-max3 / count.sum / count.remainder /
count.conn-separator / count.fill`。

source 只解释授权 total 或实际未知格的普通位置上界。source 的数学读法
先由公共 Certificate 校验，View 仍保留自身的 reader guard；本轮没有扩展
特殊数字来源。2×2 卡解释四个当前未知格；sum 必须组合互不相交的已证上界，
两条 remainder 都必须从同一个授权全盘计数和互补范围上界直接得到正下界。
两片需对应完整非安全格图上的唯一四邻跨边，末尾 separator/fill 只确定目标。

这一展示没有新数学原子、没有使用后台枚举，也没有改变原块计数或组合数学。
[S] 的连通和分隔使用四邻；普通数字线索的计数仍由公共数学模块保留八邻。

## Wiki 片段与父接线

`snake-region-bounds-wiki-fragment.html` 自带可见目录及原生 HTML 小棋盘：

- `s-block-three`：明确 [S] 的路径规则；用未知 2×2 与禁止的四雷闭环
  对照，解释每颗雷已有两个共边雷邻、没有端点，向外连接会分叉。
- `s-disjoint-region-bounds`：三个不相交方块各至少一个空，十二格至多九雷；
  解释任意多个不相交块及未覆盖格的一般上界，不限定数量或朝向。
- `s-four-neighbor-separator`：四行十一列小图能逐格核对唯一 A–B 共边；
  两片各放不下全盘十雷，因而都含雷，连接必须经过 A。

文字只说明规则、现象与证明，不是操作指南，不混用 [C] 八邻连通。
父插入 Wiki 时合并/替换已有 `s-block-three`，不要重复同名锚点。

模块导出 `HintProofConnectedRegionBoundsView`，CommonJS/UMD 均通过专项。
父接入公共 Algebra 时，可直接调用
`ConnectedRegionBoundsView.render(proof, checked.trace)` 并采用返回的
writer/cards；图卡已经有 scope、role、before、recordIndices，
无需另写结论或再次裁剪 trace。`handles` 对应 `count.conn-separator`，
`render` 只接含 snake-block 的完整链，其他 separator 证明不被此 View 接管。
页面需在该 View 前加载 Core、公共 Writer、Certificate 与 SnakeBlockCount。
本轮没有触碰这些共享接线文件。

## 一条命令验收

```bash
node hint-tool/check_pattern.js snake-region-bounds-view-support
```

同一次命令核对两个真实生产入口、10/13 步、4/5 卡、完整 records 映射、
上下界分别 `[1,6]` 与 `[1,1]`、推广每侧三块进入上界、
严格 supplied trace 拒绝、合法未用 source 拒绝、公开 View HTML/text、
每卡整盘时序以及 UMD 和 Wiki 锚点。

本轮公共 `Prover.renderProofText/Html` 尚未接入这个新 View，
两例均返回 `尚未支持的计数图卡：count.snake-block-max3`。
专项将它单独打印为 **PENDING parent shared Algebra/module/page wiring**，
没有把此状态记成 public Prover 通过。父完成接线后，同一命令自动转为
核对公共 Prover 的实际卡数、标题与每卡整盘 after，输出接线 PASS。
