# [X] 互不重叠未知组完整图卡审核

本视图的独立文件集合是：

- `hint-tool/proof_cross_disjoint_groups_view.js`
- `hint-tool/pattern_cases/x-disjoint-groups-original.js`
- `hint-tool/pattern_cases/x-disjoint-groups-promoted.js`
- `hint-tool/pattern_cases/x-disjoint-groups-support.js`
- `docs/x-disjoint-groups-view-review.md`

严格原值加固只修改了其中的 `proof_cross_disjoint_groups_view.js`、`x-disjoint-groups-support.js` 和本文；`x-disjoint-groups-original.js`、`x-disjoint-groups-promoted.js` 未改。随后用 `git archive a19915a` 建立隔离快照 `/home/cgf/文档/GitHub/14msv-hint-tool-x-disjoint-snapshot`，当时只在该快照内改动 `proof_render.js`、`scan_proof_audit.js`、`index.html`、`index-friendly.html` 四个共享接线文件。父层现已把原四文件接线补丁接入主工作树 Render/Audit/pages（渲染器版本 27，保留 P/S 接线）；本轮的显示修订只改 View、support、review 和隔离快照，不再改任何主工作树共享文件。`proof_algebra_view.js` 在快照中仍与 `a19915a` 逐字节相同，`docs/wiki-x-repair-fragment.html` 保持稳定。本文没有浏览器截图结论，不声称视觉已通过。

## 一、实际生产证书与证明链

父层保存的真实 no-options 输入为 6×6 盘，三条授权 `[X]` 线索在格 `0, 5, 30`，读数都是 2，授权总雷数为 6，目标格 `14` 判空。实际调用默认 `P.proveHint`（不传 options）得到：

- `proof.version === 1`
- `proof.mode === 'direct'`
- `proof.cross === true`，`reach === 2`
- `proof.root.assume === null`，`proof.root.direct === true`
- `proof.root.steps` 恰好一项，`kind === 'derive'`，`rule.type === 'x-network'`
- 该项 `conclusions` 只有 `{cell: 14, val: 0}`

公共 `Certificate.verifyProof` 返回 `ok: true`，完整 trace 也是一层：`scope: 'root'`、`version: 1`、`status: 'proved'`、`imports: []`、`assumptions: []`、`finish.type: 'goal'`；唯一 trace 步骤的 `provider` 是 `legacy-rules`，`variant` 是 `x-network`，`trust` 是 `legacy`，`children: []`。因此当前实际证书链是：

**v1 direct → 单步 `derive / x-network`**

它不是 v2 的 `x.count-source → count.fill` 链，也不会进入 `proof_algebra_view.js` 的 v2 统一图卡分支。默认生产证明的 `root` 与外置父层数据 `../14msv-proof-scan-data/wiki-x-quota-parent-math.json` 的 `result.proof.root` 逐字段相等。

推广盘调用同一个默认入口也无 options 返回 `ok: true`，`method: '十字线组计数推导'`，证书仍是 v1 direct 加单步 `derive / x-network`。因此不存在“原例靠近回退、推广另走一套”的情况。

## 二、这个 View 独立重算的数学事实

图卡表达的是一个逐组可数的直接命题。设有若干条授权 `[X]` 线索。对第 `i` 条线索：

1. 用 `Engine.crossRegion(N, cell, reach)` 重算实际十字线，包含中心、四个方向到第 `reach` 格，贴边裁短。
2. 去掉中心安全格、盘面已知安全格和这条线上已知雷，只看剩下的未定格。这个集合必须非空，且恰好是第 `i` 组 `G_i`。
3. 设线上已知雷为 `f_i`，读数为 `v_i`，则该组恰有 `r_i = v_i - f_i` 颗雷。必须满足 `0 ≤ r_i ≤ |G_i|`。
4. 各组 `G_i` 的未定格必须两两不重叠。两个十字线即使共享已有旗或已知安全格，只要剩余未知组不相交，分别计数仍成立；任一未定格重叠就拒绝。
5. 统计全盘已知雷 `K`，获准总雷数记为 `T`，全盘所有未定格还差 `T - K` 颗雷。必须满足 `Σ r_i = T - K`。
6. 于是各组的雷数已经用完全盘还差的全部雷，`G_i` 并集之外的每个未定格都为空。

这就是 `proof_cross_disjoint_groups_view.js:290-420` 的 `analyze`。核心重算在 `:333` 的 `Engine.crossRegion`，逐组边界与重叠检查在 `:339-351`，全盘余量等式在 `:373-379`。它不读取 `rule.groups` 来构组，不读取 `rule.pins` 来猜哪个组定格，也不调用 `Cross.buildModel`、可行解枚举或任何 `allModels` 结论。`rule.groups`、`rule.fixed`、`rule.pins` 和 `step.conclusions` 都必须与独立重算后的证书重放一致；`rule.fixed` 另与逐线数出的已知雷数核对，证书结论必须恰好等于“需要 0 的组全空、需要满组的组全雷、组外全部为空”的并集。

这里还检查了授权边界。`proof.clues` 必须全部是盘面中真实存在的 `[X]` 线索；`x-network` 实际引用的线索必须与这组授权线索一一对应、读数相符、无重复，且每条都参加本证明。不能漏进授权外数字，也不能把一条未参与的授权线索偷偷略去后仍声称“每条授权线索各自确定了一组”。`proof.total` 必须是有效整数，并与 `rule.total` 一致，且与盘面已知雷及未定格总数相容。View 只拿到证书，不能反查父层原始 `input.evidence`；授权总雷数的来源仍由父层只把获准使用的 `proof.total` 编入证书来保证。

结论中只允许这三个直接推论：需要 0 颗的组全空、需要满组的组全雷、组外所有未定格为空。`sameConclusions`（`:278-288`）按完整对象原值做无序多重集比较，不先丢掉附加字段再只比 `cell`、`val`。若 `step.conclusions` 另有本定理解释不了的格、取值或字段，View 拒绝；若重放终点与这些结论不符，也拒绝。这里没有反证、没有分支、没有让读者做连续加减，也没有操作建议。

## 三、原例与真正改变条件的推广

### 1. 原例 6×6

`x-disjoint-groups-original` 重算结果为：

| 线索格 | 读数 | 十字线中已知雷 | 去掉已知格后的未知组 | 组大小 | 该组需雷 |
| ---: | ---: | --- | --- | ---: | ---: |
| `0` | 2 | `[1]` | `[2, 6, 12]` | 3 | 1 |
| `5` | 2 | `[4]` | `[3, 11, 17]` | 3 | 1 |
| `30` | 2 | `[31]` | `[18, 24, 32]` | 3 | 1 |

三组互不重叠。盘上已知雷共 3 颗，总雷数 6，还差 3 颗；三组需要 `1、1、1`，正好用完。组外唯一的未定格是格 `14`，所以它为空。默认证书实际只钉出目标格 `14`，View 生成两张卡：

- 第 1 张结论标题：`蓝区恰有 1 颗雷、橙区恰有 1 颗雷、紫区恰有 1 颗雷`。三条线索分别对应蓝、橙、紫三个多格区，每格只用颜色区表示，不逐格加字母。
- 第 2 张结论标题：`A为空`。目标格是唯一单格字母 `A`，图中把格 `14` 标成推出为空；三组沿用前一张卡的颜色。正文逐组列出“线索 ①的蓝区 ⚑”“线索 ②的橙区 ⚑”“线索 ③的紫区 ⚑”，每个 `⚑` 只表示该组要放一颗雷，不表示雷位；三面小旗与全盘还差的三颗雷对应，并链接到 `x-quota-fill`。

### 2. 推广 9×9：组数、组大小、读数和旗数同时改变

`x-disjoint-groups-promoted` 不是旋转原图或加无关线索。它从 3 组改成 4 组，组大小为 `3/2/4/3`，读数变为 `2/3/3/4`，每条线上已知雷数变为 `1/2/0/1`：

| 线索格 | 读数 | 十字线中已知雷 | 去掉已知格后的未知组 | 组大小 | 该组需雷 |
| ---: | ---: | --- | --- | ---: | ---: |
| `0` | 2 | `[1]` | `[2, 9, 18]` | 3 | 1 |
| `8` | 3 | `[6, 7]` | `[17, 26]` | 2 | 1 |
| `72` | 3 | `[]` | `[54, 63, 73, 74]` | 4 | 3 |
| `80` | 4 | `[79]` | `[62, 71, 78]` | 3 | 3 |

盘上已知雷共 4 颗，总雷数 12，还差 8 颗；四组需要 `1、1、3、3`，合计也是 8。组外唯一未定格是格 `40`。第 4 组需要满组 3 颗，因此默认公共证书还直接钉出 `[62, 71, 78]` 全为雷；这与 View 的独立结论一致。第 1 张卡标题实际为：

`蓝区恰有 1 颗雷、橙区恰有 1 颗雷、紫区恰有 3 颗雷、青区全为雷`

第 2 张仍为 `A为空`，并逐组画出 `⚑`、`⚑`、`⚑ ⚑ ⚑`、`⚑ ⚑ ⚑` 八面小旗。读者可以眼数小旗总数与还差的八颗雷对应，不需要把“合起来正好用完”中的加法藏起来。两卡的颜色区一致，四条线索都有徽标，没有坐标、算式、名额或联立字样。

在原例和推广盘之外，支持脚本还实际验证了这些改变条件的边界：

- 撤去推广盘四条线索中的任意一条，默认 `P.proveHint` 都不再出证。两个 fixture 的正例都由同一个生产 `find` 生成；公共 `check_pattern` 的 `reject` 再调用 `O.inspectOperator`，验证撤去关键线索后证书里的 `x-network` 步被拒绝。
- 撤去总雷数，或把总雷数从 12 改成 11 或 13，默认入口都不出目标为空证明；把第一条读数从 2 改成 1 并同步改盘面数字后，也不再出证。总雷数或读数参与了原推导，不是可从其它数字线索暗补的量。
- 构造了 9 条独立线索、9 个大小为 2 的组、总雷数 9 的 15×15 盘，默认入口仍生成单步 `x-network`。显示预算固定为每张计数卡 4 组，所以数学组数没有上限，而九组实际分成 `4 + 4 + 1` 三张计数卡，再加一张最终卡，共 `ceil(9/4) + 1 = 4` 张卡。最终卡按“第 1 张卡·线索 ①的组”到“第 3 张卡·线索 ⑨的组”引用九组，不重画重复颜色，并画出九面小旗。
- 另一个 6×6 公共有效证书包含一个单格组、一个两格满雷组和两个组外未定格，检查任意组大小和多个组外格的染色。另加一个仅呈现用的 6×6 盘：只把原例第 3 行原本已知安全的一格改成未知格，组仍为原三组，组外变成 `[14, 15]`。这个盘完全调用默认 `P.proveHint`，不手填证书；默认输出仍是单步 v1 `x-network`，公共证书结论恰为格 `14`、`15` 都为空，严格 View 和全部入口一致通过。

## 四、严格完整 trace 与拒绝范围

`fullPublicTrace` 位于 `proof_cross_disjoint_groups_view.js:240-271`。`analyze`、`verify`、`inspect`、`render`、`html`、`text` 每个实质入口都先走它，自行调用 `Certificate.verifyProof`，不接受调用者只给 `trace.steps`、省略字段或自行补出的结论。缺失 trace 时这些入口全部拒绝，没有回退到只读步骤或 legacy 文案。

本轮移除了把对象压成 JSON 文本的 `canonical` / `stable` 比较。现在的严格比较在 `:48-173`：

- `sameOwnFields`（`:56-72`）递归使用 `Reflect.ownKeys`，逐个比较自有键是否存在、`enumerable`、`configurable`、数据或访问器种类、`writable`，以及数据值或 `get` / `set`；`same`（`:74-104`）先区分数组、typed array、普通对象及原型，不会再把 `Date`、`Map` 归一成 `{}`，也不会把 typed array 当成普通数组。
- `plainObject`（`:51-54`）只接受原型为 `Object.prototype` 或 `null` 的非数组、非视图对象。`Date`、`Map`、`Set`、typed array、`DataView` 等不会被当作普通对象。
- `standardArray` 加 `assertStrictPayload`（`:106-157`）检查原证书、调用者 trace 和公共 trace 的整个递归结构：数组必须是普通、稠密数组，不能有洞、`extra`、值为 `undefined` 的附加字段、symbol 字段、不可枚举字段、访问器或被改写的下标描述符；普通对象不能带 symbol、不可枚举、访问器或不可写字段；也拒绝循环引用。`exactClone`（`:159-169`）再用 `structuredClone` 后以 `same(value, cloned)` 核对原值与复制值一致。

`fullPublicTrace` 保留调用者的原 `proof`，先用 `exactClone` 得到原值完全相同的副本，再把该副本的克隆交给 `Certificate.verifyProof`（`:243-250`）。公共校验器从不直接接收调用者对象。调用者交入的 trace 与公共校验器刚生成的完整 trace 必须由 `same(supplied, trace)` 原值相等；唯一 trace 步骤中的 `step` 又与调用者原 `proof.root.steps[0]` 由 `same` 比较（`:260-264`）。`rule.fixed` 与重算结果的比较也改为 `same`（`:364-365`）。图卡自检中状态、线索列表和覆盖索引的旧规范化比较同样全部换成严格比较（`:569-653`）。

支持脚本同时覆盖字段增删改和步骤数变化，并明确拒绝以下结构与原值差异：

- trace 携带 `imports`、`assumptions`、子分支或非 `goal` 终点；`proof.root` 或证明顶层夹带导入、假设、反设字段。
- 根步骤超过一条；步骤数组不是目标结论的全部祖先；唯一 trace 步骤与唯一根步骤不一一对应。支持脚本实际用 `Cross.networkStep` 构造了一个**公共 `Certificate.verifyProof` 通过的两步 `x-network` 证书**，View 仍以“只解释恰好一条”拒绝，避免只画其中一步而吞掉另一步。
- 伪造 `rule.groups`、`rule.fixed`、`rule.pins`、线索读数、总雷数，或给 `step.conclusions` 增加无法由“组内确定、组外全空”解释的格。
- 各授权线索去掉已知旗与已知安全格后的未知组相互重叠。支持脚本用已撤下星簇条目的 9×9 盘复现了这一点：它的旧 `x-network` 证书仍能通过公共 `Certificate.verifyProof`，但线索 `12` 与 `28` 的未知组有交集，View 明确拒绝。机器可行域端点证书通过，不能代替这里的逐组数学前提。
- trace 或证明的数组带任意自有附加字段（含值为 `undefined`、symbol、不可枚举字段）、数组有洞、下标描述符被改成不可枚举或不可写；普通对象带 symbol、不可枚举、访问器或不可写字段；预期为数组的位置换成 typed array，预期为普通对象的位置换成 `Date`、`Map`、typed array 等原型不符的对象。

支持脚本在 `x-disjoint-groups-support.js:486-592` 补了 **13 个 trace 严格原值拒绝例**和 **12 个证明严格原值拒绝例**。每一例都先由 `expectPublicValidButViewReject`（`:203-209`）确认构造后的证书仍能通过公共 `Certificate.verifyProof`，再要求 View 的六个入口全部拒绝；所以这些不是“公共校验本来就会失败”的重复测试。`assertEveryEntryVerifies`（`:156-185`）还通过替换公共校验入口确认 View 每次交给 `Certificate.verifyProof` 的都不是调用者对象，并在六个入口跑完后核对调用者原证明和原 trace 没有变化。

### 已有 `x-network` 证书能否严格生成完整人类卡

不能一概而论，也不能只靠 legacy 文案改写成“新图卡”。现有公共 `x-network` 校验器（`hint-tool/cross_proof.js:748-817`）按共享掩码分组，并在可行解集合里检查钉定端点；它允许共享未知组、多个线索连成的网络以及多步分卡。旧叙述位于 `hint-tool/cross_proof.js:1021-1128`，`hint-tool/proof_render.js:3043-3050` 仍直接调用它，文案本身就含“名额、容量、联立、可行域”等词，不能算作满足要求的完整人类卡。

本 View 能严格完整呈现的，是“已授权的全部线索各自去掉已知格后恰剩一个非空未知组，各未知组两两不重叠，各组需雷之和正好等于全盘剩余雷数，目标在组外”的单步 v1 `x-network` 证书。原 6×6、推广 9×9、九组盘、单格组边界和默认多组外格呈现盘都满足这一条件，生成的人类卡不依赖 legacy 文案。重叠星簇的旧证书、共享掩码或多步的通用 `x-network` 证书不满足本定理，本 View 拒绝而不是硬画；它们当前仍不能宣称已迁移为严格人类卡。

## 五、Writer 图卡与共享接入点

图卡全部由公共 `View.createProofWriter` 生成。普通情形是两张：第一张逐组写清“去掉已知格后只剩这一组，所以该组恰有几颗雷”，并把需要 0 或满组的组直接标成推出空/雷；最后一张先列各组要放的雷，再用全盘总雷数推出组外每个未定格为空。每张卡都用 `api.clue` 标出线索徽标；多格组用颜色区，单格组才使用单格字母，目标格始终保留唯一字母 `A`。

计数卡的显示预算独立设为 `GROUPS_PER_CARD = 4`，比 Writer 的八色上限更紧，避免多条来源和颜色挤在一张图里；这只是分页预算，数学上仍接受任意多组。九组 15×15 实际得到 `[4, 4, 1]` 三张计数卡加一张最终卡，共 4 张；常规 3 组、4 组仍是两张。每页的颜色和结论在各自卡面重算，不用多于 4 种颜色。

最终卡把全部组的所需雷数画成可逐行核对的数量表：单页时每行写“线索 ①的蓝区”加对应面数的 `⚑`；多页时改写成“第 1 张卡·线索 ①的组”，用实际源卡号加线索号引用，不再用会跨页重复的颜色名。每个 `⚑` 只表示这一组要放一颗雷，不表示雷的位置；需要 0 颗的组写“无”。标准 `[X]` 十字线在每个方向上最多两格，去掉中心后一组最多 8 格，因此单组最多画 8 面小旗。正文同时写出所有未定格还差的雷数，并说明小旗总数与还差雷数相同；因此读者直接数小旗即可复核，不依赖隐藏的加总。最后一条链接调用 `api.wiki('x-quota-fill', '各组的雷已够全盘所需，组外格为空')`。

组外若只有一格，标题仍是 `A为空`。若组外有多个未知格，最终卡调用 `api.group(info.outside)` 给这些格染成同一个新区，标题写成“青区全为空”这种区名加“全为空”的形式，正文写明 `A` 在该区内。`reservedFromCountCards` 从已生成的计数卡 `opts.regionColors` 提取 `{cells, color}`，作为 `reserved` 传给最终卡，所以即使最终卡先注册新的组外区，前面同格组的颜色也不会被顶走。多页最终卡只重述源卡号与线索号，不重画前面各组颜色。

`assertCards` 逐卡检查起止状态、线索徽标覆盖、每页颜色唯一性、多格组无逐格字母、单页跨卡颜色一致、最终数量表逐组列出且 `⚑` 总数对应全盘还差雷数、多组外区统一染色和目标 `A`，并静态拒绝坐标、算式符号、假设/反证/分类/枚举/名额/容量/联立等读者无法直接复述的词。

### 共享接入与父层接线

当前实际证书是 v1 direct，所以接入点放在 `hint-tool/proof_render.js` 的 `renderProofHtml` 与 `renderProofText` v1 分支中：位于已有单步 View 之后、`TripleFillGroupsView` 与通用 legacy 文本分支之前。两个公开入口共用一个窄包装：

```js
function readableCrossDisjointGroups(proof) {
  if (proof?.version !== 1 || proof.mode !== 'direct' || proof.cross !== true) return null;
  try {
    const checked = Certificate.verifyProof(proof);
    if (!checked.ok) return null;
    return CrossDisjointGroupsView?.render(proof, checked.trace) || null;
  } catch (_) {
    return null;
  }
}
```

在 HTML 与文本入口分别于通用 legacy 文本之前调用：

```js
const disjointGroups = readableCrossDisjointGroups(proof);
if (disjointGroups) return disjointGroups.html; // 文本入口返回 disjointGroups.text
```

包装只负责取得完整公共 trace 并调用 View；View 自己还会重新运行 `Certificate.verifyProof` 并核对完整 trace。不满足条件的 `x-network` 返回 `null`，继续现有路径，不会静默降级成只画一部分。快照中的共享接线把新脚本加入 `proof_render.js` 的 CommonJS/UMD 依赖，以及 `index.html`、`index-friendly.html` 的加载顺序：`proof_certificate.js?v=51` 之后、`proof_cross_disjoint_groups_view.js?v=1`，再加载 `proof_render.js?v=107`；页面就绪检查也核对了全局 `HintProofCrossDisjointGroupsView.render`。`proof_render.js` 的资源版本相应从 `106` 升到 `107`，`proof_algebra_view.js` 的资源版本和文件内容均未改。`proof_algebra_view.js` 不是当前证书入口，因为 v1 单步证书不会进入它的 v2 统一分支。父层已把这组四文件接线接入主工作树，本任务后续只更新 View、support 与本文，不重复应用接线。

`scan_proof_audit.js` 把 `CARD_METRIC_RENDERER_VERSION` 从 `26` 升到 `27`，但 `x-network` 仍留在 `HIDDEN_ENUMERATION_OPERATORS`，没有进入 `SIMPLE_OPERATORS`，因此不存在按规则名给整个 `x-network` 豁免的路径。只有当证明确认为 v1 direct 单步、trace 也恰好一步且名为 `x-network`，并由 `CrossDisjointGroupsView.render(proof, trace)` 完整成功，返回的卡片数等于分页数加一、`analysis.proof === proof`、唯一 item 指向步 0、每张卡的 `recordIndices` 都覆盖步 0 时，审计才把该步加入 `readableRecords`，标为 `checked-readable-relation:x-network`。带隐藏附加字段的证明、未知组重叠的证明、多步或只画出一部分的旧 `x-network` 都不会获得这个例外，且仍保留 `hidden-enumeration:x-network`。

## 六、实际验证与尚未完成的浏览器可视审核

在隔离快照中运行并以退出码 0 通过：

```text
node --check hint-tool/proof_cross_disjoint_groups_view.js
node --check hint-tool/proof_render.js
node --check hint-tool/scan_proof_audit.js
node --check hint-tool/pattern_cases/x-disjoint-groups-support.js
node hint-tool/check_pattern.js x-disjoint-groups-original x-disjoint-groups-promoted
node hint-tool/pattern_cases/x-disjoint-groups-support.js
node /home/cgf/文档/GitHub/14msv-proof-scan-data/verify-x-disjoint-parent-public.cjs
```

`check_pattern` 对原例和推广都使用同一个 `Support.find → 默认 P.proveHint` 生产入口，公共重放均只得到 `x-network`，关键线索移除后均被拒绝。支持脚本还核对了父层 JSON、六个 View 入口各自调用公共校验且不直接交出原证书、调用前后原证明和原 trace 未被修改、两盘的全部组重算、删线索/改读数/改总雷数的负例、每卡 4 组的分页、九组 `4 + 4 + 1` 页、最终数量表的逐组行与小旗数、`x-quota-fill` 链接、单格组边界、多组外区染色及颜色保留、默认 multioutside 呈现盘、完整 trace 的增删改、公共有效两步证书拒绝、公共有效重叠组证书拒绝，以及上述 25 个公共纯值校验仍通过但严格原值比较必须拒绝的构造。

公共入口验收脚本只把四个公开案例写入最终 HTML/JSON：原例、推广例、九组盘和默认 multioutside 盘；四者都先调用无 options 的真实默认 `P.proveHint`，不手填证书，再核对 `Prover.renderProofHtml/Text` 与直接调用 View 的原生输出逐字节一致、审计分类为 `verified-simple-candidate`、渲染器版本为 27。旧单格组手构证书只留在 support 中充当 renderer 边界，不进入公开产物，也不被宣传为默认入口案例。九组盘得到 `[4, 4, 1]` 三张计数卡加一张最终卡，共 4 张；最终卡按源卡号和线索号列出九组且不重画颜色。默认 multioutside 盘的三组保持蓝/橙/紫，组外 `[14, 15]` 染成青区，标题为 `青区全为空`，正文写明 `A在青区内`。负例核实隐藏附加字段和重叠组虽仍通过公共纯值证书重放，但 View 拒绝、公开渲染不冒充完整 View、审计不授予例外并保留隐藏枚举标记。验收还把页面内嵌证明样式与 `a19915a` 提交版本逐字节比较。

由该脚本直接写出的原样公开输出是 `/home/cgf/文档/GitHub/14msv-proof-scan-data/x-disjoint-parent-public.html` 和 `x-disjoint-parent-public.json`；接线补丁仍是 `x-disjoint-snapshot-wiring.patch`，父层已接入主工作树，快照清单是 `x-disjoint-snapshot-manifest.json`。这些文件记录的是 Node 公共入口结果，不是浏览器截图。

本轮**没有运行浏览器**，没有截图，也没有对任何图卡宣称视觉通过。父层浏览器目视核对的范围仅限：

- 原例 6×6 的两张 Writer 图卡：36 格完整，蓝/橙/紫三组颜色在两张卡一致，三条线索徽标不压住数字，多格组内没有逐格字母，第二张标题为 `A为空`，目标格带单格字母 `A` 与推出为空状态；最终卡三行数量表各有一面 `⚑`，`x-quota-fill` 链接可点。
- 推广 9×9 的两张图卡：四组颜色、四枚线索徽标、青区满雷的推导标记、目标 `A` 的推出为空状态均清楚；最终卡四行分别为一、一、三、三面小旗，8 面小旗可眼数；9 列在窄屏下不横向溢出，徽标与数字不重叠。
- 九组 15×15 的四张卡：三张计数卡分别为 `4/4/1` 组，没有一张挤入八条来源；最后一张不重画九组颜色，能看清“第 1 张卡·线索 ①的组”到“第 3 张卡·线索 ⑨的组”九行与各一面 `⚑`；宽盘和长文本需另查横向溢出。
- 默认 multioutside 6×6 的最终卡：原三组依次保持蓝/橙/紫，组外格 `14`、`15` 同为青区，目标格在青色区上仍显示 `A`，标题 `青区全为空`，正文清楚写 `A在青区内`；确认颜色没有被后注册的组外区顶走。
- 任何上述页面若仍出现旧“名额、容量、联立、坐标”或把某组逐格标成字母，均应视为接线或样式未完成，不能以本轮 Node 校验代替目视验收。
