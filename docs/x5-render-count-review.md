# X5 `x.count-source → count-fill` 严格完整 View 实施审查

本轮只修改了以下文件：

- `hint-tool/proof_cross_count_view.js`
- `hint-tool/pattern_cases/x5-render-count-support.js`
- `hint-tool/pattern_cases/x5-render-count-original.js`
- `hint-tool/pattern_cases/x5-render-count-promotion-safe.js`
- `hint-tool/pattern_cases/x5-render-count-promotion-mine.js`
- `hint-tool/pattern_cases/x5-render-count-promotion-groups.js`
- `hint-tool/pattern_cases/x5-render-count-full.js`
- 本文件

没有修改共享 solver、certificate、operator registry、普通/X 线索读法 guard、
`proof_algebra_view.js`、页面脚本或 audit。公共 `P.renderProofText/Html` 的接线与
接入后的 HTML/text 验证留给父代理。

## 新增入口

`proof_cross_count_view.js` 新增并导出：

```js
CrossCountView.renderChain(proof, suppliedTrace, options)
```

它只接根证明前两步已经是 `x.count-source → count-fill` 的形状。根证明不是这个形状时
返回 `null`，供已有紧界并集等 X View 继续分派；一旦根证明以这两步开头，后续任何
额外步骤、状态偏差或字段偏差都会抛错，不会先过滤数组挑出两个步骤再忽略其余步骤。

返回对象提供：

- `writer` 与唯一一张 `cards[0]`；
- `cards[0].recordIndices === [0, 1]`；
- `analysis.chain === 'x.count-source-count-fill'`；
- 一步卡的 `before` 是第一步前状态，`after` 是 `count-fill` 真正写定后的状态；
- `html`、`text` 和 `items`。

## 完整 View 自身的严格检查

`renderChain` 不假定调用者已经替它检查完整 trace，也不从步骤数组中筛选两个目标步骤。
进入两条匹配步骤的分支后，它依次完成以下核对。

1. **复制后运行整个公共证书重放。** 用 `structuredClone` 复制 proof，调用
   `Certificate.verifyProof`；任何配置、步骤、前提、结论或重放错误都直接拒绝。
2. **完全比较 supplied trace。** 将传入 trace 与公共重放返回的完整 trace 做全字段
   深比较。额外步骤、删除步骤、改一个状态、改 scope、改结论或改 reads 都会拒绝。
   本入口要求传入的是完整 trace 对象，不接受步骤数组来绕过完整性检查。
3. **严格核对根与树形结构。**
   - proof 必须是 v2、`mode: "direct"`、纯 `[X]`、`total == null`；
   - `root.scope === "root"`、`root.direct === true`、`root.finish.type === "goal"`；
   - `root.imports`、`root.assumptions` 必须存在且为空；
   - `root.children` 不得含子节点；
   - `root.steps` 必须恰为两步；
   - 公共 trace 必须是一个根作用域、已证明、无导入/假设/子节点的平直两步 trace；
   - 每步的 index、scope、version、step 与根步骤一致，前后状态与 trace 连续；
   - `Certificate.directGoalSteps` 必须恰好返回索引 `[0, 1]`，拒绝不在目标祖先链上的
     额外步骤；
   - 授权线索表必须恰有一条 `[X]` 线索。
4. **独立核对第一步 `x.count-source`。** 复用原有 `CrossCountView.inspect`：
   - 从授权线索和盘面重新计算十字线、`reach`、已知旗、已知安全格、未定格和 need；
   - 核对 claim、发布 prop 事实、重放 reads、前后盘面不变；
   - 另外核对目标在该精确组内，结论只能是全空或全雷；
   - 对十字线逐格复查：线索格安全，已知旗确实是旗，已知安全格确实已翻开且不在
     未定组，未定格确实未翻；四类格恰好分完整个十字线。
5. **独立核对第二步 `count-fill`。**
   - 步骤必须是 derive/count-fill，只允许 `type` 与 `from` 两个规则字段；
   - `from`、`refs`、唯一 premise 都必须是第一步发表的同一个
     `{ kind: "prop", scope: "root", id }`；
   - premise 中记载的 exact count 必须逐字段等于第一步发表的内容；
   - 第二步不能另发事实，`reads` 必须恰好是第一步组内各格当前仍为 `-1`；
   - 逐格 conclusions 必须与第一步格组完全相同且统一为空或统一为雷；
   - 前后状态必须连续，后状态只能把该组从未定写成目标值，不能改任何其他格；
   - 最终目标值必须与整组雷空一致。
6. **组装并回查唯一卡片。** 卡片直接接收第二步的逐格 conclusions，所以图卡后的盘面
   真正到达最终状态；`recordIndices` 必须是 `[0, 1]`。卡片再回查线索徽标、当前已知旗、
   当前已知安全格、结论/集合引用、区域分色、整条十字线的视觉覆盖、写定格组、标题和
   禁用的内部术语。

这条完整链不按盘面形状特判。任意合法 `N`、任意合法 `reach`、同行或同列、不同边界
裁剪长度、不同数量的旗/安全格/未定格、全空或全雷、单格或多格目标组都走同一规则。

## 集合引用、区域分色与简洁正文

单格结论只调用 `api.letter(target)`，标题直接写 `A为空` 或 `A是雷`。不再把单格写成
“绿框 A”；多格目标只在正文定位“绿框标出的目标格也在蓝区里”，不再追加“所以它为
空/是雷”来重复标题结论。

任一集合超过一格就用 `api.group` 整体引用，并只给该集合一个区域色；恰好一格时仍用
`api.letter`。多格结论固定用蓝区，已知旗用橙区，其余已翻开的安全格用紫区；线索只
用 `api.clue` 的序号标出。多格目标卡因此最多同时出现蓝、橙、紫三种区域色，不再给
整组逐格挤入字母。单格结论、单面旗或单格安全格继续用字母，不占区域色。

整条 `source.all` 十字线都有明确标记：线索是序号徽标，多格集合是区域色，单格集合是
字母。正文直接说明“图上这些被标出的格就是这条十字线”，读者可以按盘面原有的旗、
数字和 `?`，加上区域边界核对计数范围，不会把其余数字线索或总雷数混进来。

首条冻结错误的当前正文为：

```text
标题：A为空

按 [X] 规则，线索 ①的数字只数自身横向左右、纵向上下各到第 2 格的十字线；
棋盘边界外的部分裁短。图上这些被标出的格就是这条十字线。
这条十字线上，除线索 ①外，其余已翻开的格只有 B，安全，不能放雷。
线上已插 3 面旗（橙区）。
除上述格和线索 ①外，线上只剩 A 这一格未翻开。
这些旗已经是线索 ①需要的 3 颗雷；这条十字线上的其余未定格不能再放雷。
```

全空方向把已知旗直接说成“这些旗已经是线索需要的 N 颗雷”，随后只说明其余未定格
不能再放雷。全雷方向说清楚旗还不够，线上除未定格以外都已翻开、不能放雷，并且
未定格少放一颗就会达不到线索读数。正文不写占满雷位那类抽象说法，不用算式、扣除、
名额、容量、联名必然或内部算子名，也不使用枚举、反证或分类。

多格已知安全格只整体着紫区并说明都安全，不再逐格列字母；多面旗也只整体着橙区并
直接写线上旗数。严格校验只要求每个引用对象真实存在：多格集合被 `api.group` 引用，
单格被 `api.letter` 引用，线索被 `api.clue` 引用；不再要求每面旗或每个已知安全格都
进入 `card.opts.letters`。

## 原例与真实改条件推广

四个 pattern case 都在 `find()` 中直接调用真实默认入口
`P.proveHint(structuredClone(input))`，不传 `optionsProver` 或额外预算。`check_pattern`
再通过公共证书 registry 重放返回的根，并用 `renderChain` 检查严格完整 View。

| 样例 | 盘面与结论 | 关键改变与真实前提 |
| --- | --- | --- |
| `x5-render-count-original` | 冻结第一条 `8955@r8`：5×5、`reach=2`、线索 3、单格 A 为空 | 3 面当前已知旗已满足线索读数；删去其中一面旗后，旧 `x.count-source` 步骤被拒绝 |
| `x5-render-count-promotion-safe` | 6×6、`reach=1`、线索 1、2 格蓝区全为空 | 改 N/reach/读数 1/组大小/方向，保留 1 颗固定旗和 1 个已知安全格；删旗后旧来源步骤被拒绝 |
| `x5-render-count-promotion-mine` | 6×6、`reach=1`、线索 2、目标为雷、2 格蓝区全为雷 | 改 N/reach/读数 2/目标方向/组大小/无旗；把已知安全格改成未定后旧来源步骤被拒绝 |
| `x5-render-count-promotion-groups` | 7×7、`reach=3`、线索 6、4 格蓝区全为雷 | 同时有 2 面旗和 4 个已知安全格，验证蓝/橙/紫三区同时出现；把已知安全格改成未定后旧来源步骤被拒绝 |

这四例一起覆盖了 5×5/6×6/7×7、`reach=1/2/3`、读数 1/2/3/6、空/雷两个结论方向、
单格字母/多格蓝区、有旗/无旗、0 至 4 个已知安全格，以及蓝/橙/紫三区同时出现的
集合布局。

`x5-render-count-support.js` 还实际调用严格入口做拒绝测试：

- supplied trace 追加第三步：拒绝，证明没有过滤数组后只取两步；
- supplied trace 改第二步结论：拒绝；
- root steps 追加一步：拒绝；
- root 加入 import、assumption 或步骤分支：拒绝；
- proof 内第一步事实改坏：`Certificate.verifyProof` 失败，证明 View 自行重放整个
  proof，不只相信 supplied trace。

## 1379 条全量证书复验与渲染

`x5-render-count-full.js` 流式读取冻结 `results.jsonl.gz`，对所有 2117 条做以下检查：

- 738 条既有 `replayed` 证书经公共 `Certificate.verifyProof` 后传入 `renderChain`，必须
  返回 `null`，不能由新两步 View 抢接其他完整链；
- 1379 条既有 `error` 证书经公共 `Certificate.verifyProof` 后传入 `renderChain`，必须
  全部生成唯一一张 `recordIndices: [0, 1]` 的卡，并满足单格字母/多格集合引用、
  蓝/橙/紫区域色上限、整条十字线视觉覆盖、线索徽标、正文与无重复字母检查。

这次全量运行只复验已有证书并调用严格 View 渲染，不重复调用 `P.proveHint`，因此它是
证书公共重放与渲染验证，不是新一轮默认 no-options 搜索扫描。结果：

```text
records:             2117
replayed:             738
no-proof:               0
errors:              1379
verified:            1379
rendered:            1379
replayedUnclaimed:    738
safeSingle:           433
safeMulti:            251
mineSingle:           407
mineMulti:            288
```

两种方向、单格与多格四类共 1379 条全部通过严格重算、完整 trace 比较和实际卡片
组装。

## 验证命令

原例和三个改条件推广一次运行：

```bash
node hint-tool/check_pattern.js \
  x5-render-count-original \
  x5-render-count-promotion-safe \
  x5-render-count-promotion-mine \
  x5-render-count-promotion-groups
```

现有 X 来源接线回归：

```bash
node hint-tool/check_pattern.js x5-8955-r0
```

1379 条既有证书的公共重放与严格 View 渲染：

```bash
node hint-tool/pattern_cases/x5-render-count-full.js
```

## 父代理接入点

父代理在 `proof_algebra_view.js` 的 `proof.cross === true` 分派中，先用本次新增的
`CrossCountView.renderChain(proof, trace)`，返回 `null` 后再继续
`XOverlapTightView.render(proof, trace)`。返回对象的 `writer/cards` 可直接进入
`unifiedProofCards` 的既有返回形状。

`proof_cross_count_view.js` 在浏览器加载顺序中早于 `proof_certificate.js`，因此本次
对 Certificate 使用调用时惰性取得 `root.HintProofCertificate`；Node 仍直接
`require('./proof_certificate.js')`。只要页面最终已加载公共 Certificate，脚本本身
不要求调整先后顺序。接入后还应在父代理的页面与 audit 任务中核对默认
`P.renderProofText/Html` 的真实公开输出；本轮不修改这两条共享入口，也不据此提前
声明公开页面已经完成图审或 `simple` 分类。
