# S-5 12508 r4/r5：相邻雷覆盖整链可读图卡与独立 View

## 1. 冻结输入与公共默认结果

冻结文件：

`/home/cgf/文档/GitHub/14msv-proof-scan-data/supplemental-5439f06/S-5/hints.jsonl`

### 第 5 行 `normal:S:5x5/[S]5x5-10-12508@r4`

精确 `proverInput`：

```json
{"N":5,"rows":["?.1..","..1..","11...",".....","....."],"target":{"cell":1,"value":0},"evidence":[{"kind":"clue","cell":2,"value":1},{"kind":"snake"}],"snake":true}
```

只有一条单数字线索和 `snake`，没有 `total`。公共无 options 入口 `P.proveHint(proverInput)` 实际返回 `ok:true`、v2 direct 两步：

1. `source`：由 clue `cell=2,value=1` 推出 `bound {cells:[1,3,6,8],side:"exact",value:1}`。
2. `bool.domino-partner-cover-safe`：前提为 `bound root#1`，`args:{}`，推出目标 `cell=1,val=0`，`children:[]`。

`P.verifyProof` 完整重放为 `ok:true`，无 assumptions、imports、children。

### 第 6 行 `normal:S:5x5/[S]5x5-10-12508@r5`

精确 `proverInput`：

```json
{"N":5,"rows":["??1..","..1..","11...",".....","....."],"target":{"cell":5,"value":0},"evidence":[{"kind":"clue","cell":10,"value":1},{"kind":"snake"}],"snake":true}
```

同样只有一条单数字线索和 `snake`，没有 `total`。公共无 options 入口实际返回 v2 direct 两步：

1. `source`：由 clue `cell=10,value=1` 推出 `bound {cells:[5,6,15,16],side:"exact",value:1}`。
2. `bool.domino-partner-cover-safe`：前提为 `bound root#1`，推出目标 `cell=5,val=0`。

## 2. 更强推广盘

保留已有的 N5 更强推广盘，不另加重复的 N3 样例：

```json
{"N":5,"rows":["?????","?1..?","?...?","?..1?","?????"],"target":{"cell":12,"value":0},"evidence":[{"kind":"clue","cell":6,"value":1},{"kind":"clue","cell":18,"value":1},{"kind":"snake"}],"snake":true}
```

它同样没有 `total`。公共无 options 入口 `P.proveHint` 自行得到 v2 direct 三步：

1. clue 6 → `source` bound `{cells:[7,11,12],side:"exact",value:1}`。
2. clue 18 → `source` bound `{cells:[12,13,17],side:"exact",value:1}`。
3. `bool.domino-partner-cover-safe` 同时使用两条 bound，推出目标 12 为空。

目标 12 的四个正交候选是 `[7,11,13,17]`。第一条来源只覆盖 `[7,11]`，第二条只覆盖 `[13,17]`；任一条都没有覆盖全部候选。对两条线索分别单独调用同一无 options 入口，均返回 `ok:false`（`统一算子搜索在本次预算内未找到完整证明`）。因此目标结论需要两条已推导的“至多一雷”组共同参与，不能由单组推出。

实现没有把来源数写死为两条：所有前置来源按实际步骤遍历，末步前提必须与全部来源一一对应、全部实际覆盖候选。三组或更多组若都满足同一简单来源和覆盖规则，也走同一循环，不按几何形状新增算子。

## 3. 新 View 的独立整链检查

新增模块 `hint-tool/proof_mine_neighbor_cover_chain_view.js`，Node 导出与浏览器全局名均为：

```text
HintProofMineNeighborCoverChainView
```

父接线接口固定为：

```js
render(proof, trace) -> { cards, html, text }
```

非法证明、缺失或篡改 trace 时 `render` 返回 `null`；`inspect` 返回 `{ok:false,error}`，`analyze` 返回 `null`。模块还导出 `OP`，但不提供可跳过整链的单步渲染入口。

完整校验分四层：

1. **证明外壳与盘面**
   - 只支持可完整重放的 v2 root direct；V1 明确拒绝，不会以单步校验冒充整链。
   - 至少启用 `[S]` 或 `[D]` 之一，并允许两者并存。原子只依赖“每颗雷必须有至少一个正交雷邻”（`[D]` 再收紧为恰好一个），所以 `[D]+[S]` 的结论仍成立。
   - `conn`、`outside`、`quad`、`triple`、`balance` 等不改变 plain count 的全盘规则允许与同链并存；拒绝的是会改变数字读法的 `multi`、`liar`、`wall`、`cancellation`、`cross`、`p`、`e`，以及 clue 级的同类额外 flag。N/X/L 仍严格守住。
   - 当前窄 View 不读取 `total != null`，这是实现范围限制，不是断言总雷数在数学上会破坏本结论；其余外壳仍拒绝非单数字线索、assumptions、imports、root children、非 goal 终点和非空目标。
   - `facts` 必须与 `rows` 精确一致；授权线索必须与盘面数字一致且不重复；目标在初始状态必须未定。

2. **公共完整重放与传入 trace 的一致性**
   - 先调用公共 `Certificate.verifyProof` 重放完整证明，要求 `ok:true`、v2、root、`status:"proved"`、无 assumptions/imports/children。
   - 要求调用方传入的 `trace` 与公共重放的整份对象完全一致，不只是核对算子名。
   - 逐条核对 index、scope、version、step、before/after 连续性、children、finish、target 与最终状态。

3. **简单来源前链的独立重算**
   - 接受两种简单来源：`kind:"bound", rule.type:"source"`，以及 D 原子路径的 `op:"count.source"`。
   - 不采信步骤标签本身：从初始盘面和授权线索重新取线索邻格，扣除盘面已知雷，独立算出未知邻格、`exact` 余量和余量是否在 `0..1`。
   - 核对 bound/claim、顺序 id、来源 refs、发布 facts，以及重算的 premises/reads；简单来源步骤不得改变任何盘面格值。
   - 末步前所有来源必须恰好被末步引用一次；未用来源、重复来源、遗漏来源都拒绝。

4. **末步覆盖与完整记录覆盖**
   - 调用现有 `PartnerCoverView.inspect`，由其 `PartnerCover.check` 独立复核末步前提、claims、目标、正交候选和覆盖关系。
   - 再独立重算目标的上下左右邻格、未知候选、已有雷检查、每条来源的覆盖集合，以及全部候选的并集。
   - 单张图卡承载全部来源准备与最后结论，`recordIndices` 必须严格等于整条 trace 的全部记录下标。不存在只渲染最后一条记录、对其余记录免检的路径。

### 公共证明器可发现但 View 必须拒绝的额外步骤

支持脚本在 r4 盘上补入另一条合法线索来源，构造出公共 `Certificate.verifyProof` 返回 `ok:true` 的证明：

- 额外来源放在末步前，但末步没有引用它：公共证书全链可重放，View 以“末步必须逐条使用全部来源，不能遗漏或重复引用”拒绝。
- 额外来源放在末步后：公共证书仍可重放整份证明，View 因末步不是唯一覆盖算子而拒绝。

这验证了“整链不靠名字”和“不得用子集 trace 豁免”，而不是只测一份原本就无法通过公共校验的伪证。

## 4. 合并式可读结论卡

卡片只调用一次公共 `View.createProofWriter` 的 `card`，HTML 与 text 都由返回的同一组 `cards` 生成。结论列表只有目标 `{cell:target,val:0}`，不把来源 bound 另渲染成一张中间卡。

正文顺序：

1. 对每条来源写“由线索 ①，A 与蓝区合起来至多有一颗雷”（有盘面已知雷时写“扣除盘面已知雷后”）。
2. 写出 A 上下左右仍未定的全部候选 B、C……。
3. 写出每个候选都与 A 同处至少一个至多一雷组，因此任一候选都不能与 A 同时为雷。
4. `[S]` 写“每颗雷的上下左右至少有一格也是雷”；`[D]` 写“每颗雷恰好有一个上下左右相邻的雷搭档”；`[D]+[S]` 写两者的共同要求“至少有一格也是雷”，另句说明 `[D]` 还要求恰好一个搭档，不把 `[S]` 误写成恰一。
5. 由 A 没有可同时为雷的正交邻格，正向推出 A 没有正交雷邻/雷搭档，故 A 为空。正文不先设 A 为雷，不使用反证、分类、枚举或条件假设。

染色只把每条来源中**除目标外**的格组交给 `api.group`。因此：

- 目标始终是单独的字母 A，不进入任何区域颜色；
- 候选使用彼此不同的单格字母 B、C……，不会与 A 重名；
- 多格来源的非目标格着色，不同来源组使用不同颜色；
- 线索序号只来自 `api.clue`，卡面正文没有格号、坐标或线索序号之外的阿拉伯数字；
- S 正文包含“至少”，并由 View 拒绝任何“恰有/恰好一个/唯一搭档”的 S 误写；
- D+S 正文把共同必要条件写成“至少”，并把“恰好一个搭档”明确归于 `[D]`；
- Wiki 链接固定为 `proof-wiki.html#mine-neighbor-cover`。

实际卡片形状：

| 样例 | 卡数 | 标题 | 目标/候选字母 | 来源组染色 | 线索序号 |
| --- | ---: | --- | --- | --- | --- |
| r4 | 1 | A为空 | A 不染色；候选 6 为 B | `[3,6,8]` 蓝色 | clue 2 → ① |
| r5 | 1 | A为空 | A 不染色；候选 6 为 B | `[6,15,16]` 蓝色 | clue 10 → ① |
| N5 推广 | 1 | A为空 | A 不染色；候选 7/11/13/17 为 B/C/D/E | `[7,11]` 蓝、`[13,17]` 橙 | clue 6 → ①、clue 18 → ② |
| D 原子推广 | 1 | A为空 | 同上 | 同上 | 同上 |
| D+S 与全盘规则组合 | 1 | A为空 | 同上 | 同上 | 同上 |

r4 实际文本为：

```text
第 1 步：A为空。由线索 ①，A与蓝区合起来至多有一颗雷。 A上下左右仍未定的邻格只有B，其余相邻格已知不是雷。 B与A同处至少一个至多有一颗雷的组，所以B不能与A同时是雷。 按 [S]，每颗雷的上下左右至少有一格也是雷。 A的相邻候选都不能与A同时为雷，因此A无法满足每颗雷至少有一个相邻雷邻的要求，所以A不可能是雷，A为空。通用关系见相邻雷覆盖。
```

## 5. D 规则支持与默认选择边界

同一套来源前链加覆盖末步也支持 `[D]`，以及 `[D]` 与 `[S]` 同时启用：

- 对 N5 推广盘把证据规则改为 `domino`，公共无 options 的 `P.proveHint` 当前默认选出旧的单步 `domino-partner-cover-cap`，本窄 View 返回 `null`。
- 同一公共入口 `P.proveHint(input,{atomicOnly:true})` 得到 `count.source → count.source → bool.domino-partner-cover-safe` 三步，公共重放成功；新 View 接受并渲染一张 D 卡，正文写“每颗雷恰好有一个上下左右相邻的雷搭档”，不使用 S 的“至少”表述。
- 在推广盘重放记录不变的情况下同时打开 `snake`、`domino`、`conn`、`outside`、`quad`、`triple`、`balance`，公共 `Certificate.verifyProof` 返回 `ok:true`，新 View 仍以同一张卡渲染，正文分别说明共通“至少一个”与 `[D]` 的“恰好一个”。

因此当前生产在 D 盘上不会默认选中本 View 对应的新原子链。若父层要让 D 盘默认使用此 View，需要父层接入新 View，并由父层决定是否调整生产选择优先级；本次没有修改任何共享生产或渲染文件。

## 6. Wiki 片段

新增 `docs/mine-neighbor-cover-wiki-fragment.html`：

- 可见 `<nav>` 目录项与 `<article id="mine-neighbor-cover">` 使用同一标题和锚点。
- 在任何图之前先说明 `[D]` 为“恰好一个正交雷搭档”，`[S]` 为“至少一个正交雷邻，允许两个以上”，并给出对照表。
- 第一张原生小图用雷、空格、问号展示 D 的唯一搭档与 S 的两个雷邻差异。
- 第二张原生三乘三小图只用单格 A 和四个候选 B、C、D、E：A 单独绿框，不进入蓝、橙来源组色；推理后只把 A 显示为推出的空，B–E 仍保持未定。
- 逐组说明至多一雷如何分别排除 A 与四个正交候选同雷，再说明两条来源都不可省，以及 S/D 不同雷邻规则如何共同推出 A 空。末段给出可变盘面、可变来源组和可变候选数的通用表述，不写使用建议或指南。

## 7. 验证命令与实际输出

### 标准模式与推广模式

```bash
node hint-tool/check_pattern.js s5-12508-r4 s5-12508-r5 s5-12508-r4-promoted
```

实际输出：

```text
PASS s5-12508-r4 · source → bool.domino-partner-cover-safe；关键前提移除后拒绝 bool.domino-partner-cover-safe · 33 ms
PASS s5-12508-r5 · source → bool.domino-partner-cover-safe；关键前提移除后拒绝 bool.domino-partner-cover-safe · 15 ms
PASS s5-12508-r4-promoted · source → source → bool.domino-partner-cover-safe；关键前提移除后拒绝 bool.domino-partner-cover-safe · 72 ms
```

### View、HTML/text、推广必要性与严格拒绝

```bash
node hint-tool/pattern_cases/s5-12508-r4-support.js
```

实际输出：

```text
PASS frozen r4/r5 lines 5/6：proverInput 精确一致，均无 total
PASS default r4：v2 direct，2 步 source → bool.domino-partner-cover-safe，1 卡，候选 [6]，组色 blue
PASS default r5：v2 direct，2 步 source → bool.domino-partner-cover-safe，1 卡，候选 [6]，组色 blue
PASS default promotion：v2 direct，3 步 source → source → bool.domino-partner-cover-safe，1 卡，候选 [7,11,13,17]，组色 blue/orange，任一单来源均不足以单独证明
PASS D atomicOnly：v2 direct，3 步 count.source → count.source → bool.domino-partner-cover-safe，1 卡，[D] 唯一搭档规则；默认 D 仍选旧一步 domino-partner-cover-cap，须父接线或生产选择调整
PASS D+S 与全盘规则组合：conn/outside/quad/triple/balance 同开，1 卡，正文同时保留至少与恰好边界
PASS view：单卡覆盖完整 trace，A 永不着色，候选字母互异，HTML/text 同源，S 写“至少”、D 写“恰好一个”、D+S 分句说明
PASS strict rejections：51 类，含缺失/截断/额外 trace、scope/before/after/refs/facts/premises/reads/claims 篡改、未用额外 source、末尾额外步骤、imports/assumptions/children、total、改变数字读法的全局与 clue 级 flag、关闭 S/D、V1、反证、错误算子与 args
```

这 51 类拒绝包含：

- 缺少 trace、错配另一盘 trace、截断 trace、多出 trace 记录；
- trace 根/步骤 scope、index、before、after、refs、facts、premises、reads、claims、children 篡改；
- proof 侧末步 claim、source bound、漏前提、重复前提、未用额外 source、末步后额外有效步骤；
- imports、assumptions、root children、`total`、关闭 S/D、改变数字读法的 7 种全局 flag 与 7 种 clue 级额外 flag；
- V1、refutation、根 scope/direct/finish 错误、错误算子名、额外 args、证据外线索、D `count.source` claim 与初始 facts/线索篡改。

clue 级探针的证明在删除额外字段后由公共证书器正常重放；新 View 仍因 clue 必须严格为 `{cell,value}` 而拒绝。7 种全局读法 flag 则分别由 View 的读法白名单拒绝，避免 `[N]`、`[X]`、`[L]` 或其他读法混入 plain count。

### 公共 writer 与片段静态检查

```bash
node hint-tool/test_proof_writer.js
node hint-tool/test_shared_count_writer.js
node hint-tool/test_remaining_rule_proof.js
```

三组测试均全部 PASS。公共 writer 测试覆盖默认染色、仅标实际单格和线索、稳定字母、无未来事实、HTML/text 同源、非法引用拒绝，以及共有区域补雷四向旋转下逐卡调用 `createProofWriter` 的链路；`test_remaining_rule_proof.js` 的 P/E/S 默认接入与 raw-clue guards 也保持通过。

Wiki 片段额外以 Node 文本检查确认：nav/article/title 锚点一致，D/S 差异先于第一张图，且不含“建议、指南、推荐、应该”字样。全程未使用浏览器。

## 8. 写入范围与父接线事项

本次只新增以下文件：

- `hint-tool/proof_mine_neighbor_cover_chain_view.js`
- `hint-tool/pattern_cases/s5-12508-r4.js`
- `hint-tool/pattern_cases/s5-12508-r5.js`
- `hint-tool/pattern_cases/s5-12508-r4-promoted.js`
- `hint-tool/pattern_cases/s5-12508-r4-support.js`
- `docs/mine-neighbor-cover-wiki-fragment.html`
- `docs/research-s5-12508-r4-r5-readable.md`

没有修改共享 Composition、Render、Algebra、Audit、Wiki 或 checker，也没有 commit、push 或使用浏览器。

父层接入时仍需完成两项既有文件侧工作：

1. 在父渲染分发中加载 `HintProofMineNeighborCoverChainView`，把完整 `(proof, trace)` 交给 `render`，并采用其返回的 `{cards, html, text}`。
2. 把新 Wiki 片段的可见目录项和文章合入 `hint-tool/proof-wiki.html`；若希望 D 默认盘也选择新原子链而非旧一步 `domino-partner-cover-cap`，还需在父层调整生产选择优先级。
