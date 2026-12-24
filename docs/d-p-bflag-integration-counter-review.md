# D/P/B 有旗补丁独立接线复核

复核对象：`/tmp/14msv-reviewed-dpb-kkmekoq4`，基底 `40c9d7f`。按内容哈希逐文件比较，快照相对基底恰为 36 个文件（9 改、27 增），与交接说明一致。本复核未改快照或共享生产代码，未运行标准 7 例、浏览器视图、Playwright、commit 或 push。

## 结论

- 两页 `index.html`、`index-friendly.html` 的新 D/P/B 证明脚本顺序正确，DOM 中脚本 `id`、文件名和相对顺序一致；其余既有 query 差异不在本次补丁内。
- 新脚本 UMD 全局名与两页 `proofScripts` 探针逐项一致。用 Node `vm` 按页面顺序加载 95 个证明侧脚本，0 个加载错误，93 个探针全部为真。
- Node 新进程逐一加载 16 个相关新/改动模块，均返回对象且无 `undefined` 导出。静态全源码图有一个迟延环，但加载期无环；D/B recipe 的迟延 `require` 路径已在 Node 和 `vm` 中实际调用，未产生 `undefined`。
- `proof_search.js` 的 `preferDominoDirect` 只在非同证、非强制反证时启用；显式 `forceRefutation: true` 下，D 原例经 `Search.proveHint` 和 `Prover.proveHint` 都返回 7 步反证，没有擅换成 11 步直证。`specialClues` guard 与基底逐字未变。
- 补充发现属实：两个 D fixture 原 `find` 只调用 `Prover.proveHint`，没有运行前提删除拒绝。现已在独占 fixture 文件中接入公共前缀重放后的单项拒绝，定向调用两个 `find` 均通过。按分工未运行标准双 D 命令，留给父完成一次 `node hint-tool/check_pattern.js d5-9834-r13 d5-9834-r13-promoted-count`。

## 1. 两页脚本顺序、UMD 与探针

`index.html` 的关键顺序（行号）：

```text
849  proof_p_arc_saturation.js
855  proof_balance_equal_line_floor.js
860  proof_domino_partner_exclusion.js
861  proof_domino_known_mine_contact.js
862  proof_composition.js
865  proof_balance_equal_line_floor_recipes.js
866  proof_domino_partner_exclusion_recipes.js
888  proof_operators.js
894  proof_search.js
898  proof_p_arc_saturation_view.js
901  proof_domino_partner_exclusion_view.js
902  proof_domino_known_mine_contact_view.js
903  proof_domino_partner_exclusion_chain_view.js
911  proof_balance_equal_line_floor_view.js
917  proof_algebra_view.js
```

`index-friendly.html` 为同一依赖序：

```text
857 P core
863 B core
868 D exclusion
869 D contact
870 composition
873 B recipes
874 D recipes
896 operators
902 search
906 P view
909 D exclusion view
910 D contact view
911 D chain view
919 B view
925 algebra view
```

依赖均在消费者之前：P 核先于 composition；D 两原子先于 composition；composition 与 B/D recipes 先于 operators；operators 先于 search；视图依赖的 core、view、certificate、原子与 partner-cover view 均先于对应 D/P/B 视图；全部新增/改动视图先于 algebra view。

UMD 全局名和探针核对如下，两页一致，`vm` 探针均为真：

| 脚本 | 全局名 | 探针 |
| --- | --- | --- |
| `proof_p_arc_saturation.js` | `HintProofPArcSaturation` | `.operators` 存在 |
| `proof_p_arc_saturation_view.js` | `HintProofPArcSaturationView` | `.render` 为函数 |
| `proof_domino_partner_exclusion.js` | `HintProofDominoPartnerExclusion` | `.check` 为函数 |
| `proof_domino_known_mine_contact.js` | `HintProofDominoKnownMineContact` | `.check` 为函数 |
| `proof_domino_partner_exclusion_recipes.js` | `HintProofDominoPartnerExclusionRecipes` | `.generate` 为函数 |
| `proof_domino_partner_exclusion_view.js` | `HintProofDominoPartnerExclusionView` | `.card` 为函数 |
| `proof_domino_known_mine_contact_view.js` | `HintProofDominoKnownMineContactView` | `.card` 为函数 |
| `proof_domino_partner_exclusion_chain_view.js` | `HintProofDominoPartnerExclusionChainView` | `.render` 为函数 |
| `proof_balance_equal_line_floor.js` | `HintProofBalanceEqualLineFloor` | `.operators` 存在 |
| `proof_balance_equal_line_floor_recipes.js` | `HintProofBalanceEqualLineFloorRecipes` | `.generate` 为函数 |
| `proof_balance_equal_line_floor_view.js` | `HintProofBalanceEqualLineFloorView` | `.render` 为函数 |

`proofCompositionScript` 探针包含 `count.domino-partner-exclusion`、`count.domino-known-mine-contact-cap`、`bool.wall2-open-arc-max-fill`，同时保留既有 `b.line-difference`、`b.equal-line-floor` 等项，实际探针为真。

## 2. Node 依赖与迟延环

按 UMD 文件头在加载期执行的 `require` 建图，没有环。按全部源码中的 `require` 建图，只有一个 SCC：

```text
proof_operators.js
  → proof_domino_partner_exclusion_recipes.js
  → proof_balance_equal_line_floor_recipes.js
```

两条反向边都位于 recipe 的 `defaultInspector()` 函数体，分别在调用时才 `require('./proof_operators.js')`，不在模块初始化阶段执行。验证结果：

- 新进程中分别 `require` 16 个相关模块均成功，导出无 `undefined`。
- 直接调用 D recipe `generate` 的迟延 inspector 路径，Node 返回 11 步候选。
- 直接调用 B recipe `generate` 的迟延 inspector 路径，Node 完成且未抛错。
- 在 `vm` 浏览器式全局环境中按页面顺序加载后，D/B recipe 仍可经 `globalThis.HintProofOperators` 调用成功。

因此没有“环导致 undefined”的真实失败；环是调用期解析路径，不是加载期初始化环。若未来要求静态全图零环，可在共享常量层重构，但本次无需父修共享代码。

## 3. `preferDominoDirect`、强制反证与 `specialClues`

相对 `40c9d7f`，`hint-tool/proof_search.js` 只改最终统一搜索比较段：

- 新增 `const preferDominoDirect=domino&&!root.direct&&!requested?.forceRefutation;`
- 把该条件并入既有 `!specialClues && (...)` 和 `discoverUnified(...)` 的前向请求。
- 仅在结果直证且无分支时允许 `(preferConnDirect||preferDominoDirect)` 替换。

`specialClues` 的定义 `multi || liar || wall || cancellation || cross` 及 `if(!specialClues&&...)` guard 均未改。

D 原例仅使用卡片自带的最小 evidence：

```js
rows = ['FF3.?', '23.F?', '02.4.', '??F..', '.....']
domino = true
evidence = [{kind:'clue', cell:13, value:4}, {kind:'domino'}]
target = {cell:23, value:0}
```

入口结果：

| 入口/选项 | 结果 |
| --- | --- |
| `Search.proveHint(input)` | `ok:true`，direct，11 步，`verified:true`，0 假设 |
| `Search.proveHint(input,{preferences:{forceRefutation:true}})` | `ok:true`，7 步反证，`assume:{cell:23,val:1}`，`verified:true`，未换成直证 |
| `Prover.proveHint(input,{preferences:{forceRefutation:true}})` | 同上，7 步反证 |
| `Search.proveHint(input,{alternatives:true,preferences:{forceRefutation:true}})` | 仍为同一 7 步反证，备选数 0 |
| `Cases.generateProof(...,{forceRefutation:true})` | `status:'open'`、无 node；`forceRefutation:false` 时为 11 步 direct，因此统一搜索层也不会塞入直证 |
| `Search.proveUnifiedHint(input)` | 11 步 direct |
| `Search.proveUnifiedHint(input,{forceRefutation:true})` | `ok:false`（统一直证入口不构造反证）；没有返回直证 |
| `Search.hasOneStepProof(input)` | `false` |

默认 11 步算子序为：

```text
count.source → count.domino-known-mine-contact-cap → count.remainder →
bool.domino-partner-implication → bool.domino-partner-implication →
count.domino-partner-exclusion → bool.count-implication → bool.transitive →
count.domino-known-mine-contact-cap → bool.count-implication → bool.cover
```

覆盖边界：`specialClues` 未改由基底/快照逐字 diff 确认；没有通过给 D 原例硬加特殊线索模式做失真的运行测试。

## 4. D 标准入口的前提删除拒绝接入

修改前确认：`d5-9834-r13.js` 与 `d5-9834-r13-promoted-count.js` 的 `find` 都只调用 `Prover.proveHint` 并返回 `root`；没有调用 `d5-9834-r13-rejections.js`。标准 `check_pattern` 只会在 fixture 声明 `reject` 时运行其自带的盘面变更测试，因此不会自动执行该独立拒绝脚本。

仅修改独占文件，快照保持只读：

- `hint-tool/pattern_cases/d5-9834-r13-rejections.js`
  - 导出 `assertMissingPremiseRejected(proof, op=Exclusion.OPERATOR)`：先 `runtime.verifyProof` 全证，再对目标步之前的所有步骤逐步走公共 `runtime.inspectOperator` 与 `State.commitChecked`；确认原步接受后，仅清空该步 `premises`，断言公共检查器拒绝且完整证明被拒绝。
  - 导出 `assertRemovedKnownMineContactRejected(proof, op=Contact.OPERATOR)`：从证明中的接触步骤找端点外的正交已知雷；只把该雷改成已知安全，先逐步公共重放其全部前缀步骤，只有前缀仍成立才选择该孤立步；随后断言接触步及完整证明均被拒绝。
- `hint-tool/pattern_cases/d5-9834-r13.js`
  - `find` 取得默认 11 步证后调用 `assertMissingPremiseRejected(result.proof)`。
- `hint-tool/pattern_cases/d5-9834-r13-promoted-count.js`
  - `find` 取得默认 11 步证后调用 `assertMissingPremiseRejected(result.proof)` 和 `assertRemovedKnownMineContactRejected(result.proof)`。

没有手写证书、没有扩 sample、没有改共享代码、没有运行全套无关 rejections/统计。定向结果：

| Fixture | 检查 | 命中步骤 | 先前公共重放 | 唯一变更 | 结果 |
| --- | --- | --- | --- | --- | --- |
| D 原盘 | 排斥前提 | 第 5 步 `count.domino-partner-exclusion` | 第 0–4 步全部成立 | 删除该步已发布的 `23⇒24` premise 引用 | inspector 与完整公共重放均拒绝 |
| 计数推广 | 排斥前提 | 第 9 步 `count.domino-partner-exclusion` | 第 0–8 步全部成立 | 删除该步已发布的 `9⇒10` premise 引用 | inspector 与完整公共重放均拒绝 |
| 计数推广 | 已知雷接触 | 第 0 步 `count.domino-known-mine-contact-cap` | 0 步；本身是孤立首步 | 仅把格 `1` 从已知雷改为已知安全 | inspector 与完整公共重放均拒绝 |

覆盖边界：原盘的两次接触步骤都在 `count.source` 之后，而该 source 同时依赖已知旗 `8`、`17`；删任一关键旗都会先破坏 source，不存在“删关键已知雷且此前 source 仍成立”的原盘孤立接触步骤。因此接触反例由推广盘第 0 步承担，排斥反例两盘都覆盖；父的一次双 D 标准命令会同时执行两类拒绝。

## 需父处理

1. 将上述 3 个独占 D fixture/support 文件的变更随快照补丁一并纳入提交；本复核未 commit/push。
2. 在整合后的工作树运行一次 `node hint-tool/check_pattern.js d5-9834-r13 d5-9834-r13-promoted-count`。本复核按分工未代跑该标准命令。
3. 生产接线、UMD/探针、`preferDominoDirect` 与 `specialClues` guard 没有发现需父修的真实失败。
