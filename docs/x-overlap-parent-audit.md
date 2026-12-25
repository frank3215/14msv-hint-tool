# X7470 父级数学审查

> **当前状态（HEAD `258d339a409ec67a565a47abd93060d3c4b40e6c`）**
>
> 本报告原先的“尚未接入默认搜索和公共图卡”已经被当前生产代码取代。实际接线为：
> [proof_operators.js](../hint-tool/proof_operators.js) 第 1785 至 1786 行在通用生成队列调用
> `XOverlapTightSource.propose`，
> [proof_algebra_view.js](../hint-tool/proof_algebra_view.js) 第 1148 至 1149 行调用
> `XOverlapTightView.render`，
> [scan_proof_audit.js](../hint-tool/scan_proof_audit.js) 第 1092 至 1099 行用同一条完整 trace
> 审核该视图。`index.html` 与 `index-friendly.html` 也已加载 X 来源与视图脚本。
>
> 当前证据：无 options 的 `node hint-tool/check_pattern.js x8-7470-r45 x8-7470-r45-promoted`
> 与 `node hint-tool/pattern_cases/x8-7470-r45-support.js` 均退出 0。原盘两来源与三来源推广都由
> 公共默认入口找到直接证书，公开重放、Algebra 渲染和 `scan_proof_audit.auditProof` 均通过。
> 原盘冻结输入 SHA-256 为
> `ba36567ecc88a898e0aea00e1e00b018ed658ec9c4a940af3889db13bf8b90bc`。
> 完整证据和 `/tmp` 产物见 [x-current-integration-review.md](x-current-integration-review.md)。
>
> 当前共享审核只把来源读数全为 1 的实际卡面归入 `verified-simple-candidate` 可读候选。
> 多读数仍可能涉及算术，support 的 `readerPending` 对 `anchor-two(2,2)` 保持为真，
> 共享 audit 对同一盘返回 `unreviewed`。来源依赖 derived count 时所需的 prefix 卡片链仍未接入。

---

> **历史正文标记**：以下内容保留原审查记录。其中“尚未接入默认搜索和公共图卡”等状态描述属于历史记录，当前状态以上面为准。

状态：通用关系成立，独立样例已通过；尚未接入默认搜索和公共图卡，不算交付完成。

## 已确认的关系

任取若干个已校验的精确格组计数。每颗并集中的雷至少被一个格组数到，因此并集里的雷不超过这些计数合计。并集外每格至多一颗雷。全盘剩余雷数恰好需要并集达到这个上界、并集外全部放雷时，两边都必须达到上界。

选定一个来源格组，其余所有来源的并集仍有可校验的雷数上界。把它从整个并集去掉，留下选定来源的独有部分；这个部分至少要给出该来源原来要求的雷。该来源的雷已经全在独有部分，重叠部分为空。输入可以是授权 X 线索，也可以是当前作用域中已发表的 count prop 或 bound。

原盘实际余量为：

- 线索 5 扣掉两面已知旗后，未知组 `{4,6,7}` 恰有一雷。
- 线索 23 的未知组 `{7,15,31,39}` 恰有一雷。
- 并集六格至多两雷，线外只有 `{14,49}` 两格，全盘还要四雷。
- 并集恰有两雷。第二组恰有一雷，第一组独有的 `{4,6}` 至少有一雷；第一组的唯一雷已经落在这里，所以目标 7 为空。

这只使用原提示的两条线索、总雷数及 X 规则。其它数字只提供已知空格。

## 接入前应修正的组合与呈现

1. **复用已有短收束。** 选定来源恰有一雷时，独有部分至少一雷已经满足 `bool.unique-intersection` 的前提。可以直接推出重叠部分为空，不必另发“重叠部分至多零雷”再 `count.fill`。其余来源只有一个时，直接使用其 exact count 作为上界，不再发同组的 `source-cover`。这是原盘已有八步证书的组合方式；三个来源的推广也应由同一生产入口自行组合，不能为了固定模板强迫它用更长的链。来源需要多雷时再用已有 remainder 和 fill。

2. **空的线外组。** 当前 `totalTight` 写了 `outside.length > 0`，这不是通用命题的数学前提。线外没有未知格时，整个并集就是全盘未知组，已有 total source 可直接作为它的 exact count。避免生成空格组的 capacity source；图卡也应跳过“线外全部放雷”的空步骤。补一个真正需要这一条件的生产推广，或明确记录尚未支持，不能把正数线外组当作定理条件。

3. **研究记录离开生产模块。** `ATTEMPTS`、`properSolvedCount`、`analyzeAttempts` 包含原型反设与研究诊断，应迁到 pattern support/diagnostics。生产模块只保留来源读取、子集发现及已有原子的证书组合，默认入口不调用研究诊断。

4. **保护更短的初等证法。** X 零、满线索等一步即可定格的情况应先使用现有入口。新增组合不能把一张短卡换成四张。推广后的 default 验收不传 options，不用私有 Cases 服务来证明已接线。

5. **图卡的独立审计。** 目前四卡模板的有限颜色表不能保证任意多来源都清楚。数学来源集合没有固定数量上限，呈现应按实际颜色及文字量分批；必要时增加准备卡并照常计入超过十卡的审计，不能把所有来源塞进第一张卡。原盘与三来源推广先做父级文本和浏览器核对。

这些都是已有算子的组合、搜索或 writer 工作，不需要放宽 N/X 原始读数检查，也不能修改 `ctx.adj`。
