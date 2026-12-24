# D5-9834 round 12 target 8 mine：默认生产入口与可读解释

**状态：默认生产入口已经生成并通过形式校验的单步直证；当前可读图卡仍被文字审计拒绝。** `Prover.proveHint` 自己选出 `domino-unique-exit-mine`，只读取线索 `2=3`、`[D]` 和盘面已知状态；它没有使用总雷数，也没有读取其余数字格的读数。问题集中在公共文案：当前正文用“若……为空……放不下”和“名额”写出同一个简单算子的结论。把正文改成下面的正向说明后，现有审计会把它归为 `verified-simple-candidate`。本次禁止修改共享核心与 render/view 文件，所以只记录这一结论，不落地文案修改。

## 一句通用命题

在任意尺寸的 `[D]` 盘面中，取当前提示证据里的一条普通线索 `C`，设它当前尚未确定的邻格组成 `U`，设从已知旗之外还要的雷数为 `k`。若 `U` 中存在一格 `X`，满足下面四点：

1. `X` 的正交邻格中恰有一个尚未确定的 `P`；
2. `X` 其余正交邻格都已知安全；
3. `P` 也属于 `U`；
4. 把 `X`、`P` 从 `U` 拿开后，剩下的格子全放雷也不够线索还缺的 `k` 颗雷；

那么 `P` 必为雷。

这里可变的量包括盘面大小与位置、线索的位置和读数、已有旗数、`U` 的格数与还在缺的雷数、`X` 与 `P` 的坐标，以及 `X` 周围已知安全格的数目和排布。这个关系不依赖固定形状，不读取第二条数字线索，也不读取总雷数。它的直接内容是：`X` 成为雷时必须带出正交搭档 `P`；线索还缺的雷又不可能全部放进 `U` 中除去 `X`、`P` 的格子，所以 `P` 必在其中。

## 原盘与严格最小证据

源文件为 `/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/467f3390d7b5ec8e.json`。盘面行与 0-based 坐标如下：

```text
FF3.?
23..?
02.4.
??F..
.....
```

```text
 0F  1F  2=3  3.  4?
 5=2 6=3  7.  8目标 9?
10=0 11=2 12. 13=4 14.
15? 16? 17F 18.  19.
20. 21. 22. 23.  24.
```

目标为格 `8`，即第 2 行第 4 列，要求推出雷。严格证据只有两项：

```json
[{"kind":"clue","cell":2,"value":3},{"kind":"domino"}]
```

盘面中的 `5=2`、`6=3`、`10=0`、`11=2`、`13=4` 只作为已翻开的安全格使用，不能读取它们的数值。源记录虽然带有 `total=8`，但本证明不使用总雷数；默认生产结果的 `proof.total` 实际为 `null`。

## 默认生产入口实际生成什么

先调用默认 `P = require("./prover"); P.proveHint(input)`，输入只含上述最小证据，不传 `atomicOnly`。它返回：

```json
{
  "version": 1,
  "mode": "direct",
  "steps": [
    {
      "kind": "derive",
      "rule": {
        "type": "domino-unique-exit-mine",
        "target": 8,
        "x": 3,
        "partner": 8,
        "clue": {"cell": 2, "value": 3},
        "U": [3, 7, 8],
        "need": 2
      },
      "conclusions": [{"cell": 8, "val": 1}]
    }
  ]
}
```

`P.verifyProof` 通过，结果没有反设、没有分支，目标依赖链只有这一步。生成原因是：

- 线索 `2=3` 看到已知旗 `1`，当前未知邻格恰为 `U={3,7,8}`，还要两颗雷。
- 格 `3` 的正交邻格是 `2`、`4`、`8`。其中 `2` 是线索格，`4` 是 `?` 已知安全格，只有 `8` 尚未确定。
- `8` 属于 `U`。若 `3` 是雷，它的唯一正交搭档只能是 `8`。
- `U` 去掉 `3`、`8` 后只剩 `7` 一格，不能独立提供线索还要的两颗雷，所以 `8` 必为雷。

本地规则入口 `createLocalRules(ctx).next(facts, false)` 与 `capacityCandidates(facts)` 都首先返回这一步。`proof.stats.argumentCost` 为 `1`，因此默认 `searchProof` 不会进入统一队列：`proof_search.js:1328` 只在旧证明不是一个论证或特定直证优先条件成立时调用统一搜索。给默认入口加上 `alternatives:true` 和出厂偏好后，仍是这一个证明，`alternatives` 为空。

但当前 `P.renderProofText` 与 `P.renderProofHtml` 从共享旧文案写出：

> 若绿框 A 为空，B 也不能是雷（否则它没有搭档），这两格都占不了名额，剩下的格子放不下线索 ①还缺的雷。

`scan_proof_audit.auditProof` 因这段条件反设和“放不下”判为 `structural-refutation/cases`，标志为 `text-refutation-detected`。正式证书是 direct，算子 `domino-unique-exit-mine` 也在审计的简单算子白名单中；失败只来自这一句旧文案。

## `atomicOnly` 只作排查：两步新链并未接管 r12

`P.proveHint(input, {atomicOnly:true})` 由统一队列自行生成两步证明：

```text
bool.domino-partner-implication   3 雷 ⇒ 8 雷
bool.anchored-cover               8 是雷
```

形式回放同样通过。当前 `P.renderProofText` 与 `P.renderProofHtml` 都在第一步报错：

```text
尚未支持的推导图卡：bool.domino-partner-implication
```

即使临时只在内存中替换成可读文本再审计，`bool.domino-partner-implication` 与 `bool.anchored-cover` 仍是蕴含算子，审计会归为 `implication/attention unmet`。这两步没有用上 r11 的第三步 `domino-shared-partner-safe`，因为 r12 的目标 `8` 本身就是雷；r11 的第三步只用于在推出 `8` 为雷后继续证明另一格 `4` 为空。r12 的格 `4` 已经是 `?` 安全格，旧单步规则直接命中，不需要多走蕴含链。

`proof_domino_implication.candidates` 在 r12 根状态确实给出相关的 `3⇒8` 与 `7⇒8`。其中 `7⇒8` 用到了格 `12` 邻接固定雷 `17`，所以 `12` 不能当 `7` 的搭档；这正是 r11 推广出来的“固定雷排除候选后只剩一个可行搭档”关系。它对 r12 仍然成立，可以单独组成有效的两步证书，但在当前默认入口里排在旧单步之后，多了一颗局部阻挡雷，也没有解决写出器缺口。

## 建议的可读正文

同一个 `domino-unique-exit-mine` 算子可以完全不改数学结构，只把卡面正文改成下面这样。标题直接写结论；正文使用单格字母、组颜色和线索编号，不用“名额”“容量”，不用算式，也不对目标作反设或分类：

**绿框 A 必为雷**

> 线索 ① 的蓝区是 A、B、C，其中已有一面旗，所以还要两颗雷。在 `[D]` 多米诺规则下，B 除 A 外其余正交邻格都已知安全，因此 B 只有和 A 一起才能是雷。蓝区里除 A 外，只有 C 能单独成为雷；还缺的两颗雷中一定有 A，所以绿框 A 必为雷。

对应的格子是 `A=8`、`B=3`、`C=7`，蓝区就是线索 ①（原格 `2=3`）当前看到的 `{3,7,8}`。这里没有借用第二条数字线索的读数，也没有提到总雷数。实验性把 `P.renderProofText` 临时替换为这段正文后，同一个默认证书的审计结果由 `structural-refutation/cases` 变成 `verified-simple-candidate`；这只是验证文案口径，没有修改或提交共享写出器。

## 已检查的至少五个不同方向

1. **保留默认单步旧算子与现文案。** 这是实际默认入口。形式回放通过，但正文含“若……为空……放不下”和“名额”，文字审计拒绝。数学生成已经解决，卡面可读性没有解决。
2. **保留默认单步算子，只改通用卡正文。** 上面的 A/B/C 文案保留同一算子、同一规则字段与同一目标，且把审计结果变为 `verified-simple-candidate`。它不需要新算子，但改动点位于共享 `proof_view.js` / 文本写出器，超出本次允许范围。
3. **强制统一队列的 `3⇒8` 两步链。** `atomicOnly` 能找到 `bool.domino-partner-implication → bool.anchored-cover`。它比默认入口多一步，当前写出器直接报不支持；即使补上写出，审计也因蕴含算子拒绝。它不适合作为 r12 的默认生产答案。
4. **改走 r11 的 `7⇒8` 路径。** 格 `12` 已邻接固定雷 `17`，所以 `7` 的唯一可行搭档是 `8`；把它与 `anchored-cover` 组合也能通过形式校验。它没有使用新几何或新数字线索，但比默认单步多依赖格 `17`，并且同样落在不可写出的 v2 蕴含卡上。
5. **改选旧候选 `domino-clue-cap-mine`。** `createLocalRules(ctx).clueCapCandidates(facts)` 也能推出 `8` 雷，但返回的见证为 `explainable:false`。卡面退回“按这些配对限制逐格计入……最多只能容纳”这类读者无法逐步核对的抽象说明，并被审计列为未知算子；它不能当作可读证明。
6. **直接使用已知雷搭档算子。** 根状态的固定雷 `0、1` 已互为搭档，固定雷 `17` 的未知正交邻格有 `12、18、22` 三格，没有一个未配对固定雷只剩唯一可选搭档，因此 `domino-partner-mine` 不能直接推出 `8`。`domino-shared-partner-safe` 的结论方向是安全格，也不能把本步目标 `8` 判雷。
7. **新增一个按 r12 形状命名的组合算子。** 它只是把现有的“唯一搭档关系”和“线索还缺的雷”重新打包，既没有新增数学关系，又违反通用命题和原子算子要求；默认单步已经足够，新增专用算子不会改善当前文字问题。
8. **只做普通计数而不读配对关系。** 线索 `2=3` 只给出 `{3,7,8}` 还缺两颗雷；没有 `3`、`7` 必须带出 `8` 的配对关系时，把两颗雷放在 `3` 和 `7` 并不受这条线索排除。因此纯计数不能单独定出 `8`。

## 复现与边界

- 独立样例 `hint-tool/pattern_cases/d5-9834-r12.js` 只调用默认 `P.proveHint`，断言目标依赖链是单步 `domino-unique-exit-mine`，并断言 `proof.total === null`、`proof.clues` 只有 `{cell:2,value:3}`。
- `node hint-tool/check_pattern.js d5-9834-r12` 用公共 `verifyProof` 重放默认生产入口生成的证书；它检查形式依赖链，不代替对共享文案的文字质量检查。
- `scan_proof_audit.auditProof` 对当前默认证书仍报告 `text-refutation-detected`；对临时替换为 A/B/C 正文的同一证书报告 `verified-simple-candidate`。
- 本次只新增研究文档和独立 pattern case。未改共享核心、render 或 view 文件，未提交。

## 父代理接入复核

父代理已在公共 `dominoUniqueExitMine` 正文应用正向两格覆盖解释，实际默认生产单卡、公共重放和代表命令通过；不再使用“目标为空”反设或“名额”。没有改变这条定理的接受条件。
