# `[D]` 唯一可行搭档蕴含：第一阶段实现记录

## 当前状态

本项已完成独立模块、生产注册、统一队列接入、两网页脚本排序和标准样例。新增或负责的文件为：

- `hint-tool/proof_domino_implication.js`：不依赖其他证明模块的 checker、候选扫描与生成器。
- `hint-tool/pattern_cases/domino-partner-implication.js`：原盘标准 `board/find` 样例及阻断反例。
- `hint-tool/pattern_cases/domino-partner-implication-promoted.js`：五格容量推广标准样例及阻断反例。
- `hint-tool/pattern_cases/domino-partner-implication-known-candidate.js`：`X` 已邻接固定雷的独立边界检查。
- 生产挂接：`proof_composition.js`、`proof_operators.js`、`index.html`、`index-friendly.html`。
- 本记录。

`proof_algebra_view.js` 与 Wiki 不在本阶段改动范围内，网页图卡正文的接入情况见末尾“实际验收限度”。

## 命题与正确性

在解释为 `[D]` 的盘面中取一个未知格 `X`。若 `X` 没有正交相邻的固定雷，令 `R` 为 `X` 的未知正交邻格集合。删去 `R` 中所有还正交邻接某颗固定雷的候选；若剩下的可行格恰为 `Y`，发布单向关系：

> `X` 是雷 ⇒ `Y` 是雷。

预设 `X` 是雷。因为 `X` 正交相邻处没有固定雷，按 `[D]` 的“每颗雷恰有一个正交雷邻”，`X` 的搭档必须来自 `R`。设候选 `U` 还正交邻接固定雷 `V`；若 `U` 与 `X` 同为雷，`U` 就同时邻接 `X、V` 两颗雷，不能作为 `X` 的搭档。所以所有被删候选都不可能配对，唯一剩余的 `Y` 必须是雷。

这条推理只区分固定雷、已知安全格和未知格，不读取任何线索数字或总雷数。它只产生 `1⇒1`，不接受同格、反向或 `0⇒0`；候选为空、全部被挡或可行格不止一个时均不发布。

### 已知候选边界

“先排除 `X` 已有旗搭档”是必要条件，不能只过滤未知候选：

- `X` 自己若已邻接固定雷，那颗雷已经能够成为 `X` 的搭档，此时未知格中“只剩 `Y`”不成立，整条关系拒绝。
- 未知候选 `U` 若还邻接固定雷，则 `U` 被挡，不进入可行搭档集合；它邻接多颗固定雷时仍是一个被挡候选。
- 原始未知候选只有一个且无阻挡时，唯一性仍成立；规则不把候选数固定为两个或三个。
- 前件或后件已经定格、同格或不是单向 `1⇒1` 时拒绝。

`domino-partner-implication-known-candidate.js` 给出反例：`X=4` 已正交邻接固定雷 `1`，若错误地只看未知邻格，`7` 被固定雷 `6` 挡掉后会误以为只剩 `Y=5`。当前 checker 与生成器都拒绝这条伪唯一关系。

## 独立重算接口

`hint-tool/proof_domino_implication.js` 是 UMD 独立模块，checker 与生成器共用 `analyzeSource`：

- checker 只从证书声明的 `X、Y` 重算盘面，不采信候选表，不接受额外 `args`、前提或多条结论。
- 生成器逐个扫描未知格，用同一重算结果生成 v2 operator 候选；已有同作用域关系不会重复发布。
- `reads` 只记录支撑分析中已经确定为雷或安全的格值。线索格若出现在其中也只作为已知安全格，不读取数字含义。
- `inspect` 返回 `{when, then, raw, blocked, viable, reads}`；`blocked` 每项为 `{cell, blockers}`。拒绝时返回 `null`。

导出的 `check`、`generate`、`operator`、`operators` 可直接接入组合注册表；`proposition(X, Y)`、`inspect`、`candidates` 供正文与独立检查使用。

## 生产挂接

- `proof_composition.js` 在默认 `createRegistry()` 中注册 `bool.domino-partner-implication`，直接使用独立模块的 checker 与 generator。`extension.theories`、`extension.operators` 的合并逻辑保持不变，用户传入的 custom 扩展继续保留。
- 同一注册表增加 `bool.domino-shared-partner-safe` 的 v2 checker。它不复制搭档数学，而是调用现有 `proof_rules` 的 `capacityCandidates` 与 `verifyDerive` 重算；`rulesModule()` 延迟取得 Node 或浏览器中的现有规则模块。
- `proof_operators.js` 复用现有容量候选，只把 `domino-shared-partner-safe` 包装成 v2 原子步骤。`bool.domino-partner-implication` 的候选由 `registry.operators[*].generate` 自动进入统一队列，没有另加平行搜索，也没有修改搜索预算。
- `index.html` 与 `index-friendly.html` 都在 `proof_composition.js` 之前加载 `proof_domino_implication.js`，并把新脚本加入就绪与重载列表。本阶段未接入尚未就绪的 `[N]` 模块。

既有 Conn/Q 接入和 `proof_operators.js` 中 `clueInfo` 对 `ctx.cancellation || ctx.cross` 的守卫均保留。`proof_search.js` 不属于本项改动。

## 原盘、推广例与验收

一条命令验收原盘、推广盘及两个“移除关键阻挡雷”的负例：

```bash
node hint-tool/check_pattern.js domino-partner-implication domino-partner-implication-promoted
```

两样例都使用标准 `board/find` 格式。`find` 调用生产 `Prover.proveHint(..., { atomicOnly: true })`，只提供该盘的最小证据：一条线索加 `[D]`。公共 `checkPattern` 再用生产组合层重放整条证书。

| 项目 | 原盘 | 推广例 |
|---|---|---|
| 最小证据 | 线索 `2=3` 与 `[D]` | 线索 `11=4` 与 `[D]` |
| 源格 `X` | `7` | `17` |
| 原始未知正交候选 | `8、12` | `12、16、18` |
| 被挡候选与阻挡雷 | `12` 被固定雷 `17` 挡住 | `16` 被 `21` 挡住，`18` 被 `19` 挡住 |
| 唯一可行搭档 `Y` | `8` | `12` |
| 新关系 | `7雷⇒8雷` | `17雷⇒12雷` |
| 容量组 | `{3,7,8}` 还需两雷 | `{5,6,12,16,17}` 共五格需四雷 |

两盘都由同一关系得到三步直接链：

```text
bool.domino-partner-implication
→ bool.anchored-cover
→ bool.domino-shared-partner-safe
```

推广例改变了容量组长度、需求值、源格原始候选数和阻挡结构；`21` 与 `19` 两颗不同的固定雷都实际参与唯一性判断。原盘把固定雷 `17` 改为安全格、推广盘把直接阻挡候选 `16` 的固定雷 `21` 改为安全格后，新关系均被公共检查器拒绝。原盘另一个候选 `12` 重新可与 `8` 竞争，推广例即使仍有 `19` 挡着 `18`，`16` 也重新可行。

已知候选边界单独验收：

```bash
node hint-tool/pattern_cases/domino-partner-implication-known-candidate.js
```

## 正文接口与后续 Wiki

新关系卡可从 `DominoImplication.inspect(ctx, before, claim.prop)` 取得 `blocked` 与 `viable`，逐格说明哪些候选被哪颗固定雷挡住，标题直接写“`X` 是雷会带出 `Y` 是雷”。不需要读取线索数字。

当现有 `anchored-cover` 以两格覆盖目标与前件时，正文按其返回值 `covered` 组织成直接推导：

```text
这两格至少一雷；这两格中的雷都会带出 B，所以 B 有雷。
```

对应原盘是 `7、8` 两格至少一雷；若 `7` 是雷，新关系带出 `8` 是雷；若 `8` 已是雷，结论也已成立。正文按这层直接推导组织。`anchored-cover` 的两格结构与共享搭档的最终收束不需要新增形状算子。

后续正文渲染应在 `proof_algebra_view.js` 读取上述 `inspect` 与组合结果，并沿用 `proof_view.js` 的 `createProofWriter`、`implicationText`、`concludeCells` 等接口；共享搭档继续复用已有卡面。

未来新增 Wiki 条目从 `[D]` 的背景与盘面现象写起：先用一句话说明“每颗雷恰有一个正交雷邻”，并配可独立核对的示意盘。配图使用游戏原生的雷、空、问号加高亮，尽量不用字母，只描述现象与推理，不给操作建议。本轮未改 Wiki。

## 实际验收限度

- 已通过：标准单命令的原盘、推广盘三步直接证明与关键阻挡雷拒绝测试；已知候选边界；`node hint-tool/test_proof_composition.js`；四项现有多米诺定向回归。
- 已通过：`createRegistry({ operators: { ... } })` 的 custom 扩展与新 D 默认注册共存。
- 生产 `Prover.proveHint` 的普通路径在原盘选择新三步链；推广盘当前仍可能先选旧的五步多米诺链。两盘共用的标准样例因此显式使用 `atomicOnly: true`，让生产统一原子队列自行选出上述新链，没有增加预算或替搜索器指定算子组合。
- 尚未接入：`proof_algebra_view.js` 尚无新算子与两格 `anchored-cover` 的专用正文渲染，Wiki 也未新增条目。因此当前验收覆盖生产候选生成、组合注册、公共证书重放和标准 `find` 入口；网页图卡最终显示尚未验收。
- 当前共享工作树中 `node hint-tool/test_anchored_cover.js` 仍在 outside 路径选中 `bool.outside-corner-quota`，与 D 依赖链无关，本项未改动该路径。

## 父代理接入复核

父代理已补齐三个 v2 显示入口：唯一搭档关系、正向 anchored-cover、共享搭档排空。原盘和改变候选数的推广盘都从生产 atomicOnly 入口找到三步链，全文与 HTML 可生成，原盘实际图卡已核对。修复了显示上下文缺少 n 导致旧共享搭档生成器返回空的问题；校验器未变。默认推广排序仍可能采用旧链，自动审计仍需人工判定，不作全局蕴含算子白名单。
