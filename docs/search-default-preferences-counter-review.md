# `proof_search` 默认人类偏好补丁独立复核

复核对象是独立工作树 `/home/cgf/文档/GitHub/14msv-hint-tool-proof-scan` 中 `hint-tool/proof_search.js` 相对 `HEAD`（`288a532039bcd5481cf437fb57d54e840f0e8977`）的差异，共增加 19 行、删除 7 行。复核只读取当前生产代码与已有样例，没有修改生产文件或 fixtures，也没有提交。

## 结论

补丁有必要，主路径正确，可以保留。`HEAD` 在不传 `preferences` 时把 `requested` 设为空，`methodTraits` 的 `unmet` 恒为空，比较器中的 `avoidRefutation` 修正也关闭，因此所谓“无选项默认”完全没有人类可读性排序。B7 原盘在 `HEAD` 下会凭一步 `bool.count-combination` 的较少论据数胜出，公共审计会把它标成 `avoidArithmetic`。补丁让无偏好调用按网页与命令行已有的五项默认值比较候选，B7 因而改选四步定性链。

五项默认值与 `first_proof.js:13-14` 一致，也与 `index.html:2758-2773`、`index-friendly.html:2764-2779` 的首次打开展示一致。`excludeMisc` 与 `forceRefutation` 在网页中默认关闭，不影响五项排序值。无 `localStorage` 旧设置时，浏览器、`first_proof.js` 和不传偏好的公共入口使用的是同一组人类可读性偏好。

显式偏好没有被隐式默认覆盖。`preferenceSnapshot = requested || comparedPreferences` 使任何显式对象都走规范化后的 `requested`，包括空对象 `{}`。`forceRefutation:true` 仍在构造 `requested` 后把 `avoidRefutation` 改为 `false`，候选过滤与强制反证失败提示也继续只读 `requested`。

没有新增可变全局状态、搜索约束、算子或数值预算。新增状态只是每次 `searchProof` 调用内的 `preferenceSnapshot` 和原有局部 `WeakMap`。候选排序也没有因为 `unmet` 非空而删除候选，全部候选仍按排序后的顺序逐一公共校验，首个通过者作为回退。删去 B7 必要线索 37 后，公共入口仍返回 `ok:false` 与“证据无法推出该结论”。

有两个实际限制需要保留在解释中。第一，“无偏好与网页默认一致”目前只在候选比较层成立，若干候选生成门仍读取 `requested`。第二，B7 选中四步证法后，`argumentCost(root)=5` 会触发原有 `discoverUnified`，使无选项 B7 从约 30–80 ms 增到约 0.9–1.0 s，并耗尽该统一搜索的 500000 work 预算。

## 逐项正确性

### 隐式偏好与网页、`first_proof.js` 的选择一致

`proof_search.js:24-33` 的五项值与浏览器控件默认值和 `first_proof.js` 传参逐项相同。`proof_search.js:256-264` 只在 `proofPreferences == null` 时使用常量。`proof_search.js:317-337` 用它解释 `bool.count-combination` 的呈现样式，`proof_search.js:1313-1320` 用它生成 `unmet` 并比较候选。

B7 原盘的无选项、`first_proof.js` 默认五项和网页默认七项实测如下。三者选中的根步骤完全一致，区别只在调用方是否要求写回 `proof.selection`。

| 调用 | 根步骤 | `selection.unmet` |
| --- | --- | --- |
| `P.proveHint(input)` | `remainder → sum → remainder → remainder` | 不输出 `selection` |
| `alternatives:true` 加五项默认偏好 | 同上 | `[]` |
| `alternatives:true` 加网页七项默认对象 | 同上 | `[]` |

D5 的现有诊断入口 `node hint-tool/pattern_cases/d5-9834-r13-diagnostic.js` 也给出 `normal` 与 `preferred` 相同的 11 条重放步骤，二者均为 `mode:"direct"`、`verified:true`、`assumptions:0`、`clueCells:[13]`、`total:null`。在相同的 `alternatives` 值下，`c5-7374-r10` 原盘和 T6 推广盘的显式五项偏好与隐式排序也选中同一算子序列。

### 显式偏好和强制反证保留

对 B7 原盘逐项比较 `HEAD` 与当前 `proof_search.js`，以下显式输入的返回证法均逐字一致：`{}`、`{avoidRefutation:true}`、`{avoidRefutation:false}`、`{avoidAttention:false}`、`{avoidArithmetic:false}`、`{avoidImplications:false}`、`{avoidCases:false}`、`{forceRefutation:false}`、网页默认对象、五项默认对象。

其中两项结果能直接说明显式对象没有被隐式默认污染：

- 显式 `{}` 仍选一步 `bool.count-combination`，`selection.preferences` 为三项基础偏好全 `false`。若隐式默认被合入显式对象，这里会错误地改选四步链。
- 显式 `{avoidArithmetic:false}` 仍选一步 `bool.count-combination`。显式网页默认对象则选四步定性链。

在 B7 原盘上调用 `{forceRefutation:true, avoidRefutation:true}`，当前结果与 `HEAD` 相同：返回已通过公共校验的非直接证明，`selection.preferences.forceRefutation` 为 `true`，`avoidRefutation` 被规范化为 `false`。相关 D 盘 `d12` 上，强制反证同样返回 `root.direct === false` 且公共校验通过。

### 候选比较、trace trait 与回退

`methodTraits` 只在比较层使用 `preferenceSnapshot`。`proof_search.js:1352-1359` 的硬过滤仍只服从 `requested.forceRefutation`，不检查隐式 `unmet`。因此没有“只要偏好未满足就丢弃最后候选”的路径。`unifiedFallback` 和缺证错误路径没有被本次补丁改动。

`argumentCost` 新增的是执行完原有 `verifyProof` 后遍历已校验 trace。它不重复验证，不再启动搜索。每个候选节点最多遍历一次，结果记入本次调用自己的 `argumentCosts` 与 `displayTraits`。`Composition.combinationStyle` 只读取传入的偏好、trace 条目和上下文，没有写盘面、注册表或模块状态。

常量由 `Object.freeze` 保护，五项都是原始布尔值。`displayCosts`、`argumentCosts`、`displayTraits`、`pruned` 都是 `searchProof` 内局部对象，多次调用之间没有共享缓存或随机状态。本次补丁没有新增时间或工作量上限，也没有改变任何已有预算值。

## 具体风险和实证

### 排序默认一致，候选生成门仍不完全一致

`preferenceSnapshot` 只接到 `argumentCost`、`methodTraits`、`compareMethods`。下列分支仍直接读取 `requested`，所以在没有显式对象时不会采用隐式 `true`：

- `proof_search.js:398` 的 `cellCases` 是否把目标格排除在分类枢轴外，读取 `requested?.avoidRefutation`。
- `proof_search.js:1278-1281` 的长直接证法改写为局部接力，读取 `requested?.avoidAttention`。
- `proof_search.js:1324-1328` 是否加入 `outside-detour`、`outside-corner-majority` 和 `side-coverage`，读取 `requested?.avoidRefutation`、`requested?.avoidImplications`。
- `proof_search.js:1330-1344` 的分类自由路径和分类候选池读取 `requested?.avoidCases`。

因此“无选项”和“显式五项默认”比较的是同一把尺子，候选池却未必相同。潜在输入类是同时启用 `[T]` 与特殊读数规则的盘面，因为 `proof_search.js:1278` 的局部接力改写不排除 `specialClues`，而 `proof_search.js:1336` 的统一接力候选会在 `specialClues` 时跳过。另一类是只在显式偏好下向池中加入上述 `[O]` 候选或分类候选的盘面。现有 `overlap-detour`、`overlap-side-coverage` 与 T6 样例没有复现选择差异，说明常见路径仍有别的入口生成相同候选。这里的风险是入口条件不一致，尚未发现错误证明或已发生的错选。

若产品要求“无选项与网页默认在所有分支严格等价”，应把用于门控的有效偏好也统一到一个对象。若目标只是让无选项比较与网页默认比较采用同一标准，当前补丁已经满足，只需把代码注释与报告措辞限定在排序层，避免把“默认相同”理解成全部候选生成路径相同。

### B7 的运行时间增加到约 1 秒

在同一个 Node 进程里交替调用 `HEAD` 与当前无选项 B7，三次结果为：

| 版本 | 墙钟时间 | `proof.stats.ms` | `argumentCost` | 是否执行 `discoverUnified` |
| --- | --- | --- | --- | --- |
| `HEAD` | 83、37、32 ms | 82、36、32 | 1 | 否 |
| 当前 | 922、891、874 ms | 920、890、874 | 5 | 是 |

额外时间不是新增的 trace trait 遍历本身造成。B7 新选中的四步直接证法使 `argumentCost(root)` 从 1 变为 5，满足 `proof_search.js:1395-1397` 的 `argumentCost(root)>1`，于是进入已有的 `discoverUnified`。实测其 `unifiedSearch` 首条记录停止原因为 `total-budget`，`workLeft:0`、`checksLeft:6912`，最终仍保留四步直接证法。小盘的额外 trace 遍历很小，例如 C5 原盘预热后的五次调用差异约 0.5–1 ms。

这条路径没有突破原有限额，也没有改变最终证明。它属于选择更可读证法带来的真实成本。本轮决定保留这次统一搜索，以维持继续寻找更好证法的深度，并将 B7 约 1 秒的额外成本记录为已知开销。

### B7 的 `check_pattern` wrapper 已修复并通过复验

`hint-tool/check_pattern.js` 的约定是：样例 `find` 调用生产发现入口并返回根节点，公共包装器负责 `verifyProof`、目标依赖链 `uses`、可选步数上限和单点前提移除拒绝。首次审核时，`b7-8503-r5-long-default.js` 的 `find` 曾转调包含旧图卡标题、`Audit` 与 `RelayView` 断言的 `proveDefault()`，因此在公共 writer 更新后失败。

最新 B support 与推广样例已经修复：`find` 与 `findPromoted` 调用生产搜索并只返回根节点，图卡、审计和必要性检查移到独立支持入口。复验命令 `node hint-tool/check_pattern.js b7-8503-r5-long-default b7-8503-r5-long-default-promoted` 当前两项均通过，目标依赖链都是 `remainder`，耗时分别为 970 ms 与 727 ms。首次审核记录的标题失配已不再存在。

修复后的 wrapper 也保留了原评价要求：`check_pattern` 负责公共重放、真实目标依赖、步数上限与前提删除拒绝，支持脚本另行核对三张图卡、审计和三条线索必要性。原盘和推广盘都从同一生产入口自行找到四步证法，没有手填证书。

## 少量代表验证

本次只运行已有代表入口，没有重跑全量关卡或浏览器回归。

| 命令或探针 | 实际结果 |
| --- | --- |
| `node hint-tool/pattern_cases/d5-9834-r13-diagnostic.js` | 通过。无选项与网页出厂偏好均为同一 11 步直接证明，最小线索 `[13]`、`total:null`。 |
| `node hint-tool/check_pattern.js c6-7160-r19-promoted` | 通过。`clue-unit → source → bool.conn-single-connector-safe`，前提移除拒绝通过。 |
| `node hint-tool/check_pattern.js d5-9834-r13-promoted-count` | 通过。默认生产入口返回 11 步目标依赖链，前提删除拒绝通过。 |
| `node hint-tool/check_pattern.js overlap-detour overlap-side-coverage` | 两者通过。无选项与显式默认偏好的根算子序列相同。 |
| `node hint-tool/check_pattern.js b7-8503-r5-long-default b7-8503-r5-long-default-promoted` | 两者通过。最新 wrapper 已把生产根节点与图卡断言分开。 |
| B7 无选项与显式默认探针 | 三者均返回 `remainder → sum → remainder → remainder`，公共校验通过。 |
| B7 `checkRelatedDAndGuards()` | D 盘无选项为直接证明，强制反证为已验证的非直接证明，删去线索 37 后 `ok:false`。 |

另外确认了两个当前失败不是本补丁相对 `HEAD` 引入的：`c6-12671-r6-promoted` 的 `find` 仍要求默认入口选直接证明，`c5-7374-r10` 的推广盘仍要求旧三算子链。用当前依赖加载 `HEAD:proof_search.js` 得到与当前相同的失败结果，因此它们属于其他并行改动后的 fixture/断言失配，不应归因于默认偏好补丁。

本次补丁以较小范围修复了无选项排序缺口，显式偏好、强制反证和回退路径都保留，没有引入全局状态或新预算。当前实现仍把隐式默认放在比较层，未覆盖所有候选生成门。B7 会因新选中的四步证法执行已有的统一搜索，约 1 秒的耗时作为保留搜索深度的已知成本。B7 的最新 wrapper、原盘与推广样例现已通过标准 `check_pattern` 复验。
