# `[B]` 扫描、证明与复习接线

本轮已把 `[B]` 接入关卡选择、解码选项、扫描 worker 的精确证据输入、两页工具 UI、复习归档/证明与回放参数链。`review.js`/`replay.js` 同时补齐 D/N/X，并保持 P/E/S/B 及其他既有规则语义。父代理已经用提交 `e57ed28` 的独立快照启动四个原 B400 扫描进程（N=5/6/7/8 各一进程），当前实际参数为 `--round-timeout-ms 300000`；本写集没有启动、重启或停止这些进程，没有写入正式补充 manifest，也没有改写旧冻结树或外部扫描 trace。正式外部 B400 manifest 已由父代理/Lorentz 生成，本记录只做只读核对。

## 扫描入口和证据边界

- `scan_levels.js` 将 `B` 加入 `SCAN_RULES`、`ORDINARY_RULES` 和 `METADATA_RULE_CODES`。B 的原始记录仍使用普通 `O/Q/f/o/q` 线索，扫描 handle 使用普通 reader，元数据 `[B]` 映射为 `balance: true`。
- `scan_simple_direct.js` 注册 `B <-> balance`，支持 `--rules B` / `--rules balance`，并补充默认选项与帮助文本。
- `scan_worker.js` 将 `balance` 候选还原为 `{kind: 'balance'}`。`proveTarget` 只在当轮 `evidence` 含 `kind: 'balance'` 时写入 `balance: true`，`total` 也只在当轮 `evidence` 含 `kind: 'total'` 时传递。全盘 `options.balance` 或 `options.total` 不会偷加进证明输入。
- `game_clue_decoder.js` 从 `RUNNER_UNSUPPORTED_FLAGS` 移除了 `balance`，当前列表为空；`test_balance_engine.js` 中旧 runner-unsupported 断言已同步改为 `{ok: true, unsupported: [], errors: []}`。
- `hint_worker.js` 更新了 `importScripts`，加载 `balance_core.js`、新版 engine、theory、outside 和 IHS。

## 真实关卡和 manifest 核对

真实输入来自游戏已下载数据库 `/home/cgf/文档/GitHub/14msv-proof-scan-data/all_puzzles_dedup.txt`，SHA-256：

```text
2e729c6287bd1e4c421692c63dea1dc5f2c67543511cea2bf830cc03bc808fa5
```

按 `scan_levels.js` 原有的原生 normal 排序选择每尺寸 100 个无 `!` 的 B 关：

| 边长 | `[B]` 源记录 | normal 无 `!` 匹配 | 选中 | 首关 / 末关源行 |
| --- | ---: | ---: | ---: | --- |
| 5×5 | 300 | 100 | 100 | `[B]5x5-10-7172` line 70314 / `[B]5x5-10-12536` line 70290 |
| 6×6 | 300 | 100 | 100 | `[B]6x6-12-12996` line 69386 / `[B]6x6-12-8925` line 69490 |
| 7×7 | 300 | 100 | 100 | `[B]7x7-21-8958` line 69792 / `[B]7x7-21-11557` line 69610 |
| 8×8 | 300 | 100 | 100 | `[B]8x8-24-11190` line 69898 / `[B]8x8-24-9871` line 70128 |

共 400 个独立选中关卡，400 个名称和 400 个源数据行号均不重复，名称均不含 `!`。`test_scan_balance_integration.js` 逐盘核对 400 份 truth、初始 `rows`、完整 `clueRows` 和 decoder 选项，并确认权威 loader 不向扫描 handle 泄漏 truth 或 clueRows。

当前 `Levels.buildManifest()` 为 15 条规则、60 组、6000 关（14 个变体 + V）。既有冻结 manifest `/home/cgf/文档/GitHub/14msv-proof-scan-data/scan_manifest.json` 保持 11 条规则、44 组、4400 关，SHA-256 仍为：

```text
7ae5f34b20708270815cf499e49c6c386a47c7fc590f59c0850ff3a7502a6ee7
```

父代理/Lorentz 已生成的正式外部 B400 manifest 是 `/home/cgf/文档/GitHub/14msv-proof-scan-data/scan_manifest_b_supplemental.json`，SHA-256 为：

```text
bdff800f8ec797d755bb6018d5f9d5f29aebb3ce22f4ce266d74dfa8027a3128
```

该文件包含 4 组、400 个关卡，本写集只读核对并调用 `Levels.loadManifest` 得到 4 组/400 关且全部 `complete`；没有由本写集创建或改写该正式 manifest。

未批量修改写死规则总数的旧测试。P/E/S 专项沿用各自 manifest；新增 B 专项只检查 `expectedGroupCount === Levels.SCAN_RULES.length * 4`，不硬编码 60。

## 两页 UI、依赖顺序与复习

`index.html` 与 `index-friendly.html` 同步加入：

- B 按钮、规则选择、识别 letter map、约束列表与取消开关、`syncHintBoard` 的 `BALANCE 1`、IHS/Blob worker 的 `balance` 参数、evidence token 解析和规则条。
- 证据到证明输入的精确转换：`gatherProofInput`、手动证明和复习证明只根据当轮 `evidence` 决定 `balance`；即使全盘规则仍有 B，当轮 evidence 删除 B 后，证明输入也不携带 B。未出现在 evidence 中的总雷数不传入证明。
- 见证盘面通过 `HintBalanceCore.check` 显示 `[B] 行列平衡` 是否满足。
- `reviewSnapshot` 保存完整规则显示 `variant`（D/N/X/P/E/S/B 及其他规则，而不只 P/E/S/B），并保存 `useDomino`、`useCancellation`、`useCross`、`coloring`、`reach`、`useP`、`useE`、`useSnake`、`useBalance` 和 `useTotal`。这些 `use*` 均由当轮 proof evidence 计算，不从全盘规则条伪造。
- `openReviewProblem` 恢复 D/N/X 规则及 `coloring`/`reach`，两页复习证明只使用归档重建出的当轮 evidence。

两页的证明脚本依赖顺序包含：

1. `proof_color_difference.js?v=1`
2. `proof_count_difference.js?v=1`
3. `proof_balance_difference_recipes.js?v=1`
4. `proof_balance_count_source.js?v=1`
5. `proof_composition.js?v=32`
6. `proof_certificate.js?v=51`
7. `proof_search.js?v=94`
8. `proof_balance_count_view.js?v=1`
9. `proof_balance_line_fill_view.js?v=1`
10. `proof_conn_capacity_partition_view.js?v=1`
11. `proof_algebra_view.js?v=144`
12. `proof_clue_overlap_unit_view.js?v=1`
13. `proof_render.js?v=102`

Recipes 位于 CountDifference 和 ColorDifference 之后、BalanceCountSource 之前；BalanceCountSource 位于 composition 之前。C 的容量分区视图在 algebra 之前；B 的 `HintProofBalanceLineFillView` 位于 algebra 之前且保留 `HintProofBalanceCountView`，algebra 优先尝试 LineFillView 渲染；`HintProofClueOverlapUnitView` 位于 `proofRenderScript` 之前，并由启动检查确认上述 view 的 `render` 可用。两页同时更新 `replay.js?v=14`、`review.js?v=11`、`proof_algebra_view.js?v=144` 和 `proof_render.js?v=102` 缓存参数。本写集未改共享证明、代数、审计或渲染源码。

## 实际验收结果

Node 专项实际通过：

- `node hint-tool/test_balance_engine.js`：B core/CNF 自检；真实 normal B 的 N=5/6/7/8 各 100 个候选，400 份 truth 全通过；真实首关 `[B]5x5-10-7172` 的 native `#1` 为 `cell=0(value=1)`、cost 2、evidence `clue:10:2 + balance`。
- `node hint-tool/test_scan_balance_integration.js`：真实 `all_puzzles_dedup.txt` 的 N=5/6/7/8 各 100 个独立无 `!` 关卡；400 盘 decoder 选项与 truth；worker 在空 evidence、仅 clue evidence、全盘 `options.balance`/`options.total` 存在时仍严格按 evidence 过滤 `balance`/`total`；旧冻结 manifest hash 未变；review 按需生成 variant 名称而不预建指数表；P/E 归档缺少 `useP`/`useE` 时只保留显示 variant，不把规则注入证据；并检查 D/N/X/P/E/S/B variant、evidence-only 重建、ML=13 / E=13 / N=8 / X=9 / P=4 / M=12 / L=9 guard 与紧凑简化拒绝。
- `node hint-tool/test_proof_balance_difference_recipes.js`：原盘 B-default 8 steps、1506 ms、public replay ok；推广盘 B-default 7 steps、1062 ms、public replay ok，`publicReplay: true`。
- `node hint-tool/test_replay_rules.js`：通用回放参数与规则能力拒绝路径通过。
- `node hint-tool/test_game_clue_decoder_e.js`：4 个真实 E 关与合成检查通过；normal 单字符读数最大 13，拒绝 15。

Chrome/Playwright 两页实际结果（`index.html` 与 `index-friendly.html` 均通过）：

- 启动检查通过：Recipes、BalanceCountSource、BalanceCountView、BalanceLineFillView、ConnCapacityPartitionView、ClueOverlapUnitView 均存在且 `render` 可调用；脚本顺序和缓存版本正确（Algebra `v=144`、Render `v=102`）；页面错误 0。
- 历史归档中没有 `variant` 字段、只有 `domino/useDomino`、`cancellation/useCancellation` 或 `cross/useCross` 的记录，复习列表分别恢复为 `N`、`X`、`DB`、`B`，不再降为 `V`。打开原盘后规则条保留 `cancellation`、`cross`、`domino`/`balance`。
- 两页逐轮 evidence 捕获：已应用提示分支在全盘存在 N/X/P/E/DB/total、但当轮 evidence 只有 clue 时，只向 prover 传 clue，对应规则开关均关闭且不带 total。证据局部带 N/X/P/E 时正确传递 N `coloring:'checker'`、X `shape:'plus-line', reach:3` 与 P/E marker；DB active 传 domino+balance；B unused 只传 clue。手动证明分支仍按用户当前启用的 constraints 生成，并保留 clue 局部 reading flag；所有捕获均无未授权 `total`。
- 两页 `reviewSnapshot` 实写核验：N 记录保存 `variant:'N', useCancellation:true, coloring:'checker'`；X 保存 `variant:'X', useCross:true, reach:2`；DB 保存 `variant:'DB', useDomino:true, useBalance:true`。
- 真实 5×5 默认 B `#1`：两页均显示 `(3,1)=2 + [B] 行列平衡 → (1,1) 必为雷`（cost 2）。送入 prover 的输入恰好是 evidence `[{kind:'clue',cell:10,value:2},{kind:'balance'}]`、`balance:true`、无 `total`。两页均显示 `展开 8 步 · 0 个显式证明分支`、3 张 `.pstep` 卡，形式化校验通过；自动归档得到 `variant:'B', useBalance:true, useTotal:false, clues:[10]`。
- 简化入口对含 D/N/X/P/E/S/B 的归档在创建 `review_model.js` Worker 前即拒绝；浏览器强制打开隐藏的“仅显示简化盘面”后，N 归档创建 Worker 数为 0，页面显示不能删除行列，页面错误 0。

## 复习与回放规则细节

`review.js` 已补：

- `ruleNames`、`variants`、`variantOfRules` 覆盖 C/O/Q/M/L/W/T/D/N/X/P/E/S/B，显示名包括 `[D] 多米诺`、`[N] 相消`、`[X] 十字线`、`[P] 墙 2`、`[E] 山洞`、`[S] 蛇`、`[B] 行列平衡`，并拒绝实际互斥的组合（P/E 不能与其他数字读法混用，W/N/X/D 的已有 guard 保持）。
- `normalizedVariant` 可从 variant 字符串、`domino/useDomino`、`cancellation/useCancellation`、`cross/useCross`、P/E/S/B 及 evidence kind 恢复显示 variant。
- 归档读取按真实规则限制读数：W 不限；E 13；P 4；X 9；N 8；其余使用原式 `(M ? 12 : 8) + Number(L)`，所以 M=12、L=9、ML=13。E 分支先于 ML，不从 ML 公式误降 E13。
- 归档 evidence 只从 `use*`/当轮使用标记重建；全盘 variant 中有 D/N/X/B 但未出现在当轮 evidence 时，不把规则添回证明输入。N 的 `coloring` 仅接受 `checker`，X 的 `reach` 必须是合法正整数。
- `compactBlocked`/`canSimplify`/`compactProofProblem` 对 D/N/X/P/E/S/B 一律拒绝紧凑简化和简化 Worker；同时检查 variant、规则字段和 evidence 内嵌标记。`startSimplify` 传入 Worker 的规则仍来自当轮 evidence，支持的 C/O/Q/T/total 等既有语义保持不变；`review_model.js` 的复杂简化机制未改。

`replay.js` 已补：

- `levelRules` 可解析并返回 D/N/X/P/E/S/B 等全部规则，`ruleOptions` 通过 `HintEngine.ruleFlags` 传给原求解入口；一步证明的 evidence 按当前规则加入 `domino`、`cancellation`（带 checker）、`cross`（带 plus-line/reach）及 P/E/S/B，并保留 E 的 10–13 读数。
- `templates.js` 未修改，没有凭空制造 D/N/X/P/E/S/B 的真实字形。`replay.js` 的匹配列表已能消费真实字形，但内置模板仍缺这些字符的真实 OCR 样本；截图 OCR 自动识别这些字母仍未完成，不能把回放接线当作全部字母端到端完成。

## 冻结输入核对与当前扫描状态

本写集只读核对正式外部 manifest，不重新生成：

```bash
sha256sum \
  /home/cgf/文档/GitHub/14msv-proof-scan-data/all_puzzles_dedup.txt \
  /home/cgf/文档/GitHub/14msv-proof-scan-data/scan_manifest.json \
  /home/cgf/文档/GitHub/14msv-proof-scan-data/scan_manifest_b_supplemental.json
node - <<'NODE'
const Levels = require('./hint-tool/scan_levels');
const m = Levels.loadManifest('/home/cgf/文档/GitHub/14msv-proof-scan-data/scan_manifest_b_supplemental.json');
if (m.groups.length !== 4 || m.groups.some(g => g.count !== 100 || !g.complete) ||
    m.groups.reduce((n, g) => n + g.puzzles.length, 0) !== 400)
  throw new Error('B manifest load check failed');
console.log('B manifest: 4 groups / 400 puzzles / complete');
NODE
```

父代理已经用提交 `e57ed28` 生成的外部快照 `/home/cgf/文档/GitHub/14msv-proof-scan-data/b-scan-source-e57ed28` 启动了四个原扫描进程。实际运行参数均为 `--manifest /home/cgf/文档/GitHub/14msv-proof-scan-data/scan_manifest_b_supplemental.json --rules B --safe-apply reveal --round-timeout-ms 300000`；四个进程分别使用 `--sizes 5/6/7/8`，并把结果写到 `/home/cgf/文档/GitHub/14msv-proof-scan-data/b-scan-e57ed28/B-{5,6,7,8}`。运行记录在 `/home/cgf/文档/GitHub/14msv-proof-scan-data/b-scan-e57ed28/run-meta.json`。

本写集没有启动、重启或停止上述四进程，当前也没有另行执行新的 B400 扫描。它们运行在父代理的独立 `e57ed28` 快照中，本工作树后续的 UI/review 接线和文档修正不会改动其源码快照、输出目录、旧冻结树或外部扫描 trace。是否补扫或重扫由父代理在共享证明、UI、audit 审核冻结后统一决定。
