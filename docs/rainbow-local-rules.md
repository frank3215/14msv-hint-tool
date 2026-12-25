# 逐线索局部规则 V/X（rainbow-x-v）

## 范围

本轮只在每条线索自己的 `rule` 上解释两种普通雷数规则：

- `V`：普通八邻计数；`rawGlyph` 可选 `o`/`O`。
- `X`：大十字线计数，横竖各延伸到两格（`reach: 2`，线索格自身安全，不参与雷数）；`rawGlyph` 可选 `z`/`Z`。

规则对象必须显式写成 `{ scope: 'clue', code, ... }`。全盘开关（`multi`/`liar`/`wall`/`cross`/`cancellation`/`p`/`e` 等）不能代替逐线索 `rule`；缺失 `rule`、混入其它局部规则或全盘开关、读数超出规则范围、与盘面已翻开数字/已知雷/未知格不符，都会明确拒绝，且不会退回普通 V 解释。

## 轻量编译模块

`hint-tool/local_clue_rules.js` 只依赖 `engine.js` 与 `proof_core.js`，负责：

- `normalizeLocalRule`：严格规范化 V/X 规则并校验 `scope`、`code`、`rawGlyph`、`reach`。
- `compileLocalEvidence`：校验最小 `evidence` 中每条线索的 `rule`/`source`/`evidenceIndex` 身份、盘面显示读数、读数上限、线索格安全事实、已知雷与未知格相容性，并生成授权元数据 `clues`（含 `rule`、`source`、`evidenceIndex`、`geometry`、`reading`）。不缓存或发布布尔结论。
- `deriveSourceFact`：从 `ctx.localClues` 的规则几何与当前状态直接计算唯一一条未知格 `exact` 普通雷数（只数当前未知格，扣去范围内当前已知雷）；不做 DP，也不顺手发布所有 `bool`。
- `compileLocalProofMetadata`：从 `proof.evidence` 重新编译并逐字段比对 `proof.clues`（以及可选 `proof.localClues`），确保证明元数据与最小证据一致。

## 公共证明路径

- `proof_operators.js` 注册并导出原子算子 `local.clue-source`（schema 与实现 `localClueSourceOperator`）。它的检查只从 `ctx.localClues` 与当前状态重算，拒绝普通 `ctx.clues` 读取局部 X；步骤参数保存完整编译线索身份（含 `rule`/`source`），每条源步骤只发布一条 `count/exact` 未知格结论。
- 默认 `Certificate` runtime（`proof_certificate.js`）在默认公共 registry 上挂载该算子（`Composition.registry` 本身按写入范围保持未改），`verifyProof` 对带逐线索元数据的证明使用同一编译授权构造 `ctx.clues = []`、`ctx.localClues = compiled.clues`、`ctx.adj = buildAdj(N)`（真正八邻），再走原有 `replayNodeAt` 重放；不另建第二套 verify。旧的无 `rule` 证明入口保持原路径。
- `proof_search.js` 的 `proveHint` 检测 `evidence.clue.rule` 或显式 `mixed`/`rainbow` 标志后，走公共 `Cases.generateProof` 与默认 runtime registry 服务，输出保留最小 `evidence` 与编译 `clues` 的 v2 证明；普通无 `rule` 输入仍走旧入口。
- 图卡通过 `proof_render.js` 的最薄分派进入 `proof_local_clue_view.js`，使用共享 `ProofWriter`。源卡写清规则、盘面读数、范围内已知雷与当前未知格；交集卡写出共同格、独有格和结论成立的原因。只有一个独有格且两组均为精确雷数时，直接比较两条线索共同看到的雷与独有格；其余情形保留完整的交集说明。单格字母与群组色区跨卡保持一致。图卡重放完整 trace/claims/target，并核对原始 `input` 的最小证据、规则/来源、盘面与目标。
- 局部图卡在编译元数据或重放之前复用 `UniqueIntersectionChainView.validateClaimsContainers`，拒绝藏在元数据里的额外 `claims`。已校验的全空或全雷格组立即在该卡上画出雷空，并延续到后卡；前卡不提前使用，原始证书仍只发布格组计数。

## 样例

- `hint-tool/pattern_cases/rainbow-x-v.js`：4×4 原例；X 线索 (0,1)=2 与 V 线索 (0,2)=1 合用推出目标 (2,1) 为雷。
- `hint-tool/pattern_cases/rainbow-x-v-promoted.js`：5×5 推广；内部 X 线索与边界 V 线索合用推出目标 (3,1) 为雷；交换规则或改变任一读数后目标不再成立。
- `hint-tool/pattern_cases/rainbow-x-v-flag.js`：已知旗条件例（非旋转）；(0,3) 已知雷同时落在两条线索读取范围内，X 显示 2 扣去 1 颗已知雷后未知格 `{5,9}` 恰有 1 颗雷，V 显示 1 扣去同 1 颗已知雷后 `{5}` 为 0 颗雷，两者合用推出目标 (2,1) 为雷。

## 一条窄验收

```bash
node hint-tool/test_local_clue_rules.js
```

该命令覆盖三条样例的 `P.proveHint → P.verifyProof → P.renderProofText/Html`、删除任一 clue/交换规则/改读数/反向目标反例、已知旗源计数差异、缺失/混入/越界/不支持规则拒绝、证明元数据与证据不一致拒绝、移除关键授权后相同源步骤被拒绝、图卡输入绑定与同组同色检查，以及旧无 `rule` 入口保持。

## 浏览器加载顺序（供父级统一接入）

新增全局模块需按以下顺序早于既有依赖加载：

1. `hint-tool/local_clue_rules.js`（`HintLocalClueRules`）
2. `hint-tool/proof_local_clue_view.js`（`HintProofLocalClueView`，依赖 `HintProofCore`、`HintProofView`、`HintProofCertificate`、`HintProofComposition`、`HintLocalClueRules`、`HintProofUniqueIntersectionChainView`）

既有 `proof_operators.js`、`proof_certificate.js`、`proof_search.js`、`proof_render.js` 已把新全局加入 UMD 参数；`proof_local_clue_view.js` 须在 `proof_render.js` 之前加载。
