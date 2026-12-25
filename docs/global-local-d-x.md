# 全盘 `[D]` 与逐线索 `X` 接力（窄实现）

## 授权边界

- 局部规则仍只允许逐线索 `V`/`X`：每条线索的 `rule` 必须显式 `scope:'clue'`，读取参数/来源/真实 `evidenceIndex` 保留在该线索自身元数据中；`clues` 只包含局部来源，不包含全局 `[D]`。
- 全局 `[D]` 只在最小 `evidence` 显式包含 `{kind:'domino'}` 时授权。`input.domino` 缺省可由该证据项推导；显式 `domino:true` 而 evidence 无 D、或显式 `domino:false` 而 evidence 有 D，均明确拒绝。
- 其它全局开关（`multi/liar/wall/cross/cancellation/p/e/conn/outside/quad/triple/snake/balance`）、`total`、颜色/范围参数仍拒绝。`[D]` 不能塞进某条局部线索的 `rule` 或线索项字段。
- 输入与证明顶层禁止隐藏解/盘面字段：`truth`、`solution`、`solutionSummary`、`clueRows`、`proofBoard`；本模块不导入 `proofBoard`。
- `compileLocalEvidence` 保留原 evidence 顺序；混入全局 D 后，局部线索的 `evidenceIndex` 仍是原始数组索引（例如 `[D, X]` 的 X 为 1，`[X, D]` 的 X 为 0）。

## 证明与公共重放

- `compileLocalProofMetadata` 从 `proof.evidence` 重编译并逐字段核对 `proof.clues`/`proof.localClues`；`proof.domino` 与授权严格一致：evidence 有 D 时 `proof.domino` 必须为 `true`，无 D 时旧 V/X 证明保持无该字段或 `false`，伪造 `true` 拒绝。
- `proof_certificate.verifyProof` 的局部路径只依据编译授权构造 `ctx.domino`、`ctx.localClues`、`ctx.clues=[]`、`ctx.adj=八邻`，继续通过默认公共 runtime/registry 的现有 `replayNodeAt` 重放既有 D/count 算子；不新增第二套 verify。
- 现有公共搜索/重放组合为四步直接链：
  1. `local.clue-source` 发布一条未知格 `exact` 普通雷数；
  2. `count.domino-known-mine-contact-cap` 由已知雷发布至多一雷组；
  3. `bool.domino-partner-cover-safe` 推出共享搭档格为空；
  4. `count-fill`/`count.fill` 投影已知安全格并推出目标雷。

## 图卡

- 旧无 D 的 V/X 路径（相邻线索作差简文、source `count` 为 0/满时即时画雷空并保留后卡等）保持不变。
- 混合 `[D]` 路径单独严格重放完整 trace/claims/target/原始 input 绑定，保留公共 raw claims guard。仅接受上述生产链步骤；未支持步骤明确拒绝，不静默忽略。
- source 步骤仍只发布 `count`，不向原始 trace 添加布尔赋值；已校验的 source `count` 为 0/满时只在图卡上即时画雷/空并延续到后卡，不提前使用未来事实。
- 已知雷接触卡写明具体已知雷与相邻格；搭档覆盖卡写明目标、全部未知候选搭档、每条线索/已知雷得到的至多一雷组，以及每个候选为何不能与目标同时为雷；标题直接写结论，不使用“如果目标雷就……”式反证话术或“联立后必然”。
- 混合 D 链的色区按整条链实际 count/source/cover 组的几何统一划分为互不重叠的原子：只有多格原子使用固定色，单格始终用字母；三未知格样例自然使用 A/B/C/D 字母且不硬染色。同一组在多张卡中复用同一名称/颜色；不加入读者不可见引用或未来条件文本。
- 接触卡只说明“已知雷 D 与相邻格 C、B 不能同时为雷”的关系，不把仍未知的 C 说成已经配对；覆盖卡引用 exact1 源组时保留“恰有 1 颗雷，所以至多有 1 颗雷”；最终填格卡以既成事实正向写明“由第 3 步，B 为空；线索 ① 在 A、B 中恰有 1 颗雷，这一颗雷只能在 A，所以 A 是雷”，标题写“A 是雷”。

## 样例

- `hint-tool/pattern_cases/global-local-d-x.js`：4×4 最小盘，已知雷格 0、未知格 `{1,4,5}`，唯一可见数字格 9 是授权局部 X 线索；`[D]+X` 唯一解使格 1 为雷。
- `hint-tool/pattern_cases/global-local-d-x-promoted.js`：5×5 真推广（改变盘面尺寸、已知雷位置与阻塞条件、共享搭档格与内部 X 线索位置）；已知雷格 6 的可行搭档 `{1,7}`，共享格 2，X 线索看到 `{2,7}` 恰一雷，目标格 7 为雷；删 D 或删 X 目标都不成立。

运行 `node hint-tool/test_global_local_clue_rules.js`，从公共 `P.proveHint` 入口搜索、重放并生成两例图卡，同时检查规则授权和最小证据的绑定。
