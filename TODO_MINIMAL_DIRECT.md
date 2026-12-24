# TODO：补齐最小证据下的简单直接证明

验收口径与事实依据见 [SPEC_MINIMAL_DIRECT.md](SPEC_MINIMAL_DIRECT.md)。
所有工作在该审计 worktree 内完成，不触碰主仓库未提交的 conn-gate 改动。
经子代理审核后，路线由“局部排法共同结论”改为“计数组合直接推导”，因为
`count.local-layout` 在偏好语义中属于枚举（`proof_search.js` 的 `enumerates`）。

- [x] **T1 计数组合直接证明规划器（核心）**
  - `proof_operators.js` 新增 `combinationCandidates`：从当前状态的局部线索/三连/已有
    bound 构造前提池，调用 `comparisonBounds` 生成必要中间上界前缀，用有界 DFS 搜索
    带系数组合并交给 `Composition.combineCounts` 判定；必要时迭代推出局部强制中间格，
    把实际使用的步骤合成一个自包含候选提交。
  - 仅在普通三连、根作用域、非 outside/quad/conn/domino/cross/cancellation 下运行，
    避免拖慢其它变体搜索；不新增算子、不改 `localLayouts` 上限。

- [x] **T2 默认入口验证**
  - 默认盘面 + 最小证据 + 出厂偏好：
    - `cell3=0`：`多线索组合`，10 步，direct，`unmet=[]`，1235 字（原 5787 字/枚举）；
    - `cell11=1`：`多线索组合`，8 步，direct，`unmet=[]`，788 字；
    - `cell25=1`：`多线索组合`，8 步，direct，`unmet=[]`，788 字。
  - 三项均 `verifyProof` 通过，仅引用 `clue(0)`、`clue(18)`、`triple`。

- [x] **T3 文本与卡片验收**
  - 双计覆盖识别为 `double-cover`，图卡用雷位/容量说明，不出现算式堆叠；
    无“反设/分类讨论/情况 N/枚举”，HTML 无 `undefined/NaN`；
  - 修复 `source-cover` replacement 卡文 `low/high` 方向写反的问题；
  - 既有 4 步直接证明（如 `test_logical_capacity` 样例）仍被优先保留，不被更长候选覆盖。

- [x] **T4 回归与拒绝测试**
  - 新增 `hint-tool/test_direct_proof_gap.js`：
    1. 三项直接证明成功、可重放、只用最小证据（断言 clue 引用仅 cell 0/18）；
    2. 文案/HTML 无分类、反设、枚举、`undefined/NaN`；
    3. 旋转/镜像坐标变换下仍能找到直接证明；
    4. 拒绝测试：删组合前提、改上界数值、翻转 claim、去掉 triple、改线索值；
    5. 既有 `test_unique_local_layout.js`、`test_proof_composition.js`、
       `test_cross_clue_triples.js`、`test_proof_writer.js`、`test_direct_pruning.js` 回归。
  - 说明：审计 worktree 基线中 `test_unified_proof_search.js`、`test_proof_preferences.js`、
    `test_logical_capacity.js`（line17 备选）原本即失败，不把其归因于本次改动。

- [x] **T5 文档同步**
  - 更新 `hint-tool/PROOF_COMPOSITION.md` 说明 `bool.count-combination` 的规划器与
    `double-cover` 图卡口径。
