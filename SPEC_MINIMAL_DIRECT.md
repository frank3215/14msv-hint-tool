# Spec：补齐旧引擎在最小证据下的简单直接证明

## 判定口径

- 盘面与证据固定为 `TODO_MINIMAL_PARITY.md` 的默认盘面：
  `N=8`，`rows=['2....2..','........','..5.....', ...]`，证据只有
  `clue(0)=2`、`clue(18)=5`、`triple`；不得使用 `cell 5=2` 或总雷数。
- 采用网页出厂偏好（`hint-tool/first_proof.js`）：
  `avoidRefutation / avoidArithmetic / avoidCases / avoidImplications / avoidAttention` 全开。
- 以 `AGENTS.md` 的“直接证明”为准：不带反设、不做分类讨论、不靠大范围名额连续扣减；
  每一步都要能对着盘面和图卡核对。
- 目标：旧引擎对 `{cell:3,value:0}`、`{cell:11,value:1}`、`{cell:25,value:1}`
  首选给出简单直接证明，不再退化为 `局部雷位枚举`，且 `verifyProof` 通过。

## 审核后的结论（缺口存在）

- 旧引擎在出厂偏好下三项均为 `局部雷位枚举`（`cell 3` 5787 字；
  `cell 11/25` 757 字；`selection.unmet=['avoidCases']`）。
- 极简引擎的“直接链”仍部分依赖局部排布枚举（且 `cell 11` 内部含一次反证），
  不能直接满足旧引擎的 `avoidCases/avoidRefutation` 语义；因此目标改为
  **旧引擎生成不分类、不反证、可校验的计数组合直接证明**。
- 已有能力足够：
  - `comparisonBounds` + `source-cover` replacement 可生成并校验
    `[17,26]≤1`、`[10,19]≤1`（实测约 20/32ms）。
  - `Composition.combineCounts` / `bool.count-combination` 检查器支持普通线索、三连、
    已有 count prop（以及格数上界）的带系数组合；`combinationStyle` 与图卡可继续扩展。
  - 不需要新算子，不需要放宽 `localLayouts` 的 8 格上限，不扩展区域目标。

## 实现方案（已落地）

1. 在 `proof_operators.js` 新增 `combinationCandidates` 规划器并接入 `discover`：
   - 先用现有 `comparisonBounds` 生成可用的中间上界（只作为候选前缀，最终由校验器重放）；
   - 对当前目标的局部线索/三连/已有上界做有界 DFS 搜索有符号组合，交给 `combineCounts` 判定；
   - 必要时先推出局部被强制的中间格（如 11/25 为雷），再继续推目标（如 3 为空），
     最后把实际用到的前缀步骤与组合步骤合成一个自包含候选提交；
   - 限制在普通三连、根作用域（无假设）内运行，避免干扰 outside 等变体和分支结构搜索。
2. 在 `proof_composition.js` 的 `combinationStyle` 中识别双计覆盖（`double-cover`），
   图卡用“雷位/容量合计”说明目标为何有雷或为空，不显示加减算式；
   同步修复 `proof_algebra_view.js` 中 `source-cover` 卡文把 `low/high` 大小关系写反的 bug。
3. 回归测试：`hint-tool/test_direct_proof_gap.js` 覆盖三项直接证明、证据边界、
   文案无分类/反设、伪证拒绝、坐标变换；并保持 `test_unique_local_layout.js`、
   `test_proof_composition.js`、`test_cross_clue_triples.js`、`test_proof_writer.js`、
   `test_direct_pruning.js` 通过。

## 非目标

- 不新增通用“作差算子”（已有 `source-cover-comparison` 足够）。
- 不扩展区域目标模型（P0 另议；当前产品路径只用单格目标）。
- 不改 8 格 `localLayouts` 上限，不批量迁移/删除旧专用 tactic。
- 不改极简仓库；不注入任何证据外线索。
