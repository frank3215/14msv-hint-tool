# X 互不重叠组父层只读反审计

审计基线为 `a19915a524f8b2ff435a4f7211be07e712fb1248`。只读对象是 `hint-tool/proof_cross_disjoint_groups_view.js` 与 `hint-tool/pattern_cases/x-disjoint-groups-original.js`、`x-disjoint-groups-promoted.js`、`x-disjoint-groups-support.js`。未修改模块、视图、support、生产接线或其他文件，也未重跑已经通过的整套测试。完整证据保存在 DATA 的 `x-disjoint-parent-counter-audit-evidence.json`，其中记录了四个被审文件的 SHA-256、真实默认生产入口结果、公开 `Certificate.verifyProof` 重放结果、完整 View 结果与原盘反例。

## 结论

没有发现纯数学反例：在“用到的线索已获准、全盘总雷数已获准”这一前提下，View 重算的互不重叠组计数和组外全空结论成立。已知旗可以同时落在多条线索的十字线里，只要各线索扣除已知格后的未知组彼此不相交，全盘剩余雷数只需把整盘已知旗扣一次。

发现一个具体的授权边界缺口。View 的公开校验接口只接收 `proof` 与 `trace`，不接收调用方的原始 `input.evidence`，因此它只能确认证书内部的 `proof.clues`、`proof.total`、`rule.clues`、`rule.total` 与盘面自洽，不能确认这些线索和总雷数确实是调用方本次获准使用的最小证据。把一个自洽证书用于删去原输入证据后的盘面，默认 Prover 会拒绝该输入，但公共 `Certificate.verifyProof` 与完整 X View 仍接受同一份旧证书并把目标讲成简单证明。

这不等于数学计数出错。它表示 View 的单独调用承诺止于“这份证书内部用了哪些已声明授权且全部实际参与”，并不止于“这些授权由当前调用方原证据签发”。若公开入口直接信任 View 的 `verify(proof, trace)`，而不在上层把证书绑定到当前 `input.evidence`，这个反例就会漏过；若上层另行强制证明确由同一已授权输入生成，缺口由该绑定承担，数学模块和 View 无需为此改算法。

## 数学前提的重算

对每条实际用到的线索 \(i\)，设其十字线内所有当前未知格为 \(G_i\)，十字线内已有旗或已知雷为 \(F_i\)，读数为 \(v_i\)。View 从盘面逐格重算 \(G_i\) 与 \(F_i\)，要求该线索读数和未定格可行，并以

\[
r_i = v_i - |F_i|
\]

作为 \(G_i\) 中必须放的雷数。若一个非空的 \(G_i\) 与任何已出现的 \(G_j\) 有公共格，View 直接拒绝；所以可以直接分别计算各未知组。设 \(U=\bigcup_i G_i\)。整盘初始旗数记为 `boardKnown`，它由整张盘面的已知雷状态计算一次，并不会因同一个已知旗出现在两条线索的十字线里而重复相加。

View 要求 \(\sum_i r_i=\text{total}-\text{boardKnown}\)。全盘剩余未知雷数本来就是总雷数减去整盘已知雷数；这些雷已经在前面的未知组中用尽，所以每个未知格只要不在 \(U\) 里，就必须为空。目标还必须在这个组外区域里，View 也重算并核对它最终为空。

已知旗的共享不影响这条等式。旗会从各自的 \(G_i\) 中移除，只通过对应的 \(r_i\) 减少该组还需的雷数；它在全盘总账里始终只扣一次。View 不要求两条线索的整条十字线互不相交，只要求扣除已知格后的未知组互不相交，方向与数学前提一致。

## 守卫、严格 trace 与目标一致性

View 要求 `[X]` 已启用，借 `OTHER_RULES` 拒绝 `[N]`、`[L]` 等混合语义，并要求证书为 `v1` 无根反设的直接证明，没有导入、假设或 child 分支。它重新校验 `proof.facts` 与盘面一致、授权线索读数与盘面一致、证书引用的恰好是全部已声明线索且每条都用过、没有重复引用或未解释的额外步骤。

`fullPublicTrace` 先按文件内严格字段与类型检查保存的证书和 supplied trace，再用 `structuredClone` 的副本调用公共 `Certificate.verifyProof`。传入 trace 必须与公共重放生成的完整 trace 逐字段相等；公共 trace 必须是完整的 root goal 证明，且唯一的 `x-network` 步骤必须在 `Certificate.directGoalSteps(trace, target)` 的目标依赖链中。View 随后独立重算每条线索的已知雷贡献、未知组、`need`、组外格与允许推出的全部端点结论，要求步骤 `before/after`、规则重算值和结论集合完全相等，最后再确认重放终点里的目标为空。不能靠额外字段、省略字段、手改 `rule.groups` 或添加未解释的目标依赖绕过。

## 具体的授权边界反例

原推广输入是 9×9 盘，读数为 2、3、3、4，总雷数为 12，目标格 40 应由四条线索和全盘剩余雷数推出为空。正常输入下默认生产搜索、公共证书校验与完整 View 都接受，完整 View 生成两张卡：

1. “蓝区恰有 1 颗雷、橙区恰有 1 颗雷、紫区恰有 3 颗雷、青区全为雷”
2. “A 为空”

反例一 `drop-clue-0`：保留盘面与其他输入字段，只从 `input.evidence` 删除 cell 0 的读数 2。默认 `Prover.proveHint` 对这个削弱后的输入返回失败：“证据无法推出该结论：存在反例盘面（[X] 十字线语义）”。原证书没有修改，仍然内含 `proof.clues=[0,8,72,80]` 与 `proof.total=12`；公共 `Certificate.verifyProof` 返回 `ok:true`，完整 X View 返回 `ok:true`，并照样渲染上述两张卡。View 重算时把未被当前输入授权的 cell 0 读数也算进四个互不重叠的未知组。

反例二 `drop-total`：保留四条线索，只从 `input.evidence` 与输入字段删去总雷数 12。默认 Prover 同样判定无法推出目标；原证书凭内部仍带的 `proof.total=12` 继续通过公共 `Certificate.verifyProof` 和完整 X View，并渲染同样的两张卡。总雷数是证明组外全空的必要前提，但 View 没有当前调用方证据可用于确认该前提仍获准。

两个反例的精确削弱输入、默认 Prover 错误、公共证书结果、完整 View 结果、渲染标题与 View 重算数据都在 DATA 证据 JSON 的 `authorizationBoundaryCounterexamples` 中。它们不说明 `[X]` 数学可被推开，只说明“证书自洽”与“证书对当前输入获准”是两层不同校验，当前 View API 只承担前一层。

父层随后实测了已有的上层绑定：对这两个削弱输入与同一旧证书调用 `Audit.auditProof`，结果均为 `invalid-proof`，并有 `evidence-boundary-failed`。这一检查在渲染之前拒绝证据外线索或总雷数，故现有扫描入口没有放行上述错配。结果保存在 DATA 的 `x-disjoint-parent-boundary-check.json`，详见 [父层审核](x-disjoint-parent-review.md#最小证据的绑定)。

## 共享已知旗与重叠组的边界实例

`sharedKnownFlagPositiveCase` 是 5×5 盘。cell 0 的已知旗同时位于 cell 2 的读数 1 和 cell 10 的读数 2 的十字线内；两条线索扣除已知格后的未知组分别是 `[1,3,4,7]` 与 `[5,11,15,20]`，互不相交。第一组所需雷数为 0，第二组所需雷数为 1；整盘 `boardKnown=1`，总雷数 2，因此 `remaining=1`，两组需求之和也是 1，组外未知格 13、24 都为空。公共证书和完整 View 都接受，且只把 cell 0 这面全盘旗扣除一次。这检验了“已知旗允许共享”。

`unknownOverlapRejectedCase` 使用已有重叠盘面。公共 `Certificate.verifyProof` 接受一般的共享掩码 `x-network` 步骤，但完整 X View 正确拒绝，错误为“X 互不重叠组图卡：线索 1 与线索 2 的未知组重叠，不能直接分别计数”。这检验了 View 没有把“两条十字线共享未知格”误当成可直接分开的计数。
