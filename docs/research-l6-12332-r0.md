# L6-12332 r0：格 5 的完整直接 proof 已通过

通用性质：两个格组雷数相同，删去共同格后，独有部分仍同雷数；一侧只有一格时，另一侧任一格里的雷都带出这一格是雷。格组大小、计数来源与共同格均可变。

原始记录：`/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/0f7dc38a28ad3b0f.json`。仅用 evidence `3=1、9=4、11=0` 和 `[L]` 语义，其余数字只作安全格，无总雷数，目标 `5` 为空。

| 授权线索 | 未知邻格 | 实际允许雷数 |
| --- | --- | --- |
| `3=1` | `{4,8,10}` | 0、2 |
| `9=4` | `{4,8,10,14,15,16}` | 3、5 |
| `11=0` | `{4,5,10,16,17}` | 1 |

**新增原子与复用入口**

先检查了 `proof_color_difference.js` 与 Composition。已有 `THEORY='color-difference'` 的 normalize 不依赖 `[N]` 几何，body 可直接表示两组雷数差。现有 `n.color-balance` 只生产原始 `[N]` 来源，`n.difference-upper-bound` 可消费已发布差值给上界；现有算子没有通用 exact 计数比较，也没有多格对单格的携雷蕴含。因此新增纯 `proof_count_difference.js`，只依赖已有差值模块，只登记两个 operator，不新增 theory，不读线索或几何。

- `count.compare` 读取已发布 exact count 或 exact difference，以可变长 ±1 签名相加。独立重读 scoped 前提，先扣已知雷、移去已知空格，再取消共同格；只接受每格最终系数为零、正一或负一，发布已有 `color-difference` 的 positive/negative/exact/value。
- `bool.difference-implication` 读取投影后差值为零的 exact difference。一侧只有一格时，为另一侧每格发布“它是雷便带出单格是雷”的普通 implication，交给已有传递与 cover。
- compare generator 优先两输入；已发布 difference 可继续作为输入。checker 不限两输入，不按原盘线索数限制。compare、implication 各有独立 256 次预算。

原先的单 `[L]` 来源、奇偶与 tight 保持独立。`l.count-source` 的定理只输入授权线索，独立重算八邻、旗与实际允许读数，发布完整未知邻域 min/max，唯一允许值时发布 exact。它不接受目标组或超集。`group-parity` 发布多格奇偶，再用真实 count 上下界收紧。

**原盘的逐步正向证明**

1. **`{5,8,16,17}` 恰一雷。** 线索 3 实际为偶数雷，线索 11 恰一雷；共同 `{4,10}` 的雷各被看到两次，独有四格有奇数雷。线索 11 经已有 project 给 `{5,16,17}` 至多一雷，格 8 至多一雷，经 source/sum 得四格至多两雷，再由 parity.tight 收成恰一雷。
2. **`{4,10}` 与格 8 同雷数。** 比较线索 11 的 exact1 和上一步真实推导的 exact1，共同 `{5,16,17}` 取消。compare 发布差值零，difference-implication 发布 `4是雷⇒8是雷、10是雷⇒8是雷`。
3. **`{4,8,10,16}` 至少一雷。** 线索 9 至少三雷，格 14/15 至多两雷。已有 source/remainder 给出这四格至少一雷。
4. **格 5 为空。** 第一步给出 `8是雷⇒5为空、16是雷⇒5为空`。第二步经已有 transitive 把 4、10 中的雷带到 8，再带出 5 为空。第三步四格中的雷都能带出 5 为空，已有 cover 完成目标。没有反设或分类。

独立生产入口使用真实模块 generator，并只提议已有 project/source/sum、count-implication/transitive、remainder/cover；没有样例手填下游步骤或数学 adapter。来源和组合不接收 expect，不按绝对坐标或三线索形状选源。先生成可验原子，再抽出实际目标依赖；Cases.generateProof 使用自定义 runtime 自行取得证书，最终公共 verifyProof 重放。

原盘完整目标证书 **15 步**，实际目标依赖包含两个新原子、derived exact count、remainder 和 cover。上面的四项是读者证法，不把十五个证书步骤伪称成四步机器证书。

**有意义的推广与拒绝验收**

新推广盘 `?..?? / .10.? / 4.?.? / ..??? / ?????`，授权 `6=1、7=0、10=4`，目标 8 为空。同一生产入口先得 `{5,8,13}` exact1，再与线索 7 的完整邻域 exact1 比较，发布 `{1,2,11}` 与格 5 同雷数，并为三格各发布携雷蕴含。线索 10 给 `{5,11,15,16}` 至少三雷，已有 remainder 得 `{5,11}` 至少一雷，再由 transitive/cover 完成目标。完整证书 **14 步**，实际目标依赖包含新原子；多格侧由两格变三格，确实进入 compare 的前提、结论和 implication，未添加无关线索。

既有五格奇偶推广仍由同一入口得到 `{3,6,9,12,13}` exact1；既有两旗来源推广仍通过。所有样例只给盘面、evidence 与预期结论，不手填正向证书。

同一命令核验：

- 原盘和三格侧推广的完整目标公共 verifyProof 通过，实际依赖无假设或子分支。
- compare 撤任一关键 exact count，连同对应 sign 一起撤除，前序仍成立、签名仍合法，而该 compare 被拒绝；min 不能冒充 exact，非 ±1 签名被拒绝。
- difference-implication 撤真实差值前提或改成错误单格端点被拒绝。
- 生产 generator 继续消费已发布 difference；机械展开实际生产比较得到三输入签名，公共 inspector 接受，没有手填新结论。
- project 撤关键来源、单 `[L]` 来源撤授权线索、旗推广撤旗、tight 撤奇偶或上界，均拒绝。
- 普通 count.source 读取原始 `[L]` 数字仍拒绝；来源不接受目标组或非邻格，独立重算不信伪造邻接表。

```bash
node hint-tool/pattern_cases/l-group-parity-support.js l-group-parity-original l-group-parity-promoted l-count-difference-promoted l-liar-count-source-flags
```

**保留的不同失败方向**

1. 原始单线索或两线索定格：邻域内没有唯一雷位置，未生成目标。
2. 只异或奇偶：能得多格关系，不能直接得格 5 的单格关系。
3. 只保留上下界：四格 max2 无法独自锁成一雷，缺奇偶。
4. 重叠格组直接 sum：共用格 16，不满足不交前提。
5. 普通 clue-difference：不读取原始 `[L]`，不发布 derived exact 组的通用差值。
6. liar-pair-quota：依赖共享雷数零或二的分类，拒绝作直接证法。
7. liar-count-chain：四式长联立不可读，改成文字仍不接受。
8. 旧 same-state 单格关系：只处理独有两侧各一格，多格对单格不能消费；本轮已由通用差值原子补齐。

当前分配目标没有剩余数学或独立入口组合缺口。默认 registry/网页/Wiki 尚未接入；公共默认的 `[L]` 蕴含提议仍有 ordinary guard，本次由独立 support 提议并让公共 checker 判定，没有改 shared。修改仅新模块、L pattern/support 与本文。
