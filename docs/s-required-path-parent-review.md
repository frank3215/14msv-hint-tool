# S 总雷数与必经格接力：父层验收

原始缺口是 `normal:S:5x5/[S]5x5-10-12508@r17`。冻结输入只授权 `[S]` 和总雷数 10，目标是 A 为空；没有读取盘面上其他数字。原盘五面旗之外还要放五颗雷。现有四邻分隔算子依次找到四个必经格，将它们定为雷，再由剩余的一颗雷和目标的相邻关系推出 A 为空。

## 改动及数学范围

本次没有新增数学算子。默认队列已有需要的原子步骤，但在原调度比例下没有及时采用；调整为一次 FIFO、三次优先扩展已有进展的状态、一次扩展最早状态。搜索工作预算保持不变，这个比例是调度选择，不是数学条件。

完整图卡入口增加可变长接力：

```text
总雷数 source
  →（reduce-known → 四邻分隔 → 填格）重复
  → 相邻雷覆盖，目标为空
```

首次的计数准备并入第一张必经格卡，其后计数投影与相应必经格合并；最后的目标结论单独一张。卡面明确写出每次还要放几颗雷，末卡明确写出全盘雷数与当前已确定的雷数。图中用颜色标区域、字母标单格，标题直接写「B 是雷」或「A 为空」。

原盘的 13 个原子步骤呈现为五张卡；改变盘面大小、总雷数和必经格数量的推广盘，七个原子步骤呈现为三张卡。两例由同一个生产默认入口自行找到，没有传 options、手填前缀或增加证据。四次与两次必经推导都实际参与目标依赖。

## 完整性与接入

View 在克隆之前检查原始 proof 的对象结构、数组、属性描述符和原型；根节点必须恰有六个字段，没有导入、假设或子节点。完整公共 Certificate 重放后，逐字段比较 supplied trace，并独立检查计数投影、四邻连接、填格和每个相邻候选的计数依据。

每张卡的 `recordIndices` 按顺序覆盖原子步骤，整条链中每一步恰好出现一次。Audit 也核对全部索引，而不是仅凭算子名称或出现一张卡放行。两个页面更新了搜索与 S View 的资源版本，卡数缓存更新为 renderer 31。

必经格卡链接到 `s-four-neighbor-separator`；末卡链接到实际用到的 `mine-neighbor-cover`。未支持的额外步骤或部分多结论证书继续拒绝。

## 验收证据

在精确生产索引快照 `/tmp/14msv-reviewed-s-parent-lpwp9707` 通过：

```bash
node hint-tool/check_pattern.js snake-required-path-original snake-required-path-promoted
node hint-tool/check_pattern.js snake-separator-chain-original snake-separator-chain-promoted snake-separator-chain-unique-promoted conn-separator-positive
node hint-tool/test_unified_proof_search.js
```

推广和原盘的完整默认链、关键规则删除、雷数投影与实际卡数均已核对。旧 S 收束形式和四邻分隔组合保持通过；共享搜索七个专项入口保持通过。

独立反审计最终使用 View 哈希 `808e83ba1d2a881f013f611c2dae64848fc6ff1c6dfc87942f563f387a9e16a0`。外部数据目录的 `s-r17-parent-counter-audit/audit-results-parent-final.json` 记录：

- 37 个原始证书变异、22 个 supplied trace 变异全部按预期拒绝；四个允许的规则缺省写法保持接受。
- 七个非法原子步骤由公共 Certificate 拒绝，四项最小证据删除由 Audit 拒绝。
- 原盘两个满足模型、推广盘一个满足模型中，所有中间计数及雷空结论均成立。
- 合法但未使用的 source、使用自身真实 trace 的部分多结论证书，均被 View 拒绝。
- 三个公共样例分别呈现为 5、3、1 张卡；公共 HTML、文本、Audit 与完整覆盖一致。

父层通读完整文本，检查全部九张卡的桌面呈现，并在 390×844 视口检查原盘、推广盘和旧样例；没有卡内横向溢出。最后的 Wiki 链接调整也单独检查了原盘末卡，完成后恢复默认视口。

公开图卡保存在外部数据目录的 `s-r17-final-parent-public/standalone.html`。`s-required-parent-staged-manifest.json` 和 `s-required-final-parent-replay.json` 记录精确生产文件及最终公共回放。

本次只解决这一类完整接力及原始冻结缺口；全量逐提示扫描、其他未审阅提示和混合规则仍未完成。
