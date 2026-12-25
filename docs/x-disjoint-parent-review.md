# X 互不重叠组图卡父层审核

本次接入解释的是完整的 v1 单步 `x-network` 证书。View 从盘面与证书声明的授权线索重算各未知组，要求未知组两两不相交；各组所需的雷数合起来等于全盘还差的雷数时，组外未知格全为空。它没有把一般的 `x-network` 枚举结果自动改称简单证明。

每张来源卡最多展示四组。这是展示预算，数学命题没有四组上限。最后一张卡逐组列出小旗，每面小旗只表示一颗雷的数量，并明确说明不表示雷的位置。分页时以来源卡号和线索序号引用组；同一页的组沿用颜色，多个组外格另染成一个区域。标题直接写雷数或雷空结论。

父层从已暂存文件建立独立快照 `/tmp/14msv-reviewed-xdisjoint-1_5quoj3`。这份快照保留 `6b0249c` 的 P0 修正、P2 资源版本和已提交 S 接线，没有带入工作区中的 M 注册或未审核的 B/L View。

在该快照中运行：

```bash
node hint-tool/pattern_cases/x-disjoint-groups-support.js
PROOF_REVIEW_ROOT=/tmp/14msv-reviewed-xdisjoint-1_5quoj3 node /home/cgf/文档/GitHub/14msv-proof-scan-data/verify-x-disjoint-parent-public.cjs
```

两条命令通过。公共验证器实际调用无 options 的默认生产入口，原样检查公共 HTML、文本与 Audit：

| 样例 | 未知组数 | 实际卡数 |
| --- | ---: | ---: |
| 6×6 原例 | 3 | 2 |
| 9×9 改变组大小、读数和旗数的推广 | 4 | 2 |
| 九组分页例 | 9 | 4 |
| 6×6 多个组外格 | 3 | 2 |

完整 trace、原始步骤字段、属性描述符及原型拒绝检查通过。一般未知组重叠的证书仍可由公共 Certificate 校验，但本 View 拒绝，Audit 保留未审核与隐藏枚举标记；额外合法却没有进入目标推导的步骤也不能获得本 View 的可读认证。

父层实际浏览以上四例，共十张卡。桌面逐例检查了组色、线索序号、数量表、最终目标和多格空区，十张卡均无横向溢出。390px 下检查了 6×6 和 9×9 卡面，均能换行为上下布局。九组例使用额外的 15×15 推广盘，390px 下整盘宽于卡面；本次没有把它称为手机布局已通过。游戏本轮扫描范围是 5×5–8×8，推广例的数学接收也不作为扩大手机布局适用范围的保证。临时设备尺寸覆盖已清除。

反审计还提供了已知旗同时位于两条十字线内的正例。各线索各自减去这面已知旗，全盘旗数只计算一次，未知组仍可分别计数。

## 最小证据的绑定

View 的独立接口只接收 `proof/trace`，因此检查的是证书内部声明的前提。当前输入与证书的绑定由上层 Audit 的 `checkEvidenceBoundary(input, proof)` 在渲染之前完成。

父层用反审计中的两个削弱输入配上未修改的旧推广证书，实际验证：

| 削弱输入 | 上层 Audit 结果 |
| --- | --- |
| evidence 删除第一条 X 线索 | `invalid-proof`，引入证据外线索 |
| evidence 删除总雷数 | `invalid-proof`，使用 evidence 外总雷数 |

二者都有 `evidence-boundary-failed`，没有进入本 View 的简单证明分类。因此独立 Certificate/View 接受自洽旧证书，不表示当前冻结输入可以使用那些已删除的前提。扫描必须继续通过这层绑定，不可绕过它。

可复核的 DATA 文件是 `x-disjoint-parent-public.html/json`、`x-disjoint-parent-staged-manifest.json`、`x-disjoint-parent-counter-audit-evidence.json` 和 `x-disjoint-parent-boundary-check.json`。这项审核没有证明全量提示已解决；未满足上述命题的 X 提示仍需继续研究。
