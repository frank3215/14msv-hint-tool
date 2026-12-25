# N 完整证明卡的父代理审核

本批修复冻结扫描中 244 条 N 证明的公开渲染。没有新增数学算子，也没有
改变搜索、线索集合或总雷数。完整 View 接入公共 Algebra；审计只认可
`renderChain` 自行重放并解释了所有步骤的证明，不认可旧的局部 N 卡片。

在以 `6e7e62c` 为基础的独立目录中，四条真实无 options 默认生产输入、
四条旧 N 原例与推广例通过。244 条冻结证书也全部经公共证书校验、
公开 HTML/text 和可读性审计，得到 244 条 `verified-simple-candidate`，
实际共 252 张卡。此处是冻结证书重放，不能据此声称完成新的逐提示扫描。
逐条记录保存在 DATA 的 `n-chain-parent-full244-classification.json`。

公开入口专项同时断言原始最小 evidence、真实卡数、完整步骤归属及状态
时序。View 拒绝缺步、额外字段、合法但未用的额外来源、假设、导入、
分支、篡改状态和未授权线索。已有数学校验器未放宽。

父代理重写了完整链正文，避免提前在原因中宣告“全为空”。先说明零线索
周围两色雷数相同，再比较已知雷与未定格，最后写雷或空。后一张卡引用
前面的空格结论；单格剩余雷直接由两色关系解释，不重复整段奇偶计算。
单颗已知雷用字母，多颗已知雷用色区；旗仍使用棋盘原生图形。

父代理在实际浏览器查看四种链型：单格空、三格同色全空、先定空再定雷、
授权全盘雷数后重新看零线索。卡数为 1、1、2、2。检查了目标 A、旁格 B、
线索序号、色区、结论前后状态及正文排列，最后两类在修正文案后再次看图。
这属于代表例视觉审核，未声称逐条查看 244 个画面。

验收：

```bash
node hint-tool/pattern_cases/n5-render-chain-support.js --require-public
node hint-tool/check_pattern.js \
  n5-render-chain-safe-single n5-render-chain-safe-group \
  n5-render-chain-parity-mine n5-render-chain-total-rescan \
  n-color-difference n-color-difference-general \
  n6-11257-r17-original n6-11257-r17-promoted
```

公开渲染缓存版本更新为 22，两张页面更新 N View 与 Algebra 的脚本版本。
未把工作区尚待审核的 P、S 数学接入放进本批。
