# X 完整计数链的父代理审核

以 `b91d481` 为基础，在独立目录中只加入 X View、四条生产样例及公共
渲染和审计接线，排除 P、S、M 和 B、L 的工作区修改。没有改变线索读法、
证书校验器、搜索或证据集合。

1379 条历史错误证书均通过公共重放、完整 View、公开 HTML/text 和证据
边界审计，每条恰为一张卡，分类均为 `verified-simple-candidate`。
DATA 的 `x-chain-parent-full1379-classification.json` 保存逐条文本、
冻结输入散列和原始行号。其余 738 条既有证明不由新两步 View 接管。
这是冻结证书的渲染验证，不是重新逐提示扫描。

四条样例均调用无 options 的真实默认 `Prover.proveHint`，并在同一验收
命令中检查公开一张卡与可读性审计。原例为 5×5 单格空，推广改变大小、
十字半径、读数、格组长度、旗数、已知安全格和雷空方向。既有多来源 X
样例仍通过，旧 View 入口保留。

父代理补上了多格结论中的目标 A；其余多格继续使用蓝、橙、紫色区，
没有给每格添加字母。完整 trace 比较改为逐字段检查，数组额外字段也会
被拒绝。View 自行重放全部证书，并要求两步均属于目标依赖链；缺步、
额外来源、假设、导入、分支、篡改状态及不一致 trace 均不接管。

父代理在实际浏览器查看四张公开卡片：目标 A、线索序号、单格安全 B、
单面旗 C、多面旗色区和已知安全色区都可区分；来源与填格没有重复成卡，
只显示最后结论的雷空状态。单条计数通过“旗已够雷”或“剩余格必须全部
放雷”解释，无需列算式。没有声称逐条查看 1379 个画面。

验收通过：

```bash
node hint-tool/check_pattern.js \
  x5-render-count-original x5-render-count-promotion-safe \
  x5-render-count-promotion-mine x5-render-count-promotion-groups x5-8955-r0
node hint-tool/pattern_cases/x5-render-count-full.js
```

审计只对 `renderChain` 实际完整解释的证书登记可读关系，未把
`x.count-source` 一律加入简单算子名单。公开渲染缓存版本为 24。
