# M K2 当前默认完整链修复

私有副本：`/tmp/m-k2-default-bb0b8ea-mce7jbsi`，归档基准
`bb0b8eab2fbffd411d6610189a14a346593a72c4`。
只修改此副本的 M View、三个新专项文件与本报告；没有修改主树、数学模块、
公共 checker/search、Algebra、Audit、页面或 Wiki，没有提交。

## 定位与解释范围

准确输入来自外置 `m-wiki-linked-default-k2-error.json`。首个五读数步骤的余格
实际是单格 `[10]`；旧 View 首次拒绝的是第三个步骤：
线索 `24` 对计两次的 `[17,23]` 发布 `max=1`，其计一次余格是 `[18,30]`。
后续还需要解释完整 `partition-tight`，而不是跳过这个上界来源。

旧四步默认证书的三个 weighted 步骤仍能由现有生成器在各自原始进入状态生成；
公共 checker 仍接受旧证书。当前队列先采用另一条六步完整链。本修复没有调整队列、
比例、数学接受条件或证据，直接解释当前真实默认结果。

可变命题：一条已授权 M 线索中，一个格组的雷每颗计两次，其余未知格的雷每颗
计一次。其余格可以有任意个，按眼前格数给出最大贡献；相邻雷数夹定可得计两次
格组的恰有值，读数也可直接给出该组上界。若整组已恰有一定数量的雷，
若干互不重叠、覆盖整组的部分各有已验证上界，且这些上界合起来正好是整组
已确定的雷数，各部分就必须达到各自上界。随后已验证的计两次格组雷数可供
另一条线索收束计一次格组，最后填格。

View 的分组检查允许可变数量的部分，不按两块几何、绝对位置或关卡匹配。
它必须消费前面的所有夹定和上界事实；新发布的 bound 必须由后续 weighted
步骤真正引用。原有 min-heavy、remainder 和旧完整证书继续支持。
它仍拒绝复杂混合余格、已有旗计次、任意宽下界、未用来源、未用结论、
extra primitive、imports、assumptions 和分支。此前“至少五雷”等抽象失败
及旧 M 待审集合没有自动记为解决。

## 实际默认与推广

原盘仍只授权 `7=4、9=3`，无总雷数，真实无 options 入口得到
3 primitive / 2 卡，映射 `[[0],[1,2]]`。

K2 仍只授权 `8=2、16=5、24=2`，无总雷数，真实无 options 入口得到
6 primitive / 4 卡：

1. 整个计两次格组恰有两雷。
2. 其中一部分恰有一雷。
3. 另一部分先由最后线索得到至多一雷，再由完整分组接力得到恰有一雷。
4. 最后线索的计一次格组全空，并执行原生填格。

每张卡覆盖 `[[0],[1],[2,3],[4,5]]`。第三卡解释上界来源、整组和所有部分，
没有把上界 primitive 当作可跳过的冗余；第四卡覆盖计数与填格两步。

真正推广把原盘 `cell22` 从已知安全改为未知，保持三条原始 evidence、
目标和规则不变。五读数步骤现在必须读取并解释两个计一次余格 `[10,22]`，
不再是单格 `[10]`。默认入口自行找到六步链，仍为 4 卡；其中两条初始
夹定的次序与原盘不同，分组引用仍准确。专项核对两格均处于未知状态、均实际
被该步骤读取，并出现在其可变余格分析中。

历史旧默认四步证书仍为 3 卡，映射 `[[0],[1],[2,3]]`；
历史强 K2 五步证书仍为 4 卡，映射 `[[0],[1],[2],[3,4]]`。
历史证书只作为重放保证，不冒充当前默认选择。

## 严格校验和验收

每次 inspect/render 都先检查原 proof 的 canonical 原型、完整数据 descriptors、
数组 own fields、洞、符号及负零，再克隆送 `Certificate.verifyProof`。
原 proof 与原 trace 不通过 JSON normalization。supplied trace 必须逐字段、
类型、原型和 descriptor 严格等于公共完整 replay；每条原始 root step
仍逐条核对，每条必要 primitive 只覆盖一次。原有根六字段、规则 flags、
证据目录以及时间状态检查保持。

所有例实际调用公共 `Prover.renderProofHtml`、`Prover.renderProofText`、
`Audit.auditProof`；精确核对公共壳内每张原生 Writer 卡、全文、
`verified-simple-candidate`、实际卡数，以及每张卡 after 等于其最后覆盖
primitive 的 after。计数阶段不能提前填格，多格沿用稳定颜色，单格用原生
字母，棋盘按公共 Writer 独立逐卡输出。

在私有副本运行一条标准命令：

```bash
node hint-tool/check_pattern.js m-k2-default-chain m-k2-default-chain-promoted
```

结果 PASS：3 个真默认例、2 条历史完整证书，公共 HTML/text/Audit 全通过；
15 个 raw 变异、12 个 supplied trace 变异全部拒绝；2 条数学有效但超出可读
范围或含未用来源的完整证书仍不能获 simple 审计豁免。数学未改，没有重跑
13183 大验。新默认专项不承诺旧的四 primitive 调度选择，旧证书的三卡保证
另由冻结重放保留。

外置交付目录：
`/home/cgf/文档/GitHub/14msv-proof-scan-data/m-k2-default-repair/`。
其中 `public.json` 保存五例完整 proof/trace、公共文字和卡数映射；
`public.html` 嵌入该副本 index 原生样式；
`implementation.patch` 只包含本次实现与专项；
`final-manifest.json` 保存各文件 hash 和验收输出。
实现稳定后停止编辑，等待父代理图审。
