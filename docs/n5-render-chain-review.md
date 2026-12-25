# N5 完整重放错误定位与可读 View 修复

基准：`5fd42c8`。工作树只使用
`/home/cgf/文档/GitHub/14msv-hint-tool-proof-scan`。本批只改现有 N 专用
View `proof_color_difference_view.js`，并新增 `n5-render-chain-*` 样例与
本报告；没有修改数学 checker、Operators、Composition、公共 Algebra、页面、
Writer 或 scan audit。

## 244 条错误分类

数据：
`/home/cgf/文档/GitHub/14msv-proof-scan-data/n-5-errors-5fd42c8.json`
（实际为未压缩 UTF-8 JSON，244 条）。

244 条全部是 `rendererVersion=17`、`status=error`、
`certificateVerification.ok=true`、无 assumptions。原公共文本与 HTML
都在 `proof_algebra_view.js:698` 的 `cite` 处报同一个错误：

```text
Cannot read properties of null (reading 'cells')
```

调用链为 `checkedCountText → checkedTreeCards → cite`，根因是公共
Algebra 把新的完整 N 链仍按旧的单张颜色差 / 单张上界卡组织，没有把整条
已重放链交给 N 专用 View。

| 错误族 | 数量 | 完整原子链 | 目标 | 原图首条 `count-fill` |
| --- | ---: | --- | --- | --- |
| A | 236 | `n.color-balance → n.difference-upper-bound → count-fill` | 空 | 1 格 193、2 格 38、3 格 5，均含目标 |
| B | 7 | `n.color-balance → n.difference-upper-bound → count-fill → group-parity.combine → group-parity.tight → count-fill` | 雷 | 先定两格空，再由奇偶链推出目标雷 |
| C | 1 | `source → n.color-balance → group-parity.combine → group-parity.tight → remainder → n.color-balance → n.difference-upper-bound → count-fill` | 空 | 先由总雷数余数定旁格空，再用同一零线索重算目标空 |

B 族 7 例为：
`11144@r14`、`7755@r7`、`11379@r4`、`12901@r6`、`8262@r8`、
`7803@r3`、`11078@r11`。C 族唯一一例为
`normal:N:5x5/[N][@c]5x5-10-12625@r18`。

全部 244 条的公共配置均为 `N=5`、checker、`cancellation=true`、
`mode=direct`；各自只授权一条读数为 0 的线索。除 C 外总雷数均为
`null`；C 显式授权 `total=10`。

## 数学 scope 审计

在写 View 前先逐条核对了算子输入和读取，审计结论如下：

- N 的 `n.color-balance` 只允许使用证明证据中授权的零线索、该线索周围
  盘面已经知道的旗与未知格，以及
  `Engine.cancellationSign(N, cell, 'checker')` 的棋盘格浅深符号。
  普通八邻数字读数没有进入这条链。
- `group-parity.combine` 在本链只接受 `args.clues=[]`，只能合并前面已经
  发表的总数、颜色差或计数事实；不允许借该算子直接读取普通线索。
- `source(total)` 只在证明本身有 `proof.total`、步骤确为 `rule.type=source`
  且来源为 `{kind:'total'}` 时接受。它只为全盘未翻开格建立“还要放几颗雷”
  的精确计数。其余 243 条没有总雷数，View 也不会从盘面补出总雷数。
- `count-fill`、`remainder`、`group-parity.tight` 均依据当前 `before`
  状态及已经发表的前提重放，不能只信结论文字或最终 `after`。

## View 的完整重放与拒绝条件

选中的现有 N 专用 View 是
`hint-tool/proof_color_difference_view.js`。旧 `card`、`finishCard`、
`renderTrace` 接口保留，原有单张颜色差 / 上界路径保持兼容；完整 N 链走
新增的 `analyzeChain` / `renderChain`。

完整链分支自身完成以下检查：

1. 在 View 内部直接调用
   `Certificate.verifyProof(structuredClone(proof))`，缺少完整 v2 根 trace
   即拒绝。
2. 若调用者提供 trace（完整对象或步骤数组），按稳定、类型感知的完整
   序列化与公共重放结果逐字段比较；缺步、多步、改 `before/after`、
   改 `facts` / `reads` / `refs` 或加字段均拒绝。
3. 只接受无 `imports`、无 `assumptions`、无分支、`finish.type=goal` 的
   闭合根直证；只接受本族出现的原子步骤形状，其他算子、分支或额外步骤
   直接拒绝。
4. 每一步再由 `Operators.inspectOperator` 独立重算，并与 trace 的
   `after`、发表事实、已解析前提、`refs`、`reads` 完整比较；随后用
   `State.commitChecked` 逐步骤提交，核对盘面连续性。
5. 核对读取范围：除 `n.color-balance` 自己的授权零线索，以及
   `source(total)` 对盘面状态的计数扫描外，任何原始已翻开数字格不得
   出现在 `reads` 中；`refs` 里出现 `{kind:'clue'}` 或未经授权的
   `total` 会被拒绝。
6. 核对全部授权零线索确实进入计算，且没有使用证据之外的线索。
   A、B 的全部步骤必须都在公共 `Certificate.directGoalSteps` 的目标依赖
   链上；C 的总数阶段必须在链首，余数定格的格必须落在前一颜色差关系中，
   下一阶段必须仍用同一个零线索重算颜色差，且后一颜色差恰好是前一关系
   消去这些新定格后的投影。
7. 只有“恰好一雷”的奇偶收紧才接受：由剩余格数和奇偶性唯一确定计数，
   并核对最后一格为雷或整组为空的填格结论。

上述检查覆盖全部 244 条原始证明的 758 个原子步骤；没有跳步，也没有从
最终结论倒填卡片。对篡改 trace、截短步骤、修改盘面状态、加入 imports /
assumptions / 分支 / 不支持算子 / 额外步骤、删除总雷数、把普通线索塞进
奇偶合并或把零线索改成非零的拒绝测试全部通过。

## 卡片合并、时序与可读文字

卡片由公共 `View.createProofWriter` 生成。每张卡：

- `scope='root'`、`role='derive'`，带本卡实际归属的连续
  `recordIndices`；
- `before` 等于首个归属步骤的 `before`，`after` 等于末个归属步骤的
  `after`；
- 所有卡的 `recordIndices` 拼接排序后恰好覆盖
  `0..trace.steps.length-1` 每步一次；
- 图面只把本阶段 `conclusions` 中的新格标成安全或雷，不提前显示后一步
  的定格；
- 目标格始终标字母 `A`，每条卡都实际标出授权线索编号；多格组用蓝 /
  橙 / 紫色区染色，单格用字母。

实际呈现如下：

| 链型 | 卡数 | 卡标题与正文 |
| --- | ---: | --- |
| A 单格 | 1 | 标题结论如「A为空」。正文用授权线索编号、两色关系与“另一色全放雷也不够”说明整组为空，`recordIndices=[0,1,2]`。 |
| A 多格 | 1 | 标题为「蓝区全为空」或「橙区全为空」，并点明其中的目标字母。上界、全放雷比较与填格合在同一张结论卡，仍覆盖三个原子步骤。 |
| B | 2 | 第一张先把一色多格整体定空，`recordIndices=[0,1,2]`；第二张沿用该卡与同一授权线索，说明剩下的一格雷数为奇数，只能是雷，合并 `combine / tight / count-fill`，`recordIndices=[3,4,5]`。 |
| C | 2 | 第一张说明全盘还差的雷、授权线索两色关系、相消后只剩两格且雷数为奇数，因而两格恰有一雷，并把颜色关系中的旁格定空，`recordIndices=[0..4]`；第二张在图面已经少掉该旁格后重新看同一线索，标题「A为空」，`recordIndices=[5,6,7]`。 |

正文只写盘面可见的雷、空、旗、两色关系和授权线索编号；没有“名额”
“容量”“份雷”“计数扣减”“联立”“坐标”“假设”“枚举”等实现词，
也不写算式、问句或行列坐标。所有 244 条最终只出现五种结论标题：
`A为空`、`A是雷`、`B为空`、`蓝区全为空`、`橙区全为空`。

## 真实生产入口与样例

新增样例全部用真实无 options 默认入口
`Prover.proveHint(input)` 自行找证明，再经公共
`Certificate.verifyProof` 重放和本 View 出卡；`find` 会断言输入未被修改、
证明只使用该轮最小证据、完整算子顺序正确。

- `n5-render-chain-safe-single.js`：`12273@r3`，A 族单格空代表例。
- `n5-render-chain-safe-group.js`：`10947@r0`，把上界结论从单格推广到
  三格同色组的真实新例，验证可变长度格组、蓝区染色和三格同时定格。
- `n5-render-chain-parity-mine.js`：`11144@r14`，目标由空改为雷，验证
  两次填格之间的状态依赖和第二张卡的奇偶收紧。
- `n5-render-chain-total-rescan.js`：`12625@r18`，唯一 C 例，验证
  显式 `total=10`、余数先定旁格、同一零线索重算推出目标。

共享验收入口 `n5-render-chain-support.js` 还读取 244 条错误 DATA，对每条
再次调用公共证书重放、完整链 View、逐卡时序、`recordIndices`、目标字母、
线索徽记、染色与可读文字断言。

实际运行结果：

```text
PASS n5-render-chain[0] 12273@r3 · 3 步 → 1 张卡
PASS n5-render-chain[1] 10947@r0 · 3 步 → 1 张卡
PASS n5-render-chain[2] 11144@r14 · 6 步 → 2 张卡
PASS n5-render-chain[3] 12625@r18 · 8 步 → 2 张卡
PASS n5-render-chain audit · 236/7/1 · 758 步 → 252 张卡 · A 首条填格 193/38/5
```

执行命令：

```bash
node --check hint-tool/proof_color_difference_view.js
node --check hint-tool/pattern_cases/n5-render-chain-support.js
node hint-tool/pattern_cases/n5-render-chain-support.js
node hint-tool/check_pattern.js \
  n5-render-chain-safe-single \
  n5-render-chain-safe-group \
  n5-render-chain-parity-mine \
  n5-render-chain-total-rescan \
  n-color-difference \
  n-color-difference-general
```

四条新 `check_pattern` 与两条旧 N 回归均通过。旧
`n-color-difference` / `n-color-difference-general` 仍走原有三卡兼容
路径，没有因完整链修改而改变。

## 交付边界与父代理接入

本批确切改动文件：

- 修改：`hint-tool/proof_color_difference_view.js`
- 新增：`hint-tool/pattern_cases/n5-render-chain-support.js`
- 新增：`hint-tool/pattern_cases/n5-render-chain-safe-single.js`
- 新增：`hint-tool/pattern_cases/n5-render-chain-safe-group.js`
- 新增：`hint-tool/pattern_cases/n5-render-chain-parity-mine.js`
- 新增：`hint-tool/pattern_cases/n5-render-chain-total-rescan.js`
- 新增：`docs/n5-render-chain-review.md`

截至本批停止编辑时，View 自身在四条真实生产例和 244 条冻结数据上输出
的 HTML / text 均已校验；`Prover.renderProofText` / `renderProofHtml`
仍走尚未接入的公共 Algebra 旧路径并复现 `cite` 的 null 错误。公共
Algebra、页面脚本顺序和 scan audit 的接入由父代理完成；接入后可直接运行
`node hint-tool/pattern_cases/n5-render-chain-support.js --require-public`
把四条真实生产例的公共 HTML/text 也列为硬断言。未运行浏览器，未提交
commit。
