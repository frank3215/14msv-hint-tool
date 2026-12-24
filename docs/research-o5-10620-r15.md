# O5-10620 r15：已有 2×2 原子直接定格与默认入口修复

研究对象是
`/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/22cace3706a13e4d.json`。
本文只研究该提示的默认目标格，不修改共享实现，不提交。盘面为：

```text
22?FF
FF23.
F411.
F4?22
.....
```

目标格是 `cell=20`，结论为雷。严格证据只有线索 `cell=16=4` 与 `[O]`。
其余数字格只作为已经翻开的安全格，不读取其数字；证明不读取总雷数 `10`。

## 判断

**提示可解。父代理修复后，默认 `P.proveHint(input)` 已采用单步
`bool.outside-corner-quota`，公共回放与正向图卡检查通过。**

- 初次研究时，统一算子入口 `P.proveHint(input, { atomicOnly: true })`
  已选中单步 `bool.outside-corner-quota`，直接推出目标为雷。
- 统一生成队列还会生成两步原子组合
  `implication.outside-corner → bool.anchored-cover`。这条组合的现有正文
  以结论作标题，只使用字母、组颜色和线索编号，没有目标反设、坐标、算式、
  名额、容量或分类。
- 修复前默认 `P.proveHint(input)` 先采用 `bool.outside-path-quota`，所以基线
  案例仍显示“路径占位”并从简单审计中失败。这里是**已生成但未采用**的
  入口排序问题，不是算子缺失，也不是数学缺口。

初次研究按“能生成却未采用定位即停”停在排序定位。父代理随后调整了共享
入口和该卡正文，本次只更新本研究文档与原样例，验证修复状态。

## 最小证据下的盘面事实

| 类别 | 格号 | 说明 |
| --- | --- | --- |
| 已知旗 | 3、4、5、6、10、15 | 确定雷 |
| 已知安全格 | 0、1、2、7、8、11、12、13、16、17、18、19 | 其中 2、17 是 `?`，其余是已翻开格；只读取安全事实 |
| 未知格 | 9、14、20、21、22、23、24 | 推理变量 |

线索 `16=4` 的八邻中，已有旗 `10、15`，已知安全格 `11、12、17`，
未知格为 `20、21、22`。因此扣除两面旗后，线索 ① 在蓝区
`{20,21,22}` 中恰好还看到两颗雷，三格中只有一格是空格。

## 已有通用关系

### 单步 `bool.outside-corner-quota`

在任意一个 2×2 小方块中，若一条边上的两格已经分别是 `val` 与
`1-val`，另一条边上的两格 `a、b` 未定，并且一个精确计数组同时包含
`a、b`，且其中仍只有一格可取 `val`，则按 `[O]` 的“2×2 不能雷空交错”，
`b` 不能取 `val`，必为 `1-val`。

原盘中：

```text
2×2 方块：15=旗，16=已翻开线索①
           20=目标，21=未定
```

取 `val=0`。16 是空格、15 是雷，20 与 21 同属线索 ① 投影后的
`{20,21,22}`，该组恰有一格空格。若 20 是空格，由 2×2 不交错会逼出
21 也是空格，与组内只有一格空格冲突；所以 20 是雷。

生成器 `outsideCandidates` 在 `hint-tool/proof_operators.js:1913` 的边界
分支已经实现并生成这条关系，来源只需线索 16。

### 两步原子组合

同一方块还生成：

1. `implication.outside-corner`：由 15 是旗、16 是安全格，得到
   “21 有雷时，20 一定有雷”。
2. `bool.anchored-cover`：线索 ① 的蓝区 `{20,21,22}` 仍有两颗雷；
   去掉 20、21 后只剩 22 一格，所以 20、21 中至少有一颗雷。结合第一张卡，
   20 必为雷。

这两个算子都是现有注册原子，没有按原盘形状新增专用规则。

## 历史记录：生成、采用与旧排序定位

在原盘和严格证据上直接遍历统一生成器 `O.generateOperators`，最先产生且
结论命中目标的候选依次是：

| 顺序 | 结论链 | 说明 |
| --- | --- | --- |
| 0 | `bool.outside-corner-quota` | 单步直证，公共校验通过 |
| 1 | `bool.outside-path-quota` | 修复前默认入口选中的路径占位卡 |
| 2 | `implication.outside-corner → bool.anchored-cover` | 两步正向原子组合 |
| 6 | `bool.outside-path-quota` | 带显式安全锚点的另一张路径卡 |

`P.proveHint(input, { atomicOnly: true })` 使用统一算子入口，选出第 0 项，
步数为 1，公共校验返回 `{ ok: true, errors: [] }`。它只读取
`15、16、10、11、12、17` 这六个已知雷/安全状态与线索 16，未读取其他
数字值，也未读取总雷数。

修复前默认 `P.proveHint(input)` 的定位如下：

- `hint-tool/proof_search.js:1010` 的普通提示偏好优先调用 `outside` 策略。
- `hint-tool/proof_search.js:357` 把 `outside` 策略接到
  `Operators.proveOutside`。
- `hint-tool/proof_operators.js:2752` 至 `2754` 依次完全尝试
  `outsideGoalRecipes.early`、`mineEdgeCandidates`、
  `outsideGoalRecipes.afterEdges`，然后才轮到 `outsideCandidates`。
- `hint-tool/proof_operators.js:1468` 把 `outside-path-quota` 放在
  `afterEdges`，而 `bool.outside-corner-quota` 在后面的
  `outsideCandidates` 中产生。`checkedRecipeGoal` 一旦接受路径占位便立即
  返回，后面的 2×2 候选不会进入默认选择。

当时缺口定位为默认入口的提案顺序，生成器和校验器已经能完成这条证明。

## 历史记录：两步组合的拟议卡面正文

以下正文只使用字母、蓝区/绿框和线索编号，不写坐标、算式、名额、容量，
也不对目标作反设或分类。字母对应关系为：

```text
旗 C        线索① D
绿框 A       B

蓝区：A、B、E
```

1. **B 有雷时，A 一定有雷。**

   C 是旗，D 是已翻开的线索①，所以 D 是安全格。按 `[O]` 的
   「2×2 不能雷空交错」，斜对角已有两颗雷时，另一条对角线不能全是空格。
   因此 B 有雷时，A 也一定是雷。

2. **绿框 A 是雷。**

   线索①是 4，旁边已有两面旗，蓝区 A、B、E 中还要有两颗雷，空着的只有
   一格，所以 A、B 中至少有一颗雷。由结论 1，B 的雷会把 A 也带成雷。
   因此绿框 A 一定为雷。

现有的两步组合会以同一证据链生成对应两张卡，正文不含目标反设、分类或
容量术语。
单步 `bool.outside-corner-quota` 更短，但修复前共享 writer 在
`hint-tool/proof_algebra_view.js:487` 至 `494` 会把标题写成做法
「`[O] 2×2 不交错`」，正文还使用“若是空格”“空位”“容不下”。按本次
正文约束，当时仍需改写 writer 文案。本次保留这段旧状态以便追溯。

## 父代理修复后的默认卡

父代理已将 `proveOutside` 中的 `outsideCandidates` 放到
`outsideGoalRecipes.afterEdges` 的路径范式之前。默认入口因此直接采用已有
的 `bool.outside-corner-quota`，不再需要样例指定 `atomicOnly`。
父代理同时将该卡改为正向推理，标题直接写目标的雷空结论。

公共 writer 当前分配的字母与组颜色为：

```text
旗 C        已翻开的 B（线索①）
绿框 A       D                 E

蓝区为 A、D、E；其余数字不引用读数。
```

实际默认卡标题和正文如下：

**绿框 A 有雷。**

这个 2×2 的 B 是空格，C 是雷。按「2×2 不能雷空交错」，D 里的雷必然
带出绿框 A 里的雷。由线索①，蓝区恰有两颗雷。D、绿框 A 之外只剩 E
这一格，所以这两格中至少有一颗雷。这两格中必有的雷在绿框 A 本身，
或带出绿框 A 里的雷，因此绿框 A 有雷。

这张卡直接组合“至少有一颗雷”和“D 的雷会带出 A 的雷”，没有先把目标
当成空格，没有分类，也没有算式、名额或容量术语。规则链接直接指向现有
Wiki 的 `outside-checkerboard` 条目。

## 验证

独立样例放在 `hint-tool/pattern_cases/o5-10620-r15.js`。它现已调用默认
`P.proveHint(input)`，核对：

- 证据只含线索 16 与 `[O]`，`total` 为空；
- 结论链只有 `bool.outside-corner-quota`；
- 目标结论为雷，公共 `verifyProof` 通过且没有假设或分支；
- 证书的 `pair=[21,20]`、`edge=[16,15]` 构成共边的 2×2 方块，
  两个已知格分别为空和雷；
- 读取链只含 `10、11、12、15、16、17` 的已知状态，计数前提为
  `{20,21,22}` 恰有两颗雷，唯一线索引用为 16；
- 捕获公共 writer 的 HTML 与文本卡，核对标题和正文相同，线索编号只有
  ①，蓝区只有 `{20,21,22}`，目标仍以绿框字母显示；
- 卡文包含“至少有一颗雷”和“带出目标的雷”，不含反证、分类、名额、
  容量或目标反设措辞。

本次复用已有 `overlap-exit-cover` 作为相关代表。它通过生产范式入口自行
找到 `count.project → count.remainder → bool.outside-neighbor-cover`，
验证推导计数继续接入已有 outside 算子的读取链。本次没有新增推广棋盘、
算子或数学接受条件。

验收命令为：

```bash
node hint-tool/check_pattern.js o5-10620-r15
node hint-tool/check_pattern.js overlap-exit-cover
```

两条均通过：

```text
PASS O5-10620-r15 默认入口、公共回放、几何读取链与正向图卡
PASS o5-10620-r15 · bool.outside-corner-quota · 39 ms
PASS overlap-exit-cover · count.project → count.remainder → bool.outside-neighbor-cover · 12 ms
```

此前尝试的已有 `test_outside_8856.js` 在第 9 行的旧 HTML 卡数检查失败。
它统计 `data-proof-title`，而当前公共渲染输出使用 `data-proof-number`，
所以旧断言读到零张卡。失败案例仍由默认入口选中单步
`bool.outside-corner-quota`，公共回放通过，正文可正常生成。这项旧测试
没有在本次两文件范围内修改，记录供父代理处理。

父代理共享修复的默认选择与卡文均已在原提示上复验。原 JSON 的基线审计
记录保留为历史数据，本次未重写基线、未修改共享实现、未提交。
