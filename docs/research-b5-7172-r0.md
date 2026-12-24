# B 原始首提示与格组差推广

## 当前生产入口

三个 fixture 的 `find` 都进入 `b-balance-support.find`，由 `checkSample` 调用一次 **不带 options 的 `P.proveHint`**，输入仅含 `N / rows / target / balance / board.evidence`。发现结果再由公共 `P.verifyProof` 重放，返回真实 `proof.root` 给 `check_pattern`；后者独立复验并检查目标的实际依赖链。

support 只做验收，不提供算子、registry、runtime、Cases 服务、私有闭包或预先拼好的证书。已移除 `closure / composeGoal / generateProduction` 和自定义预算。父代理负责 Source、默认注册、共享组合与 B view，本轮没有写这些文件。

## 与原盘无关的命题

B 的所有行和所有列雷数相同，但共同雷数未知。两条整线消去共同格、扣除已知旗与空格后，两边剩余格组有可校验的雷数差。若一边只有一格，就能限制另一边至多有一颗雷；将这个上界与已发表格组计数组合，可以推出剩余格组至少有一颗雷，随后用另一条线的同雷数关系确定一个格子是雷。

更一般地，若若干已发表的格组计数或格组差反复消去共有格子，得到「甲组比乙组多的雷，恰好等于甲组的格子数」，甲组全是雷，乙组全是空。格组大小、来源数和比较次数可变，不要求计数来自数字。候选由已有 `count.compare`、差值上界和 `count.fill` 等原子组成，最后逐步公共校验。候选搜索预算与数学命题的范围分开。

## 原盘：真实 normalB5×5-10-7172 的 r0 IHS #1

```js
rows = ['..22?', '.....', '2....', '.....', '.....']
target = { cell: 0, value: 1 }
evidence = [{ kind: 'clue', cell: 10, value: 2 }, { kind: 'balance' }]
```

应用前的原始 IHS 记录保存在外部 `14msv-proof-scan-data/pes-first-B.json`。fixture 按精确 rows、target、evidence 对照记录，没有 `total`。数字格 2、3 只作为已知空格，未使用它们的读数。

父给出的三段推导符合原盘：

1. 第一行只有格 0、1 可放雷。比较第一列和第一行，消去共有格 0，`{5,15,20}` 与 `{1}` 雷数相同。因此 `{5,15,20}` 至多一雷，`{5,15}` 也至多一雷。
2. 授权线索 10=2 看到的未知格是 `{5,6,11,15,16}`。其中 `{5,15}` 至多一雷，所以 `{6,11,16}` 至少一雷。
3. 比较第一行和第二列，消去共有格 1，`{0}` 与 `{6,11,16,21}` 雷数相同。后者包含刚证出的至少一雷格组，所以格 0 是雷。

这不确定共同雷数 k，不使用总量，不反设、不分类。真实默认证书八步，按当前公共队列顺序为：

```text
count.source → b.line-difference → n.difference-upper-bound
→ count.project → count.remainder → b.line-difference
→ bool.difference-implication → bool.cover
```

## 真实推广：normalB5×5-10-10250

```js
rows = ['.....', '...3.', '...4.', '....2', '?....']
target = { cell: 2, value: 0 }
evidence = [
  { kind: 'clue', cell: 13, value: 4 },
  { kind: 'clue', cell: 19, value: 2 },
  { kind: 'balance' }
]
```

数字格 8 的读数不在证据中，仅用其已知空状态。两条授权线索分别给出 `{7,9,12,14,17,18}` 恰有四雷、`{14,18,23,24}` 恰有两雷。消去共有格后，`{7,9,12,17}` 比 `{23,24}` 多两雷。

B 比较第三列与第五行，消去共同格 22，得到 `{2,7,12,17}` 与 `{21,23,24}` 雷数相同。将这个关系与上一步组合，得到 `{9,21}` 比 `{2}` 多两雷。两格最多只有两雷，所以格 2 是空。

真实默认证书七步：

```text
count.source → count.source → count.compare → b.line-difference
→ count.compare → n.difference-upper-bound → count.fill
```

仅需一条 B 线差。旧九步方案的两条 B 比较、三条不同线并非必要条件，不再作为推广保证。

## 三个来源都必要的 8×8 推广

`b-balance-three-counts` 是构造的数学推广例，不是下载关卡，也不宣称是 IHS #1：

```js
rows = [
  '........', '........', '........', '.6.2.6..',
  '...?....', '........', '........', '........'
]
target = { cell: 19, value: 0 }
evidence = [
  { kind: 'clue', cell: 25, value: 6 },
  { kind: 'clue', cell: 27, value: 2 },
  { kind: 'clue', cell: 29, value: 6 },
  { kind: 'balance' }
]
```

三个来源的未知格组大小为 8、7、8；两个比较串联后，得到十格组比 `{19}` 多十雷，从而 19 是空。该证书不需要 B 线差，检验的是可变长计数来源的反复组合。

fixture 使用同一真实默认入口，不能用侧车直接返回或手填七步冒充默认成功。当前默认队列选择现有 `bool.count-combination` 单步；fixture 按实际结果断言，不强制侧车七步。它检验三来源必要性与默认公共接入，但不证明默认优先采用 Recipes。support 检查三条线索确实出现在证书读取链；独立 SAT 验证全部授权前提有解、目标为雷无解，删除任意一条线索后保留 B 和全部已知空格，目标为雷都有解。删除任意一个来源也必须让原公共证书被拒绝。

渲染与搜索分别报告：默认与公共重放通过但 B view 未识别时，明确输出 `pending-view`，HTML 也显示此状态，不伪造图卡。

## 专项检查与输出

同一命令包含：

- 两个真实盘独立读取下载真值，核对全部可见数字、已知雷空和行列同雷数；真值只用于验收，绝不传入 P。
- 原盘对照外部应用前 IHS 记录；两盘独立按 k=0..N 穷举完整 B 布局，核对原子命题与目标，并确认每个授权线索都必要。
- 3×3 的 B 原子数学检查：全部 14 个同雷数布局、已知旗空、k=1 与 k=2 同时可行的例子；guard 与变造结论拒绝。
- 默认发现、公共重放、必要线索/B 删除拒绝；改变未授权数字读数仍接受同一证书，不另跑负例搜索。
- 事实编号连续隔离、证据未夹带 total；纯线差检查先筛选单步 `Source.OP`，不把 Source.generate 的 count 或多步候选当作线参数。
- 当前父 B view 可识别时核对标题为结论、字母 A、完整色区与授权线索；否则报告 `pending-view`。

唯一验收命令（仓库根目录）：

```bash
node hint-tool/check_pattern.js b5-7172-r0 b-balance-promoted b-balance-three-counts
```

当前工作树的最终一次验收全部通过：

| 样例 | 默认步骤 | 单次默认搜索耗时 | 公共重放 | 当前 B view |
| --- | ---: | ---: | --- | --- |
| b5-7172-r0 | 8 | 1443 ms | 通过 | 3 张卡 |
| b-balance-promoted | 7 | 925 ms | 通过 | 3 张卡 |
| b-balance-three-counts | 1，bool.count-combination | 1535 ms | 通过 | pending-view |

原盘与推广均通过删除 B 的公共拒绝检查。三来源的全部三条线索都被实际读取，逐一删除后的数学必要性与公共证书拒绝通过。推广三卡标题为「蓝区比橙区多2颗雷」「蓝区比A多2颗雷」「A是空」。耗时仅为这次默认调用的观测值，不设性能承诺。

support 随该命令更新外部 `14msv-proof-scan-data/b-balance-readable.html`；只展示公共重放后的真实图卡，未识别的链显示 pending-view。

本轮改动限定为 `b-balance-support.js`、三个 B fixtures 和 B research docs。没有修改父 Source/view、共享 proof/scanner/UI，没有提交。

后续专项将 Recipes 原有 CLI 自检完整迁到独立 `test_proof_balance_difference_recipes.js`，生产 Recipes 只导出。新增检查从真实生产 `Source.generate` 的已发表 source/Bline/upper 前缀续接，公开重放并确认旧事实复用。该专项命令为 `node hint-tool/test_proof_balance_difference_recipes.js`，不重跑上述默认 fixture 搜索；详见 `research-b-balance-difference-recipes.md`。

进一步补已发表 legacy bound 来源与上界：前序 `bound/source` 从精确 clue evidence 发布，`bound/project` 从真实 B 线差导出的上界投影，均先公共重放，再生成续接。独立专项同时把原盘与真实推广的公共 `checkPattern` 各运行一次，生产预算不变；三来源不额外默认搜索。

最新专项一次通过：bound 来源续接七步、bound 来源及上界续接四步，真实 bound 引用均复用且无同内容 prop 重复发表。原盘与推广的默认八步、七步公共证明及三卡渲染通过，各默认搜索一次；本轮只改独立测试和 docs。
