# [S] 2×2 计数来源的独立实现

`hint-tool/proof_snake_block_count.js` 只提供一个来源原子 `count.snake-block-max3`。任意轴对齐的 2×2 至多有三颗雷。方块位置、棋盘边长、已有雷数和后续引用目标均可改变。固定四格来自 2×2 闭环的数学关系。

本次实现没有修改 `proof_composition.js`、`proof_operators.js`、共享图卡、主 Wiki 或父代理的组合代码。尚未完成默认注册和原盘 r9 的完整目标证明。

## 注册对象与证书

CommonJS 模块导出如下对象。

```js
const Block = require('./proof_snake_block_count.js');
Block.OPERATOR;   // 'count.snake-block-max3'
Block.operator;   // { check, generate }
Block.operators;  // { 'count.snake-block-max3': Block.operator }
Block.extension;  // { operators: Block.operators }
```

浏览器 UMD 使用 `HintProofSnakeBlockCount`，无额外依赖。父代理可将 `Block.extension.operators` 合并到已有扩展注册。模块导入不会修改任何默认注册表。

一份来源证书的结构如下。

```js
{
  kind: 'operator',
  op: 'count.snake-block-max3',
  args: { top },
  premises: [],
  claims: [{
    id,
    prop: {
      theory: 'count',
      body: {
        cells: [top, top + 1, top + N, top + N + 1],
        side: 'max',
        value: 3,
      },
    },
  }],
  children: [],
}
```

`top` 是行优先、0-based 的左上格。声明始终包含完整四格，包括旗子或已推出的雷。来源不自行扣除已知雷，已有 `count.reduce-known` 可以产生未知格的剩余上界，随后交给已有填格算子。

## 校验与生成边界

checker 独立重建 2×2，验证 `ctx.snake === true`、v2 状态、唯一完整声明、`max 3`、空前提与空子证明。它拒绝右边界换行、底边越界、改变四格集合、改变上下界或读数、重复声明和额外参数。原始与已解析声明必须一致。

返回的 `reads` 只包含这四格的当前状态，包括未定格、旗和已知安全格。模块不访问 `ctx.rows`、`ctx.clues`、`ctx.total`、`ctx.adj` 或证据列表。是否授权 `[S]` 由父入口生成的 `ctx.snake` 控制。四格全为已知雷时，当前状态已经与上界冲突，checker 拒绝。

generator 按行列扫描所有轴对齐 2×2，不按目标、来源线索、关卡号或盘的形状筛选。每个候选直接由同一个独立几何检查产生。已发布同一格组更强或相同的 `max/exact` 上界时，跳过重复候选。

有已知安全格时，这个 2×2 的物理上界已经至多三雷，generator 跳过。checker 仍接受该块的合法 `max 3` 声明，因为跳过只是避免多余步骤，不改变定理。

搜索工作预算单列为 `budgets.blockScanWork = 4096`，限制一次调用检查多少个块。`generate(ctx, snapshot, objective, { workLimit })` 可指定本次预算，checker 不受该预算限制。预算不是盘面边长或某个样例含几块的数学上限。初始状态只校验一次，随后每块只读取四格。

## 独立验收范围

专项命令如下。

```bash
node hint-tool/pattern_cases/snake-block-max3-support.js
```

专项使用只存在于测试进程里的扩展注册表和公共证书重放。它通过模块的真实 `generate` 获取来源，不手填块结论。普通来源、扣除已知格与填格步骤通过已有生产生成入口获取。该测试不能替代注册后的默认 `Prover.proveHint(input)` 验收。

### 原盘来源

`snake-block-max3-original.js` 保留精确冻结的 r9 输入和原始目标 `9`，证据只有 `[S]` 与总雷数 10。专项先由已有入口生成总雷数来源，再调用独立 block generator。

它找到五个完整未知的 2×2，左上格分别为 `3、15、16、17、18`。每个来源都经公共重放建立相应四格的 `max 3`，原始目标 `9` 始终未定。把目标换成别格时，生成的五块保持一致。

撤销 `[S]` 时，先前的总雷数来源仍有效，block 来源必须被拒绝。把四格集合改为 `{3,4,8,14}`，或把左上格改到右边界，前面的来源同样有效，待测 block 被拒绝。

### 真推广与未定关系

`snake-block-max3-promoted.js` 的输入如下。

```js
rows = ['???', '?FF', '2..']
target = { cell: 8, value: 0 }
evidence = [{ kind: 'clue', cell: 6, value: 2 }, { kind: 'snake' }]
```

授权数字格 `6` 周围只有旗 `4` 和未知格 `7` 还可能是雷，读数 2 先推出 `7` 是雷。方块 `{4,5,7,8}` 中有两面原旗和一颗刚推出的雷。独立 generator 保留四格，发布整块至多三雷，已有 `reduce-known` 推出 `8` 的雷数上界是 0，已有填格推出 `8` 空。

实际读取链如下，五步全部参与目标。

```text
source → count-fill → count.snake-block-max3 → reduce-known → count-fill
```

把 `[S]` 撤销后，前面的授权普通来源和 `7` 是雷仍成立，block 被拒绝。这个推广改变了原盘“全未知”的前提，实际使用了已推出的雷。雷格 `{4,5,7}` 构成合法蛇，推广盘可满足。

另一个小盘 `['?FF','?..','???']` 用同一 generator 得到 `{1,2,4,5}≤3`，已有 `reduce-known` 得到 `{4,5}≤1`，两格都保持未定。它验证原子能提供可引用的未定关系。把格 `4` 先定为空后，generator 跳过物理上界已足够的方块，checker 仍接受合法来源。

专项还核对 `N=6` 的全未知盘生成全部 25 个块，预算与 checker 独立、UMD 装载、重复事实跳过及非法证书拒绝。代理禁止读取数字和总雷数相关属性时，generator 与 checker 均正常工作。

## 父设计的可变长上界组合核验

已读取 `/home/cgf/文档/GitHub/14msv-proof-scan-data/snake-component-upper-design-parent.md`。其方案可以复用当前 `count.sum / count.remainder / count.conn-separator`。本模块不实现相关组合。

先在当前候选雷图上按 `[S]` 四邻找一条桥，删边后得到两个自然范围。此处删边只为选范围，不是假定格子的雷空。对范围 `G` 选择任意数量、两两不重叠、完整落在 `G` 中的公开上界，余下的未知格合成一个物理上界来源。**一个可变长 `count.sum` 就够合成整个 `G` 的上界**，无需先把“底部”单列成中间结论。

r9 的下方范围 `{14,…,24}` 可直接使用：

```text
{15,16,20,21} ≤ 3
{18,19,23,24} ≤ 3
{14,17,22}    ≤ 3（物理上界）
```

三个支持互不重叠、并集恰好等于范围，合成下方最多九雷。全盘十雷放不进下方，右上有雷。右上只有四格，也放不下全盘十雷，下方有雷。卡面只需要“两侧都有雷”，不要求读者算出下方具体至少几雷。

已有 `count.sum` 公共 checker 不以 8 格或两项限制该关系，已有 `count.remainder` 可接收这些已发布范围上界。其机器结论可比“非空”更强，卡面只呈现后续连接所用的正下界，不需要额外造弱化算子。两侧非空再交给正在扩展 `[S]` 四邻的 `count.conn-separator`，遮住目标格即可判定分隔，不需要新增 bridge 原子。

生成方面可以在桥两側自然范围上，按下列流程提议已有证书。

1. 收集当前可引用的 `max/exact` 上界，必要时先由已有 `reduce-known` 去掉旗和安全格，让它们与剩余总数使用同一套未知格范围。
2. 按任意数量递归选择不重叠支持，每个未覆盖格只进入一个物理余组。已知旗不重复计入物理余组。
3. 当范围上界低于当前剩余总雷数时，生成一个物理来源、一个 `sum` 和一个 `remainder`。多个覆盖是搜索选择，证书只保留最终使用的一组。
4. 两侧各有正下界后，交给已有分隔组生成和 checker。预算按尝试组合次数单列，不把两块或三块当成接受条件。

推广可沿用此前研究中的两片 `2×6`、总雷数 10 的可满足盘，每侧必须使用三个不重叠 2×2 上界，任何一块上界缺失时，该侧上界退化为 10，不能再推出另一侧非空。原盘与推广应由父代理最终同一默认生产入口自己生成范围、组合与分隔证书，核对每个关键上界进入读取链。

原盘目前缺的是这类候选生成和默认注册。无需改变全局 `MAX_GROUP` 或另造形状算子。本次仅核验设计的数学与现有校验边界，未实施组合搜索。

## Wiki 片段

`docs/snake-block-max3-wiki-fragment.html` 提供独立可读页面，目录与正文使用一致标题“任意 2×2 至多三颗雷”和锚点 `s-block-three`。图只使用雷、空和问号。

正文先说明 `[S]` 是无闭环的正交路径，再画出四雷四边的闭环，指出四格各有两个块内正交雷邻、没有端点。该结构直接与蛇规则不相容，推出任何 2×2 至多三雷。第二组图展示三颗已知雷和一格未定如何推出最后一格空。所有状态和推出结果均明确区分，不列反设、分类或枚举。

父代理接入图卡时可使用 `api.wiki('s-block-three', '任意 2×2 至多三颗雷')`。本次没有修改共享图卡或主 Wiki。
