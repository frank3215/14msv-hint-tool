# normal:C:6x6/[C]6x6-14-12671@r6 独立研究

## 结论

这个提示不需要新的数学规则。现有 `count.conn-separator` 已经能校验完整结论，缺口只在候选生成和最终图卡折叠：搜索要生成两条互补的“含目标格组至少有几雷”事实，让现有连接分隔步骤同时读取它们；图卡再把来源计数和容量余量合成两道事实，最后用一张卡推出目标是雷。

生成逻辑已经直接并入 `hint-tool/proof_operators.js` 的 `capacityRemainders()`，没有保留样例专用的 `generateOperators` 包装层。没有按关卡号、固定坐标或原盘形状匹配，也没有新增算子或校验器。原例和改变关键条件的推广例都从公共 `P.proveHint` 入口由生产搜索自行找到五步链，再由 `P.verifyProof` 和 `check_pattern.js` 的公共校验器重放。

## 证据边界

原始 case 是：

```text
/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/7a9e5b480f766f7a.json
```

`hintRecord.proverInput` 给出一张 6×6 盘面，目标为 `cell 18 = 雷`，最小证据只有：

```js
[
  { kind: 'clue', cell: 19, value: 4 },
  { kind: 'conn' },
]
```

推导只读这条线索的读数 4、`[C]` 连通规则，以及盘面上已经确定的旗、安全格和空白格。总雷数 14 和其他数字线索的值都不参与证明；独立样例的搜索上下文把 `total` 设为 `null`，公共重放也核对它仍为 `null`。

## 与原盘无关的通用命题

设 `B` 是一个需要至少 `k` 颗雷的未知格组，目标格 `g` 属于 `B`。在“可能放雷的格”构成的八邻图中，删除 `g` 后，`B \ {g}` 的各格可能分布在不同的连通片上。把这些连通片任意分成互不重叠的两组 `C`、`D`，并让它们合起来覆盖 `B \ {g}`。若

```text
k > |C| 且 k > |D|
```

那么：

1. `g ∪ D` 中至少有 `k - |C| ≥ 1` 颗雷；
2. `g ∪ C` 中至少有 `k - |D| ≥ 1` 颗雷。

第一句直接来自眼前的格数：`C` 即使全部放雷也只有 `|C|` 颗，距离 `k` 颗还差 `k - |C|` 颗，这些雷只能落在剩下的 `g ∪ D` 中。第二句同理。

两条下界都含 `g`，而删除 `g` 后 `C` 与 `D` 不连通。若 `[C]` 要求所有雷连成一片，那么从 `g ∪ C` 里的一颗雷走到 `g ∪ D` 里的一颗雷，任何雷路都必须经过 `g`（起点就在 `g` 内也算经过）。所以 `g` 中至少有一颗雷；`g` 是单格，于是 `g` 是雷。

这里固定的是连通关系，没有固定格数、读数、棋盘尺寸或两片形状。`B` 可以由任意已有计数下界提供；删除 `g` 后的连通片数、两边各有几格、所需雷数都可变。实现先固定含首个连通片的组合，枚举其余连通片的全部二分子集；同一二分的两个方向成对生成容量余量，两个方向都仍由现有 `count.remainder` 和 `count.conn-separator` 校验。基础下界可以直接来自当前作用域已有的派生计数事实。

## 原盘的直接证明

线索 19 的未知邻格是 `{12,13,14,18,24,25,26}`，一共要有 4 颗雷。目标格 18 把它分成两片：

- 上方 `{12,13,14}`；
- 下方 `{24,25,26}`。

两片各有 3 格，且删去 18 后在“未知格与已知雷”的图中不再相通，已知翻开的安全格挡住了绕路。于是：

- 上方 3 格即使全放雷，也还差 1 颗雷；所以目标 `A` 与下方三格中至少有一颗雷。
- 下方 3 格即使全放雷，也还差 1 颗雷；所以目标 `A` 与上方三格中至少有一颗雷。

两组各有雷，而从一组到另一组的雷路必须经过共同的目标 `A`，因此 `A` 是雷。

实际呈现为三张事实卡，标题分别是：

1. 「绿框 A、蓝区中至少有一颗雷」；
2. 「绿框 A、橙区中至少有一颗雷」；
3. 「A 是雷」。

前两张正文只说线索 ① 看到的未知邻格共需 4 颗雷，另一色区只有 3 格，即使全放雷也还差一颗；没有算式。第三张直接引用已有 Wiki 条目 `conn-separator` 的“雷路经过分隔组”，不展示中间机械填雷，也不出现反证、分支或抽象计数术语。

## 至少五条性质与组合尝试

1. **直接套旧 `conn-gate-quota`：不适用。** 旧规则要求目标在配额邻格之外，并且要有一个能把两侧分开的割口见证。本盘目标 18 正在配额线索的未知邻格内，盘面又没有已知旗或第二组现成见证，不能直接套用。

2. **只组合现有 `source` 和默认 `capacityRemainders()`：生成不全。** 普通余量器会为原线索的首个候选生成一条余量，例如“含 18 的上半与另一侧至少一雷”。一旦当前状态已含这条事实，`choices.some(choice => before.hasFact(...))` 就会跳过整条线索。另一方向的互补余量也是把同一线索减去另一方三格得到的，却因此不再生成；`conn-separator` 只有一个来源，推不出 18。

3. **尝试单连接器或普通布尔连接算子：前提不合。** `bool.conn-single-connector-safe` 依赖含已知雷的放宽分量和至多两雷的格组；本盘没有已知旗，线索看到 7 个未知格，关键关系是删去目标后两片各自必出一雷。单连接器命题既不能生成这两条下界，也不能表达共同目标必为雷。

4. **无聚焦地枚举线索未知邻格的所有容量子集：预算耗尽。** 数学上能列出所需两条互补余量，但候选面与其他容量组合混在一起；`Cases.generateProof` 在 `work=500879` 时达到 500000 的搜索预算并返回 `open`。这说明不能把任意容量子集全部塞入普通队列。

5. **直接给 `conn-separator` 找两个来源：只有一个。** 原始精确线索本身是一个事实，不是两个互相独立的格组；已知安全格虽然能分隔未定格，却不会把同一条原始计数自动拆成两条 `min` 事实。需要先生成两条可独立校验的容量余量。

6. **删去目标后按放宽连通分量二分，再只发容量余量：成功。** 只在普通计数方式、`[C]` 开启、目标是待证雷格、基础下界包含目标且所需雷数严格大于两侧格数时，按删除目标后的连通片分组，发出两个互补的 `count.remainder` 原子候选。原例由公共生产入口自动找到：

```text
source → remainder → remainder → count.conn-separator → count-fill
```

## 定位结果：生成阶段，不是校验器

现有公共校验器已经接受正确的
`source → remainder → remainder → count.conn-separator → count-fill`
证书。不需要放宽或改写 `checkConnSeparator` 的数学条件，因此没有新增数学拒绝测试。

缺证点原来在 `hint-tool/proof_operators.js` 的 `capacityRemainders()`：

```js
if (choices.some(choice => before.hasFact({
  cells: choice.rest,
  side: 'min',
  value: choice.value,
}))) continue;
```

这段判断原本用于避免同一线索重复产出相邻候选；在本盘上，第一条互补余量已经进入当前作用域后，它也同时命中了另一方向互补余量的同类候选，于是整条基础线索被跳过。`count.conn-separator` 因而永远只能看到一个来源。定位到这里即停：不必换格、加线索或修改分隔规则。

当前实现仍使用原有 `CAPACITY_REMAINDER_WORK` 与 `CAPACITY_REMAINDER_CANDIDATES` 预算，没有为原盘追加专门额度。它区分原有普通容量子集和新增的聚焦连通片二分候选：已有余量只会跳过普通方向，不会压掉另一个尚缺的二分方向；同一二分的两向候选相邻排序。基础来源包含当前状态中已经通过校验的计数下界，所以即使线索采用其他数字读法，只要计数事实已经成立，原有通用 `capacityRemainders()` 仍可推出余量。

普通读数守卫只放在新增的连通片二分分支，拒绝 `multi`、`liar`、`wall`、`cancellation`、`cross`、`p`、`e`；原有 generic capacity remainder 不被这道新守卫拦截。原始线索读取继续使用 `read()` 原有守卫，因此非普通读法不会凭原始数字直接进入 `source`。聚焦候选的位集只枚举连通片数量；`usable` 与 `primary` 已把基础计数格组限制到 `MAX_GROUP = 8`，所以连通片至多 8 个，`1 << buckets.length` 的输入上限是 `2^8`，不会触及 32 位边界。若未来把这个分支接到不受 `MAX_GROUP` 限制的可变长计数，应改用递归枚举。

## 公共候选与验收

公共文件只改现有原子候选生成器和独立图卡适配，不改共享搜索、组合表或页面：

- `hint-tool/proof_operators.js` 的 `capacityRemainders()`：从当前状态读取任意含目标的计数下界，删除目标后按放宽连通分量枚举可变二分，成对生成标准 `count.remainder` 候选；来源可以由当前作用域已有的派生计数提供。
- `hint-tool/proof_conn_capacity_partition_view.js`：读取已通过公共校验的 trace，把本链折成两道来源事实和一道目标结论，使用固定蓝/橙染色、目标字母 `A`、线索编号 ① 和已有 `proof-wiki.html#conn-separator` 链接。它是页面应接入的通用视图。
- `hint-tool/pattern_cases/c6-12671-r6-support.js`：不注入 `generateOperators` 或任何样例服务，直接调用无选项的 `P.proveHint(publicInput)` 默认入口；随后由 `P.verifyProof` 和 `Certificate.directGoalSteps` 公开重放。检查同一条来源事实被两条余量共同读取、目标链包含全部五步、图卡只呈现三张事实卡；守卫探针还确认七种非普通方式下，已有计数事实仍能走 generic remainder，但不会进入新增的连通片二分分支。
- `hint-tool/pattern_cases/c6-12671-r6.js`：原例，最小证据只有线索 19 读 4 与 `[C]`；`uses` 为 `source`、`remainder`、`count.conn-separator`、`count-fill`，并要求移除 `[C]` 后公共校验器拒绝分隔步骤。
- `hint-tool/pattern_cases/c6-12671-r6-promoted.js`：7×7 推广盘，线索 24 读 3，目标 16；第 4 行编码为 `???3???`，数字 `3` 正对授权线索格 24，目标仍是第 3 行第 3 列的 `?`（`cell 16`）。删除目标后，其余未知格分成 2、1、1 三片，唯一满足两边格数都少于 3 的二分是两格一片对另外两片合计两格。仍由同一生产入口找到两条互补余量、分隔目标和填雷。它改变了盘面尺寸、位置、读数和连通片数量，并验证两条余量实际都参与目标推导。

唯一约定验收命令是：

```bash
node hint-tool/check_pattern.js c6-12671-r6 c6-12671-r6-promoted
```

结果：

```text
PASS c6-12671-r6 · source → remainder → remainder → count.conn-separator → count-fill；关键前提移除后拒绝 count.conn-separator · 428 ms
PASS c6-12671-r6-promoted · source → remainder → remainder → count.conn-separator → count-fill；关键前提移除后拒绝 count.conn-separator · 514 ms
```

推广盘实际自动产生两道来源：

- 目标 `A` 与相邻的两格区中至少有一颗雷；
- 目标 `A` 与另外两个彼此分开的单格合计区中至少有一颗雷。

随后仍由现有 `count.conn-separator` 和 `count-fill` 推出 `A` 是雷；原盘删除目标后有两片，推广盘有三片，说明实现枚举的是可变连通片二分，而不是假定正好两片。原例和推广盘中都只有一个 `source` 步骤，两条 `remainder` 共同引用这一个已经派生的来源计数，因此也验证了已有派生 `count` 可作为容量二分的基础事实。

### 推广条件审计

推广盘不是原图的旋转、平移或只换一个无关读数。两例的实际前提和证书读数如下：

| 条件 | 原例 | 推广盘 |
| --- | --- | --- |
| 盘面与目标 | 6×6，目标 18 | 7×7，目标 16 |
| 授权线索读数 | 4 | 3 |
| 删去目标后的连通片 | `3 + 3`，共两片 | `1 + 1 + 2`，共三片 |
| 实际二分两侧格数 | `3` 对 `3` | `2` 对 `1 + 1`，即两侧各 2 格 |

审计直接从公共证书里唯一的 `source` 步骤取基础格组，再按盘面已知安全格重新计算删去目标后的放宽连通片，确认：

1. 两条 `remainder` 的目标以外格组不重叠，合起来恰好覆盖基础来源删去目标后的全部格子。
2. 每个连通片都完整落在二分的一侧；推广盘把两个独立单格合在同一侧，与另一片两格组成 `2` 对 `2` 的有效二分。
3. 两侧格数都严格少于来源读数，因此两个方向的余量都实际参与 `count.conn-separator`；删去 `[C]` 后该分隔步骤被公共校验器拒绝。
4. 实际来源读数、连通片组成和二分侧格数分别命中样例中的 `partitionAudit` 承诺。这个字段只供证后审计，不进入 `P.proveHint(publicInput)`。

这说明推广改变的三连通片条件确实参与了目标推导：如果只按固定两片处理，推广盘中两个分开的单格无法组成同一侧，也就不会得到证书中的第二条余量。

## 当前默认结果

当前无选项 `P.proveHint(input)` 实测已经切换成功：

- 原例返回 `ok`、`mode: "direct"`，目标依赖链为 `source → remainder → remainder → count.conn-separator → count-fill`，公共重放通过。
- 7×7 三连通片推广盘同样返回 `ok`、`mode: "direct"` 和完整五步链，公共重放通过。

样例的 `find` 现在只调用 `P.proveHint(publicInput)`，不附加任何 options；预算和默认选择均由公共生产入口决定。原 JSON 保存的历史证明没有被本轮改写。

## 视图接线

页面/渲染层接入的通用视图是 `hint-tool/proof_conn_capacity_partition_view.js`。`proof_algebra_view.js` 已在已校验无分支 trace 的入口调用：

   ```js
   const readable = ConnCapacityPartitionView?.render(proof, trace);
   if (readable) return { writer: readable.writer, cards: readable.cards };
   ```

视图自身用 `handlesOp('count.conn-separator')` 与完整余量来源检查决定是否接管；条件不符时返回 `null`，继续走原有代数图卡。它在公共校验后把匹配链折成三张事实卡，不需要改 `proof_operators.js` 的数学或新增 Wiki 条目。

本轮没有修改 `proof_composition`、`search`、页面或 Wiki；没有运行随机盘、八方向或全量回归。
