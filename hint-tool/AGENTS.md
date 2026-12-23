# 证明展示约定

讨论截图证法时，先按[仓库根目录的约定](../AGENTS.md)查询默认目标格，并遵循其中对“直接证明”和“简单”的定义。

- 新增或重写证明范式，使用 `proof_view.js` 的 `createProofWriter`；搜索器只生成可独立校验的证书，展示适配器把证书转成图卡。
- 图卡正文通过 `group(cells)`、`cell(cell)`、`clue(cell)`、`line(cells)` 引用对象，不手拼坐标、字母、线索编号、色区或连线颜色。
- 只传当前图卡的 `before` 和结论；保持事实时序，不将最终结论或别的分支事实提前放进图中。
- 字母标在格子边缘，不放进格内；线索序号须避开相邻格的字母。位置只在公共样式中维护。
- 雷数关系通过 `count(fact)` 表达，让公共工具自动选择简单文字或复杂算式，不自行枚举长格组文字。
- 引用计数时保留已证的数量和范围：整组恰有几雷就写「恰有」；只数其中一部分时，不能把整组的等号带过去。换数空格时，上、下界对调。
- 推导语句优先调用 writer 的 `citeCount / deductCount / countForces / concludeCells / addBounds / combineUniform / integerUpper / sharedDeficit / assumeCells / mergeCases / tripleEmpty`；适配器负责提取证书数据，不重复编写前提与结论文案。
- HTML、文本共用图卡数据。
- 枚举结果已直接确定目标时，在枚举卡收束，不再逐组合证明或追加汇总卡；排除证据只保留制造矛盾所需的推导。
- 旧模板尚未全部迁移；修改旧模板涉及这些展示约定时，迁移到公共工具，不再复制一套标记逻辑。
