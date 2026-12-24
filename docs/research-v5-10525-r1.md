# V5-10525 r1：公共 writer 与 V/M/Q adapter 小报告

目标格 `0` 是雷。现有 `source` 投影和 `remainder` 已能直接证明，缺口在展示，无须新增算子。公共 writer 与生产 v1/v2 adapter 已接入；本轮没有提交，没有改 core、inspector 数学、audit 范围或生产 renderer。Conn 专属分支保留，后续交回父任务。

## 原盘与真正推广

原盘 `rows=['..111','3....','.3...','.....','....1']`，证据仅 `clue2=1`、`clue5=3`。线索①的未知邻格 `{1,6,7,8}` 恰有一雷，因此共同两格 `{1,6}` 至多一雷。线索②的未知邻格 `{0,1,6,10}` 要三雷，另两格 `{0,10}` 全是雷。

通用命题：整体未知格分成互不重叠的共同组和剩余组；整体要的雷，恰等于共同组最多的雷加剩余格数，则剩余组全是雷。对偶情形是共同组至少已有整体所有的雷，剩余组全是空。整体雷数、共同组上界和剩余规模均可变。

推广盘 `rows=['..1..','4....','.....','.....','.....']`，证据仍仅两条：`clue2=1`、`clue5=4`。剩余组从两格增至三格，线索②从三雷增至四雷。改回三雷就不能推出目标，关键变化确实参与推导。

## 最小改动及边界

`proof_view.js`：`deductCount` 只简化严格完整分割的单子组全雷/全空；上下界方向、整数和格组关系须成立。显式 `formula:true` 保留原式，非极端、多子组及一般算式不变。`countForces` 仅原事实精确零或全雷时写“全是空/全是雷”。`projectCount` 增加可选 `plain:true`，仅本次严格投影 adapter 使用，默认表达不变。

`proof_algebra_view.js`：V 原盘实际走 `describeCountStep/renderCountCard`，已接公共 writer，文本与 HTML 共用卡数据。严格全雷时可先从较大来源投影共同组上界；全空不投影正下界。专用 presentation、replacement、显式公式及非简单情形继续走原分支。v2 同卡来源可回溯真实来源，不再重复来源后又列长字母式。

Q 的 `quad` 是真实规则源，不再落到中间结论 reference；每个 2×2 标方块并画未知/已知空色组，正文说明方块至少一雷、哪些格已知是空、其余未知至少一雷。只有总雷数与多个互不重叠的至少一雷组严格覆盖剩余未知格时，最后卡写所有雷都在这些组，目标是空。两组和三组走同入口。

M 只改 `weightedCapacityCard` 表达：全空结尾逐格复用已标 A/B，不再调用多格 group 生成图上不存在的蓝区；唯一未知雷写“线索还需要雷，所以 A 是雷”。没有改 inspector 与 audit 判断。

## 实际生产正文

V 原盘 v1 最后卡：

> 由线索②，蓝区、橙区恰有 3 颗雷。其中由结论 1 可知，橙区至多有 1 颗雷，另外只剩蓝区这 2 格，所以蓝区全是雷。

推广同卡改为“恰有 4 颗雷”“另外只剩蓝区这 3 格”。字母、线索序号和色组均由公共 API 生成，各卡以自己的图为准。

Q 两组最后段：

> 全盘未知格只剩 2 颗雷。蓝区、紫区各至少有一颗雷，且互不重叠。这些雷全在这 2 组中，所以绿框 A 是空。

M 全空最后句为“所以绿框 A 是空、B 是空”。完整生产全文及每例 HTML 在 `/tmp/count-rendering-artifacts/production-text.md`、`results.json` 和同名 `.html`，包含 V 原盘/推广的 v1/v2、Q 两组/三组、M 两种结尾。

## 数学、文案、审计分类

数学无缺口：既有 source/remainder 已生成并公开校验。旧文案确实含减法，原 audit 的 `arithmetic-text` 拒绝有依据；若据此称数学无简单证明，则分类不准确。修展示即可，不放宽审计，不把长式换括号伪装简单。

研究阶段失败方向保留为历史记录：旧 remainder 写减法；默认相邻比较仍带抽象术语且算子转人工；atomicOnly 无偏好回到反证；atomicOnly 全偏好重复来源且不讲关键比较；formula:true 只是带括号长式；直接 countForces 不能消费共同组上界；只调搜索偏好仍由旧展示写出算式。定位在 source/remainder presentation 后停止数学扩展。

## 验证

- `node hint-tool/test_proof_writer.js`：全部通过，测试文件未改，本轮跑一次。
- `node /tmp/count-rendering-check.js`：V 原盘/实际推广 v1/v2、Q 两组/三组、M 逐格全空/唯一未知雷全部通过；每例由生产入口自行搜索，公开校验通过。检查同源文本/HTML、真实 quad 标记、全部方块格着色、公式保留及最小 evidence。
- `node hint-tool/check_pattern.js m5-weighted-capacity-readable`：PASS，保留已有 M inspector/audit 保证。
- V 原盘、M 全空、Q 两组/三组已在实际浏览器核对图文。两文件 `node --check` 与自身 `git diff --check` 通过。

没有新增持久 sample，没有重复 Conn 数学测试。后续 Conn 的一般 source/remainder 表达交回父任务；当前 algebra 写锁可释放。

## 最终交付复核

最终改动后再次运行 `test_proof_writer.js`、`/tmp/count-rendering-check.js` 与 M 代表命令，全部通过。`/tmp/conn-final-render-check.js` 通过 Conn5 原盘和真实来源推广：默认 P 入口直接证明、公开校验、完整 text/HTML 渲染成功，末卡复用严格全空 writer，正文没有抽象雷数术语或算式。两文件语法和 diff 检查通过。当前无新增生产改动，两个写锁已释放。

新增待接项仅记录，未实现：`bool.domino-partner-implication` 的 checkedCountText；`bool.anchored-cover` 显式说明 covered 至少一雷且其中的雷必然带出目标雷；`bool.domino-shared-partner-safe` 接已有 api.dominoSharedPartnerSafe；T fullGroupDemand/fullGroupCover 表达。一般 Conn 非简单长式保持原有行为，没有扩大适配。全部十份实际生产全文见 `/tmp/count-rendering-artifacts/production-text.md`。
