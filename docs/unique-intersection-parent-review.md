# 唯一交集图卡的父层复核

本次把已有 `bool.unique-intersection` 证书写成一张完整、可核对的图卡，不改变数学算子、搜索规则或证书校验器。卡片逐一写出证书的全部雷空结论，使用 ProofWriter 的格子字母、区域颜色和线索序号，并链接 Wiki 的雷空对称解释。

只接受完整的单步直接证明。原始数据、公共重放 trace、所有 claims 和卡片覆盖的步骤必须一致；冗余格组、漏写结论、额外步骤和源前缀不能因此获得可读证明认定。

独立反审发现，单独绑定 View 和 Audit 还不够：原先公共 HTML/text 渲染没有收到该轮提示输入，仍能为自报总雷数或夹带可见线索的证书出卡。现在公共 Render → Algebra → View 传入原始 input，并要求 `inputBound === true`；唯一交集缺少 input 时明确拒绝，不回退到通用卡。两版网页按目标值保存输入，命令行和冻结回放同样传入原始输入。`first_proof.js` 也不再从截图全盘总数补充最小 evidence 没有授权的总雷数。

验收：

- `node hint-tool/check_pattern.js unique-intersection-readable-original unique-intersection-readable-promoted`：两例均由默认生产入口找到，公共校验器重放通过；关键前提删除后拒绝。推广例目标必须合用两条线索和总雷数，任意删除其中一项都不能确定目标。
- `node hint-tool/test_unique_intersection.js`：六个目标、雷空对称和伪证拒绝通过。
- `node hint-tool/test_proof_writer.js`：公共图卡、引用和事实时序检查通过。
- 两版网页内联脚本语法通过；实际 `first_proof.js` JSON 入口成功写出原盘证明。保留截图总雷数、从 evidence 删除总雷数后，该入口无法推出目标，确认没有补用未授权的全盘总数。
- 实际 `replay_frozen_hints.js` 重放两条输入，两条均为一张卡，公共 HTML/text 成功，最小 evidence 和源文件保持不变。
- 父层此前检查四张代表图卡的桌面和手机呈现，以及 Wiki 两个三乘三对称盘；均无横向溢出。独立枚举也核对了 Wiki 两例的唯一模型和每项前提的必要性。
- 最终独立反审通过：缺少 input、自报总雷数和夹带线索均被公共渲染拒绝；两版网页、命令行、两条实际冻结回放及源前缀未豁免均通过复核。

本次不代表全量扫描完成。源前缀和多步组合仍须另行建立完整可读展示；未审核的其他规则研究草稿不属于这次提交。
