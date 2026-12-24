# [D] 搭档线索图卡文字复核

本次只修改 `hint-tool/proof_view.js` 中的 `dominoPairClueCap` 与
`dominoPartnerSetCap` 及其紧邻注释。数学规则、证据、搜索与公开 API 均未改动。

两张卡都先写明线索读数、周围已确定的雷数，以及线索未知格还要几颗雷，再说明目标格与
每个候选邻格同在线索周围，因此不能同时有雷。最后按 `[D]`「每颗雷都必须与上下左右
某个格同时有雷」检查目标周围所有可能的雷邻，说明目标与每个相邻格都不能同时有雷，
直接推出目标为空。正文不再使用「名额」或先假设目标为雷。

代表盘为 5×5：

```text
F2???
...??
?????
?????
?????
```

只授权线索 `①`（格 1，读数 2）；它周围已有 1 颗确定的雷（格 0，盘面记作 `F`），
未知格还要 1 颗雷。
目标格 6 的未知上下左右邻格为 `[5,7]`，由公共 writer 渲染为蓝区。代表卡经
`View.createProofWriter` 和 `api.dominoPartnerSetCap` 生成，标题为 `A必为空`，
线索编号 `①`、目标字母 `A` 与蓝区均来自公共 writer。

代表 HTML：`/home/cgf/文档/GitHub/14msv-proof-scan-data/d-partner-plain.html`

此前的 `node hint-tool/test_proof_writer.js` 验收已通过。本次仅修正图卡文字并同步代表
HTML，未重复运行公共 writer 测试。
