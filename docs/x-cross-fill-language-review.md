# X 十字线填格文案审核

目标为雷的十字线图卡现在直接写剩下的雷怎样填满未定格。单格写“线索①还需一颗雷，所以 A 是雷”；多格写“线索①还需几颗雷，正好填满蓝区，所以蓝区全为雷”。没有已知旗时使用“需要”。前文已说明旗、已知空与剩余的格，末句不再重复这些事实，也不使用“不放雷就达不到”的条件句。

数字取自已校验的 `source.need`，单格、格组和线索仍由公共 ProofWriter 引用。标题写雷空结论；同一张卡覆盖 `x.count-source → count-fill` 的全部两步及其前后状态。呈现断言允许末句收束一次标题结论，仍拒绝此前重复标题、算式、抽象术语、错误色区和时序。

## 验收

生产入口的一个代表例及三个推广例由同一命令通过，覆盖安全、雷、单格、多格以及有旗、无旗：

```bash
node hint-tool/check_pattern.js x5-render-count-original x5-render-count-promotion-safe x5-render-count-promotion-mine x5-render-count-promotion-groups
```

原 X25 的 25 份冻结证书再次由公共校验器和 `renderProofText(proof,input)`、`renderProofHtml(proof,input)` 重放。12 张雷提示仅替换末句，13 张安全提示的文本和 HTML 与原始报告逐字节相同。25 张的证据、标题、结论、卡数、两步覆盖、前后状态和色区全部保持相同。该批均为单格；多格由上述生产推广例核验。

父层在最终公共预览中实测 1280×900 和 390×844。桌面实际目视 #4，手机实际目视 #4、#7、#12，分别覆盖一旗、两旗和无旗的雷提示。新末句完整成行，字母和线索徽标可辨。#4 桌面正文从 175px 缩短至 153.125px，手机从 240.63px 缩短至 196.875px。手机 25 张卡宽均约 305.6px，卡内无横向溢出；页面内容宽 381px，小于 390px。浏览器尺寸已恢复。

这次目视检查只覆盖上述最终代表卡。原始 X25 审核曾目视全部 25 张桌面卡和五张手机卡；没有将其余新卡标成最终手机目视通过。

## 资料

外部数据目录：`/home/cgf/文档/GitHub/14msv-proof-scan-data`。

- 原始审核：`x25-visual-report.json`、`x25-visual-review.md`、`x25-visual-shots/`。
- 最终重放：`x-fill-parent-final-replay.js`、`x-fill-parent-final-25-change-summary.json`。
- 最终完整文本：`x-fill-parent-final-4-7-new-text.md`。
- 实际浏览器检查页：`x-fill-parent-final-preview.html`，公共 HTML 原样嵌入。

DeepSeek 先提出较长的正向末句。父层实测发现手机仍有孤立的“雷。”，进一步删除已在前文交代的重复说明，并将无旗雷提示一起改成正向写法。原始审查资料保留，不覆盖。
