# 14 Minesweeper Variants 提示理解工具

导入游戏截图即可识别棋盘、查找必雷或必空的格子，并逐步查看经过校验的证明。截图有高亮数字时，点击棋盘上的 `!` 可查看对应证明；点击「自动计算提示」则使用整个盘面的线索。支持普通数字和 C、O、Q、T、M、L、W、R 等规则；不同变体并非都能混用。

## 启动网页

在仓库根目录运行：

```sh
python3 -m http.server 8769 --bind 127.0.0.1 --directory hint-tool
```

打开 <http://127.0.0.1:8769/>，选择截图或使用内置示例。网页内置 JavaScript 求解器，不需要原游戏或原生库。未找到直接证明时，网页可能给出分类或反证。

## 命令行与测试

若要通过截图查询网页第一条提示，需 Node.js、Google Chrome 和 Playwright：

```sh
npm install --no-save --package-lock=false playwright@1.58.2
node hint-tool/first_hint.js "/path/to/your-screenshot.png"
```

常用回归：

```sh
node hint-tool/test_engine.js
node hint-tool/test_outside_mine_edge_cut.js
node hint-tool/test_proof_writer.js
```

这些测试不需要浏览器。网页回归使用 Chrome 和 Playwright，需要真实游戏截图的用例由运行者提供本地文件。仓库不附带游戏截图、游戏字体、采样字形或游戏运行库。网页示例通过几何图形和系统字体即时生成。

## 可选组件

- [更好的提示](better-hints/README.md)：在 macOS 游戏侧栏显示证明；需本机已安装 Steam 原游戏。
- [本地原生后端](hint-tool/backend/)：若需要原生提示、复习归档或重放，在本机准备 .NET 8 和游戏附带的依赖。将自己安装中的 `CSPCore.dll` 放到 `hint-tool/backend/lib/`，将 macOS 对应的 `libcsugar.dylib` 放到 `hint-tool/backend/`，然后运行 `bash hint-tool/backend/start_backend.sh 8765`。仓库不分发这两个游戏库。
- [证明算子](hint-tool/PROOF_COMPOSITION.md)和[图卡规范](hint-tool/PROOF_WRITER.md)：网页端与游戏侧栏共用的证明生成、校验与展示接口。
