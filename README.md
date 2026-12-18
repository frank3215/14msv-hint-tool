# 14 Minesweeper Variants `[C]` 提示理解工具

针对 14 Minesweeper Variants 中 `[C]`（八连通）等特殊规则的提示理解工具：从游戏截图解析盘面，计算最小代价提示、替代提示、必雷“应用”按钮、浏览器录屏自动/手动追踪盘面，并为提示生成可机械校验的形式化证明（支持反证与分类讨论两种模式）。

## 目录结构

```
hint-tool/            前端单页工具与 JS 求解内核
  index.html          主界面（截图解析 / 提示 / 见证盘面 / 证明 / 录屏追踪）
  engine.js           约束编码与基础求解
  ihs.js              IHS 最小撞集提示搜索（UMD，可浏览器直跑，含 [R] 总雷数）
  minisat_js.js       JS 复刻的 Minisat（VSIDS 堆 / 1-UIP / Luby 重启 / 子句归约）
  theory_conn.js      [C] 八连通 lazy-clause 理论传播器
  prover.js           形式化证明器（规则 + SAT 预检 + 独立校验 + 图形化渲染）
  templates.js        亮黄旗子等字形模板
  test_*.js           Node 测试（引擎 / 提示器 / 证明器 / UI 回归）
  assets/             示例截图
  backend/            本地原生提示服务（C# / dotnet 8）
    Program.cs        HTTP /hint、/alts 服务
    HintServer.csproj 引用 lib/CSPCore.dll
    lib/CSPCore.dll   原生 CSP 封装（来自游戏 CSPCore）
    libcsugar.dylib   游戏自带的原生求解库（macOS arm64）
    start_backend.sh  一键启动（默认端口 8765）
  watcher/            旧版窗口追踪服务（已停用，追踪改为浏览器 getDisplayMedia 录屏）

docs/14MSV_C_八连通_提示机制分析.md
                      `[C]` 机制逆向分析与证明器演进的完整报告（附一 ~ 附三十三）
```

## 使用

1. 打开 `hint-tool/index.html`（直接用浏览器打开即可）。
2. （可选，原生内核更快）启动本地服务：

   ```bash
   cd hint-tool/backend && ./start_backend.sh 8765
   ```

   服务不可用时前端会自动回退到页面内置 JS 求解内核。
3. 截图导入 / 手动追踪抓取盘面 → 自动计算提示 → 对提示点「生成形式化证明」查看分类讨论或反证式推导（带图、可机械校验）。

## 测试

```bash
cd hint-tool
node test_engine.js
node test_prover.js
```

## 说明

- `backend/lib`、`libcsugar.dylib` 为从游戏本体提取的运行时依赖，仅用于本地研究；如需分发请自行评估版权合规。
- 详细推导与规则设计见 `docs/14MSV_C_八连通_提示机制分析.md`。
