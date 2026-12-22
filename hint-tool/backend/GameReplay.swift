import AppKit
import ApplicationServices
import CoreGraphics
import Foundation

private let gameBundle = "com.minevar.game"

private func fail(_ message: String) -> Never {
    FileHandle.standardError.write(Data((message + "\n").utf8))
    exit(1)
}

private struct Window {
    let id: Int
    let pid: pid_t
    let bounds: CGRect
    let title: String
    let layer: Int

    init?(_ raw: [String: Any]) {
        guard let id = raw[kCGWindowNumber as String] as? Int,
              let pid = raw[kCGWindowOwnerPID as String] as? pid_t,
              let d = raw[kCGWindowBounds as String] as? [String: Any],
              let b = CGRect(dictionaryRepresentation: d as CFDictionary) else { return nil }
        self.id = id
        self.pid = pid
        bounds = b
        title = raw[kCGWindowName as String] as? String ?? ""
        layer = raw[kCGWindowLayer as String] as? Int ?? -1
    }

    var signature: String {
        "\(id) \(pid) \(Int(bounds.width.rounded())) \(Int(bounds.height.rounded()))"
    }
}

private func onScreenWindows() -> [Window] {
    let windows = CGWindowListCopyWindowInfo([.optionOnScreenOnly, .excludeDesktopElements], kCGNullWindowID) as? [[String: Any]] ?? []
    return windows.filter { ($0[kCGWindowAlpha as String] as? Double ?? 1) > 0 }.compactMap(Window.init)
}

private func gameWindow() -> Window {
    let pids = Set(NSRunningApplication.runningApplications(withBundleIdentifier: gameBundle).map(\.processIdentifier))
    let candidates = onScreenWindows().filter { pids.contains($0.pid) && $0.layer == 0 && $0.bounds.width >= 300 && $0.bounds.height >= 250 }
    let main = candidates.filter { $0.title == "Minesweeper Variants" || $0.title == "14 Minesweeper Variants" }
    if main.count == 1 { return main[0] }
    if main.isEmpty && candidates.count == 1 { return candidates[0] }
    fail(candidates.isEmpty ? "请将扫雷游戏窗口放在当前桌面，保持窗口未最小化。" : "检测到多个扫雷游戏窗口，请只保留一个再试。")
}

private let args = Array(CommandLine.arguments.dropFirst())
guard let command = args.first, ["window", "click", "play", "play-focused"].contains(command) else { fail("无效的窗口操作。") }
guard CGPreflightPostEventAccess() else { fail("请在 macOS「隐私与安全性 → 辅助功能」允许启动后端的终端控制游戏。") }
private let initial = gameWindow()
if command == "window" {
    print(initial.signature)
    exit(0)
}
private let auto = command != "click"
private let focusLost = auto ? "游戏窗口已失去焦点，已停止自动游玩。" : "游戏窗口已失去焦点，已停止重放。"
guard args.count >= 6, args.count <= (auto ? 261 : 13), args[1...4].joined(separator: " ") == initial.signature,
      let app = NSRunningApplication(processIdentifier: initial.pid), app.bundleIdentifier == gameBundle else {
    fail("游戏窗口已变化，已停止重放。")
}
private let actions: [(CGMouseButton, Double, Double)] = args.dropFirst(5).map { raw in
    let parts = raw.split(separator: ",")
    guard parts.count == 3, (parts[0] == "L" || parts[0] == "R"),
          let x = Double(parts[1]), let y = Double(parts[2]), x > 0.01, x < 0.99, y > 0.01, y < 0.99 else {
        fail("重放坐标无效。")
    }
    return (parts[0] == "L" ? .left : .right, x, y)
}

if NSWorkspace.shared.frontmostApplication?.processIdentifier != initial.pid {
    guard command != "play-focused" else { fail("游戏窗口已失去焦点，已停止自动游玩。") }
    let axApp = AXUIElementCreateApplication(initial.pid)
    _ = AXUIElementSetAttributeValue(axApp, kAXFrontmostAttribute as CFString, kCFBooleanTrue)
    for _ in 0..<20 {
        if NSWorkspace.shared.frontmostApplication?.processIdentifier == initial.pid { break }
        usleep(50_000)
    }
    if NSWorkspace.shared.frontmostApplication?.processIdentifier != initial.pid,
       let url = app.bundleURL, !app.isTerminated {
        // On macOS 14+ activate() from a non-active process is only a request.
        // Launch Services can bring the already-running instance to the front.
        let config = NSWorkspace.OpenConfiguration()
        config.activates = true
        config.createsNewApplicationInstance = false
        config.addsToRecentItems = false
        NSWorkspace.shared.openApplication(at: url, configuration: config)
        for _ in 0..<24 {
            if NSWorkspace.shared.frontmostApplication?.processIdentifier == initial.pid { break }
            RunLoop.current.run(until: Date().addingTimeInterval(0.05))
        }
    }
    usleep(120_000)
}

for (button, x, y) in actions {
    let window = gameWindow()
    guard window.signature == initial.signature else {
        fail("游戏窗口已变化，已停止点击。")
    }
    guard NSWorkspace.shared.frontmostApplication?.processIdentifier == window.pid else {
        fail(focusLost)
    }
    let point = CGPoint(x: window.bounds.minX + window.bounds.width * x, y: window.bounds.minY + window.bounds.height * y)
    var displayCount: UInt32 = 0
    guard CGGetDisplaysWithPoint(point, 0, nil, &displayCount) == .success, displayCount > 0,
          onScreenWindows().first(where: { $0.layer == 0 && $0.bounds.contains(point) })?.id == window.id else {
        fail("游戏点击位置被遮挡或不在屏幕内，已停止重放。")
    }
    let left = button == .left
    guard let move = CGEvent(mouseEventSource: nil, mouseType: .mouseMoved, mouseCursorPosition: point, mouseButton: .left),
          let down = CGEvent(mouseEventSource: nil, mouseType: left ? .leftMouseDown : .rightMouseDown, mouseCursorPosition: point, mouseButton: button),
          let up = CGEvent(mouseEventSource: nil, mouseType: left ? .leftMouseUp : .rightMouseUp, mouseCursorPosition: point, mouseButton: button) else {
        fail("无法生成鼠标事件。")
    }
    for event in [down, up] {
        event.flags = []
        event.setIntegerValueField(.mouseEventClickState, value: 1)
    }
    // The board uses the hovered cell on mouse-down. A click at a new position
    // without a preceding motion event can be ignored, even with valid coordinates.
    move.flags = []
    move.post(tap: .cghidEventTap)
    usleep(45_000)
    guard NSWorkspace.shared.frontmostApplication?.processIdentifier == window.pid else {
        fail(focusLost)
    }
    down.post(tap: .cghidEventTap)
    usleep(35_000)
    up.post(tap: .cghidEventTap)
    usleep(70_000)
}
