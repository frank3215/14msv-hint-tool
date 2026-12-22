// Prints the CGWindowNumber of the largest "14 Minesweeper Variants" window.
// Uses optionAll (not only on-screen) so it still works when the game is
// behind another app / on another Space; minimized windows are skipped by size.
import CoreGraphics
import Foundation

let opts: CGWindowListOption = [.optionAll, .excludeDesktopElements]
var best = 0
var bestArea = 0.0
if let info = CGWindowListCopyWindowInfo(opts, kCGNullWindowID) as? [[String: Any]] {
  for w in info {
    let owner = (w[kCGWindowOwnerName as String] as? String) ?? ""
    let layer = (w[kCGWindowLayer as String] as? Int) ?? 0
    let num = (w[kCGWindowNumber as String] as? Int) ?? 0
    if layer == 0 && owner.contains("Minesweeper") {
      let b = w[kCGWindowBounds as String] as? [String: Any] ?? [:]
      let bw = (b["Width"] as? NSNumber)?.doubleValue ?? 0
      let bh = (b["Height"] as? NSNumber)?.doubleValue ?? 0
      if bw * bh > bestArea { bestArea = bw * bh; best = num }
    }
  }
}
if best > 0 && bestArea > 10000 { print(best) }
