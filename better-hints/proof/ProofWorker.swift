import Foundation
import JavaScriptCore
import Darwin

// The game can discard a request while the worker is about to reply.
signal(SIGPIPE, SIG_IGN)

func respond(_ json: String) {
    Data(json.utf8).withUnsafeBytes { bytes in
        guard let start = bytes.baseAddress else { return }
        var offset = 0
        while offset < bytes.count {
            let count = write(STDOUT_FILENO, start + offset, bytes.count - offset)
            if count < 0 && errno == EINTR { continue }
            if count <= 0 { return }
            offset += count
        }
    }
}

do {
    let sourceURL = URL(fileURLWithPath: CommandLine.arguments[0]).deletingLastPathComponent()
        .appendingPathComponent("proof.js")
    let source = try String(contentsOf: sourceURL, encoding: .utf8)
    let request = String(decoding: FileHandle.standardInput.readDataToEndOfFile(), as: UTF8.self)
    let context = JSContext()!
    var failure: String?
    context.exceptionHandler = { _, error in failure = error?.toString() }
    context.evaluateScript(source, withSourceURL: sourceURL)
    let result = context.objectForKeyedSubscript("makeSidebarProof")?.call(withArguments: [request])
    if let failure = failure {
        throw NSError(domain: "14MSV Better Hints", code: 1, userInfo: [NSLocalizedDescriptionKey: failure])
    }
    respond(result?.toString() ?? #"{"error":"证明器未返回结果。"}"#)
} catch {
    let data = try! JSONEncoder().encode(["error": error.localizedDescription])
    respond(String(decoding: data, as: UTF8.self))
}
