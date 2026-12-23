using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Net;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;

namespace HintServer
{
    static class Replay
    {
        const int MaxBatch = 8;
        static readonly string Helper = Path.Combine(AppContext.BaseDirectory, "game-replay");
        // HttpListener dispatches one request at a time. Only the latest frame can authorize clicks.
        record Frame(string Token, string Window, string Origin, long Time);
        static Frame pending;
        record HardRoundCandidate(Board Board, int[] Moves, AutoplayRound Round, string Origin, long Time);
        static HardRoundCandidate hardRoundCandidate;
        const string HardRoundsEnv = "MSV_HARD_ROUNDS_PATH", HardRoundsFile = "hard-rounds.jsonl";
        record ReviewProblem(DateTimeOffset timestamp, string source, string level, string variant, int? total,
            string[] grid, int? target, int[] clues, bool? useConn, bool? useTotal, bool? useQuad, bool? useTriple = null, bool? useOutside = null);

        internal static void Handle(HttpListenerContext ctx)
        {
            var req = ctx.Request;
            var res = ctx.Response;
            var origin = req.Headers["Origin"];
            if (origin != "http://127.0.0.1:8769" && origin != "http://localhost:8769")
            {
                Reply(403, "请从本地提示工具页面操作游戏。");
                return;
            }
            res.Headers["Access-Control-Allow-Origin"] = origin;
            res.Headers["Vary"] = "Origin";
            res.Headers["Cache-Control"] = "no-store";
            res.Headers["Access-Control-Allow-Methods"] = "GET, POST, OPTIONS";
            res.Headers["Access-Control-Allow-Headers"] = "Content-Type";
            res.Headers["Access-Control-Expose-Headers"] = "X-Replay-Token, X-Replay-Window";
            if (req.HttpMethod == "OPTIONS") { Reply(204); return; }
            var path = req.Url.AbsolutePath;
            if (path is not ("/replay/long-proof" or "/replay/review-problems" or "/replay/review-problems/multi" or
                "/replay/review-problems/liar" or "/replay/review-problems/multi-liar" or "/replay/review-problems/wall") &&
                (!OperatingSystem.IsMacOS() || !File.Exists(Helper)))
            {
                Reply(503, "本地后端没有原生重放组件。");
                return;
            }
            try
            {
                switch ((req.HttpMethod, path))
                {
                    case ("GET", "/replay/health"):
                        Send(200, "application/json", JsonSerializer.SerializeToUtf8Bytes(new {
                            rules = new[] { "conn", "outside", "quad", "triple", "multi", "liar", "wall" }
                        }));
                        break;
                    case ("GET", "/replay/health/multi"):
                    case ("GET", "/replay/health/liar"):
                        Reply(200, "OK");
                        break;
                    case ("POST", "/replay/moves"):
                    case ("POST", "/replay/moves/multi"):
                    case ("POST", "/replay/moves/liar"):
                        using (var json = ReadRequest())
                        {
                            var obj = json.RootElement;
                            var grid = obj.GetProperty("grid").EnumerateArray().Select(row => row.GetString()).ToArray();
                            int n = grid.Length;
                            int total = obj.GetProperty("total").GetInt32();
                            bool multi = path == "/replay/moves/multi" || ReadOptionalFlag(obj, "multi");
                            bool liar = path == "/replay/moves/liar" || ReadOptionalFlag(obj, "liar");
                            bool wall = ReadOptionalFlag(obj, "wall");
                            if ((wall && (multi || liar)) || !ValidGrid(grid, multi, liar, wall) || total < -1 || total > n * n)
                                throw new FormatException();
                            var board = new Board { N = n, Grid = grid, Total = total, Multi = multi, Liar = liar, WallMode = wall,
                                Conn = ReadOptionalFlag(obj, "conn"), Outside = ReadOptionalFlag(obj, "outside"), Quad = ReadOptionalFlag(obj, "quad"), Triple = ReadOptionalFlag(obj, "triple") };
                            var autoplay = obj.TryGetProperty("autoplay", out var meta) ? ReadAutoplay(meta) : null;
                            var moves = Program.ForcedMoves(board);
                            if (autoplay != null)
                                hardRoundCandidate = moves.Count(v => v != -1) == 1
                                    ? new(board, moves, autoplay, origin, Environment.TickCount64)
                                    : null;
                            Send(200, "application/json", JsonSerializer.SerializeToUtf8Bytes(moves));
                        }
                        break;
                    case ("POST", "/replay/hard-round"):
                        using (var json = ReadRequest())
                        {
                            var round = ReadAutoplay(json.RootElement);
                            var candidate = hardRoundCandidate;
                            if (candidate == null || candidate.Round != round || candidate.Origin != origin ||
                                Environment.TickCount64 - candidate.Time > 15000)
                            {
                                Reply(409, "该轮难题记录已失效。");
                                return;
                            }
                            RecordHardRound(candidate.Board, candidate.Moves, candidate.Round);
                            hardRoundCandidate = null;
                            Reply(200, "OK");
                        }
                        break;
                    case ("POST", "/replay/long-proof"):
                        using (var json = ReadRequest(2 * 1024 * 1024, 256))
                        {
                            var obj = json.RootElement;
                            int steps = obj.GetProperty("steps").GetInt32(), branches = obj.GetProperty("branches").GetInt32();
                            var proof = obj.GetProperty("proof");
                            if (steps < 1 || branches < 0 || (steps < 12 && branches < 4) ||
                                !proof.GetProperty("verified").GetBoolean())
                                throw new FormatException();
                            AppendArchive("MSV_LONG_PROOFS_PATH", "long-proofs.jsonl", "长证明",
                                new { timestamp = DateTimeOffset.UtcNow, steps, branches, proof });
                            Reply(200, "OK");
                        }
                        break;
                    case ("GET", "/replay/review-problems"):
                        // Reading a problem for review does not send the autoplay solution.
                        Send(200, "application/json", JsonSerializer.SerializeToUtf8Bytes(ReadReviewProblems().Reverse()));
                        break;
                    case ("POST", "/replay/review-problems"):
                    case ("POST", "/replay/review-problems/multi"):
                    case ("POST", "/replay/review-problems/liar"):
                    case ("POST", "/replay/review-problems/multi-liar"):
                    case ("POST", "/replay/review-problems/wall"):
                        using (var json = ReadRequest())
                        {
                            var problem = ReadReviewProblem(json.RootElement,
                                path is "/replay/review-problems/multi" or "/replay/review-problems/multi-liar",
                                path is "/replay/review-problems/liar" or "/replay/review-problems/multi-liar",
                                path == "/replay/review-problems/wall");
                            var added = !ReadReviewProblems().Any(p => p.target == problem.target &&
                                p.variant == problem.variant && p.total == problem.total &&
                                (p.clues ?? Array.Empty<int>()).SequenceEqual(problem.clues) &&
                                p.useConn == problem.useConn && p.useTotal == problem.useTotal &&
                                (p.useQuad ?? false) == (problem.useQuad ?? false) &&
                                (p.useTriple ?? false) == (problem.useTriple ?? false) &&
                                (p.useOutside ?? false) == (problem.useOutside ?? false) &&
                                p.grid.SequenceEqual(problem.grid));
                            if (added) AppendArchive(HardRoundsEnv, HardRoundsFile, "难题", problem);
                            Send(200, "application/json", JsonSerializer.SerializeToUtf8Bytes(new { added }));
                        }
                        break;
                    case ("POST", "/replay/frame"):
                        pending = null;
                        var window = Run(Helper, "window").Split(' ', StringSplitOptions.RemoveEmptyEntries);
                        if (window.Length != 4) throw new InvalidOperationException("无法定位游戏窗口。");
                        var tmp = Path.GetTempFileName();
                        try
                        {
                            Run("/usr/sbin/screencapture", "-x", "-o", "-t", "png", "-l", window[0], tmp);
                            var png = File.ReadAllBytes(tmp);
                            if (png.Length < 24 || png[0] != 137 || png[1] != 80)
                                throw new InvalidOperationException("未能抓取游戏窗口。");
                            var w = System.Buffers.Binary.BinaryPrimitives.ReadInt32BigEndian(png.AsSpan(16, 4));
                            var h = System.Buffers.Binary.BinaryPrimitives.ReadInt32BigEndian(png.AsSpan(20, 4));
                            var expected = double.Parse(window[2], CultureInfo.InvariantCulture) / double.Parse(window[3], CultureInfo.InvariantCulture);
                            if (w <= 0 || h <= 0 || Math.Abs(w / (double)h / expected - 1) > 0.01 ||
                                Run(Helper, "window") != string.Join(' ', window))
                                throw new InvalidOperationException("截图期间游戏窗口发生变化，请再试一次。");
                            var token = Convert.ToHexString(RandomNumberGenerator.GetBytes(20));
                            pending = new Frame(token, string.Join(' ', window), origin, Environment.TickCount64);
                            res.Headers["X-Replay-Token"] = token;
                            res.Headers["X-Replay-Window"] = window[0] + ":" + window[1];
                            Send(200, "image/png", png);
                        }
                        finally { File.Delete(tmp); }
                        break;
                    case ("POST", "/replay/click"):
                        using (var json = ReadRequest(32768))
                        {
                            var obj = json.RootElement;
                            var token = obj.GetProperty("token").GetString();
                            var frame = pending;
                            if (frame == null || frame.Token != token || frame.Origin != origin ||
                                Environment.TickCount64 - frame.Time > 15000)
                            {
                                Reply(409, "游戏截图已失效，请重试。");
                                return;
                            }
                            pending = null;
                            var auto = obj.TryGetProperty("auto", out var autoplay) && autoplay.GetBoolean();
                            var focused = auto && obj.TryGetProperty("focused", out var focus) && focus.GetBoolean();
                            var clicks = obj.GetProperty("clicks");
                            if (clicks.GetArrayLength() < 1 || clicks.GetArrayLength() > (auto ? 256 : MaxBatch))
                            {
                                Reply(400, "单批点击数量无效。");
                                return;
                            }
                            var actions = clicks.EnumerateArray().Select(click =>
                            {
                                var button = click.GetProperty("button").GetString();
                                var x = click.GetProperty("x").GetDouble();
                                var y = click.GetProperty("y").GetDouble();
                                if ((button != "L" && button != "R") || !(x > 0.01 && x < 0.99 && y > 0.01 && y < 0.99))
                                    throw new FormatException();
                                return FormattableString.Invariant($"{button},{x:R},{y:R}");
                            }).ToArray();
                            var command = !auto ? "click" : focused ? "play-focused" : "play";
                            // Full batches can spend 256 × 150 ms on native mouse events alone.
                            RunWithTimeout(auto ? 55000 : 6000, Helper, new[] { command }.Concat(frame.Window.Split(' ')).Concat(actions).ToArray());
                            Reply(200, "OK");
                        }
                        break;
                    default: Reply(404, "未知的重放请求。"); break;
                }
            }
            catch (Exception e) when (e is JsonException or FormatException or InvalidOperationException or KeyNotFoundException or OverflowException or IOException)
            {
                var msg = e is InvalidOperationException or IOException ? e.Message : "无效的重放请求。";
                Reply(e is InvalidOperationException or IOException ? 409 : 400, msg);
            }

            JsonDocument ReadRequest(int maxSize = 4096, int maxDepth = 64)
            {
                if (req.ContentLength64 < 1 || req.ContentLength64 > maxSize || req.ContentType?.Split(';')[0] != "application/json")
                    throw new FormatException();
                return JsonDocument.Parse(req.InputStream, new JsonDocumentOptions { MaxDepth = maxDepth });
            }

            void Reply(int status, string msg = "") => Send(status, "text/plain; charset=utf-8", Encoding.UTF8.GetBytes(msg));
            void Send(int status, string type, byte[] bytes)
            {
                res.StatusCode = status;
                res.ContentType = type;
                res.ContentLength64 = bytes.Length;
                if (bytes.Length > 0) res.OutputStream.Write(bytes);
                res.Close();
            }
        }

        record AutoplayRound(Guid RunId, int Round, string Level);

        static bool ValidGrid(string[] grid, bool multi = false, bool liar = false, bool wall = false) => grid?.Length is >= 2 and <= 16 &&
            grid.All(row => row?.Length == grid.Length && row.All(ch => ch is '.' or '?' or 'F' || IsClue(ch, multi, liar, wall)));

        static bool IsClue(char ch, bool multi, bool liar, bool wall) => wall ? Wall.Decode(ch) >= 0 :
            Board.ClueValue(ch) is int v && v >= 0 && v <= (multi ? 12 : 8) + (liar ? 1 : 0);

        static bool ReadOptionalFlag(JsonElement obj, string name) =>
            obj.TryGetProperty(name, out var flag) && flag.GetBoolean();

        static string Variant(bool conn, bool quad, bool multi = false, bool liar = false, bool wall = false, bool triple = false, bool outside = false)
        {
            var rules = (conn ? "C" : "") + (outside ? "O" : "") + (quad ? "Q" : "") + (multi ? "M" : "") + (liar ? "L" : "") + (wall ? "W" : "") + (triple ? "T" : "");
            return rules.Length == 0 ? "V" : rules;
        }

        static ReviewProblem ReadReviewProblem(JsonElement obj, bool multi, bool liar, bool wall)
        {
            var source = obj.GetProperty("source").GetString();
            var grid = obj.GetProperty("grid").EnumerateArray().Select(row => row.GetString()).ToArray();
            if (source is not ("manual" or "proof") || !ValidGrid(grid, multi, liar, wall)) throw new FormatException();
            var n = grid.Length;
            var conn = obj.GetProperty("conn").GetBoolean();
            var quad = ReadOptionalFlag(obj, "quad");
            var triple = ReadOptionalFlag(obj, "triple");
            var outside = ReadOptionalFlag(obj, "outside");
            int? total = obj.GetProperty("total").Deserialize<int?>();
            int? target = obj.GetProperty("target").Deserialize<int?>();
            var clues = obj.GetProperty("clues").EnumerateArray().Select(c => c.GetInt32()).Distinct().Order().ToArray();
            var useConn = obj.GetProperty("useConn").GetBoolean();
            var useQuad = ReadOptionalFlag(obj, "useQuad");
            var useTriple = ReadOptionalFlag(obj, "useTriple");
            var useOutside = ReadOptionalFlag(obj, "useOutside");
            var useTotal = obj.GetProperty("useTotal").GetBoolean();
            if (total < 0 || total > n * n || (useConn && !conn) || (useOutside && !outside) || (useQuad && !quad) || (useTriple && !triple) || (useTotal && total == null) ||
                (source == "proof" && target == null) ||
                (target is int i && (!InBoard(i) || grid[i / n][i % n] != '.')) ||
                clues.Any(c => !InBoard(c) || !IsClue(grid[c / n][c % n], multi, liar, wall)))
                throw new FormatException();
            return new(DateTimeOffset.UtcNow, source, null, Variant(conn, quad, multi, liar, wall, triple, outside), total, grid, target, clues, useConn, useTotal, useQuad, useTriple, useOutside);
            bool InBoard(int cell) => cell >= 0 && cell < n * n;
        }

        static IEnumerable<ReviewProblem> ReadReviewProblems()
        {
            var path = ArchivePath(HardRoundsEnv, HardRoundsFile);
            if (!File.Exists(path)) yield break;
            foreach (var line in File.ReadLines(path))
            {
                ReviewProblem entry;
                try { entry = JsonSerializer.Deserialize<ReviewProblem>(line); }
                catch (JsonException) { continue; }
                if (entry != null && ValidGrid(entry.grid, entry.variant?.Contains('M') == true,
                    entry.variant?.Contains('L') == true, entry.variant?.Contains('W') == true))
                    yield return entry.source == null ? entry with { source = "autoplay" } : entry;
            }
        }

        static AutoplayRound ReadAutoplay(JsonElement meta)
        {
            if (meta.ValueKind != JsonValueKind.Object ||
                !Guid.TryParseExact(meta.GetProperty("runId").GetString(), "D", out var runId)) throw new FormatException();
            var round = meta.GetProperty("round").GetInt32();
            var level = meta.GetProperty("level").GetString();
            if (round is < 1 or > 256 || level?.Length > 64) throw new FormatException();
            return new(runId, round, level);
        }

        static void RecordHardRound(Board board, int[] moves, AutoplayRound autoplay)
        {
            var i = Array.FindIndex(moves, v => v != -1);
            var entry = new
            {
                timestamp = DateTimeOffset.UtcNow,
                runId = autoplay.RunId,
                round = autoplay.Round,
                level = autoplay.Level,
                variant = Variant(board.Conn, board.Quad, board.Multi, board.Liar, board.WallMode, board.Triple, board.Outside),
                total = board.Total >= 0 ? (int?)board.Total : null,
                grid = board.Grid,
                move = new { row = i / board.N + 1, col = i % board.N + 1, isMine = moves[i] == 1 },
            };
            AppendArchive(HardRoundsEnv, HardRoundsFile, "难题", entry);
        }

        static string ArchivePath(string envVar, string fileName)
        {
            var path = Environment.GetEnvironmentVariable(envVar);
            return !string.IsNullOrWhiteSpace(path) ? path : Path.Combine(
                Environment.GetFolderPath(Environment.SpecialFolder.UserProfile),
                "Library", "Application Support", "14msv-hint-tool", fileName);
        }

        static void AppendArchive(string envVar, string fileName, string label, object entry)
        {
            var path = ArchivePath(envVar, fileName);
            try
            {
                Directory.CreateDirectory(Path.GetDirectoryName(Path.GetFullPath(path)));
                File.AppendAllText(path, JsonSerializer.Serialize(entry) + "\n");
            }
            catch (Exception e) when (e is IOException or UnauthorizedAccessException or ArgumentException)
            {
                throw new InvalidOperationException("无法写入" + label + "记录：" + e.Message, e);
            }
        }

        static string Run(string file, params string[] args) => RunWithTimeout(6000, file, args);

        static string RunWithTimeout(int timeout, string file, params string[] args)
        {
            var start = new ProcessStartInfo(file) { RedirectStandardOutput = true, RedirectStandardError = true, UseShellExecute = false };
            foreach (var arg in args) start.ArgumentList.Add(arg);
            using var process = Process.Start(start);
            var output = process.StandardOutput.ReadToEndAsync();
            var error = process.StandardError.ReadToEndAsync();
            if (!process.WaitForExit(timeout))
            {
                process.Kill(true);
                throw new InvalidOperationException("本地游戏操作超时。");
            }
            if (process.ExitCode != 0)
                throw new InvalidOperationException(file == Helper ? error.GetAwaiter().GetResult().Trim() : "无法截取游戏窗口，请检查终端的屏幕录制权限。");
            return output.GetAwaiter().GetResult().Trim();
        }
    }
}
