using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Net;
using System.Numerics;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Text;
using CSPCore;

namespace HintServer
{
    class Candidate
    {
        public char Kind; // 'C' clue, 'K' conn, 'Q' quad, 'T' total
        public int Cell;
        public int Value;
        public int R, C;
    }

    class Board
    {
        public int N;
        public string[] Grid; // '.' unknown, '?' question, 'F' flag, 0-9/A-C clue
        public bool Conn;
        public bool Outside;
        public bool Quad;
        public bool Triple;
        public bool Domino;
        public bool Multi;
        public bool Liar;
        public bool WallMode;
        public bool Cancellation; // [N] signed difference of checker-color mine counts
        public bool Cross; // [X] plus-line region: centre + axis distances 1..2
        internal static int ClueValue(char ch) => "0123456789ABCD".IndexOf(ch);
        public int Total;
        public int TargetCell = -1, TargetVal = -1, Cost = 0, Limit = 60;
    }

    class ResultHint
    {
        public int Cell, Value, Cost;
        public List<int> Evidence; // candidate indices
    }

    class Program
    {
        static void Main(string[] args)
        {
            NativeLibrary.SetDllImportResolver(typeof(Solver).Assembly, Resolve);
            int port = args.Length > 0 ? int.Parse(args[0]) : 8765;
            var listener = new HttpListener();
            listener.Prefixes.Add($"http://127.0.0.1:{port}/");
            listener.Start();
            Console.WriteLine($"HintServer listening on http://127.0.0.1:{port}/");
            while (true)
            {
                var ctx = listener.GetContext();
                try { Handle(ctx); }
                catch (Exception e)
                {
                    try { Respond(ctx, 500, "ERR " + e.Message + "\n"); } catch { }
                }
            }
        }
        static IntPtr Resolve(string name, Assembly asm, DllImportSearchPath? p)
        {
            if (name == "csugar") return NativeLibrary.Load(Path.Combine(AppContext.BaseDirectory, "libcsugar.dylib"));
            return IntPtr.Zero;
        }
        static void Respond(HttpListenerContext ctx, int code, string body)
        {
            ctx.Response.StatusCode = code;
            ctx.Response.Headers["Access-Control-Allow-Origin"] = "*";
            ctx.Response.Headers["Access-Control-Allow-Methods"] = "GET, POST, OPTIONS";
            ctx.Response.Headers["Access-Control-Allow-Headers"] = "Content-Type";
            var buf = Encoding.UTF8.GetBytes(body);
            ctx.Response.ContentType = "text/plain; charset=utf-8";
            ctx.Response.ContentLength64 = buf.Length;
            ctx.Response.OutputStream.Write(buf, 0, buf.Length);
            ctx.Response.Close();
        }
        static void Handle(HttpListenerContext ctx)
        {
            var req = ctx.Request;
            if (req.Url.AbsolutePath.StartsWith("/replay/", StringComparison.Ordinal)) { Replay.Handle(ctx); return; }
            if (req.HttpMethod == "OPTIONS") { Respond(ctx, 200, ""); return; }
            if (req.Url.AbsolutePath == "/health") { Respond(ctx, 200, "OK HintServer triple domino cancellation cross\n"); return; }
            var path = req.Url.AbsolutePath;
            if (path is not ("/hint" or "/alts" or "/hint/wall" or "/alts/wall" or "/hint/multi" or "/alts/multi" or
                "/hint/liar" or "/alts/liar" or "/hint/multi-liar" or "/alts/multi-liar") ||
                req.HttpMethod != "POST") { Respond(ctx, 404, "not found\n"); return; }
            string body;
            using (var sr = new StreamReader(req.InputStream, Encoding.UTF8)) body = sr.ReadToEnd();
            var sw = Stopwatch.StartNew();
            var board = ParseBoard(body);
            board.Multi = path.EndsWith("/multi", StringComparison.Ordinal) || path.EndsWith("/multi-liar", StringComparison.Ordinal);
            board.Liar = path.EndsWith("/liar", StringComparison.Ordinal) || path.EndsWith("/multi-liar", StringComparison.Ordinal);
            board.WallMode = path.EndsWith("/wall", StringComparison.Ordinal);
            string res = path.StartsWith("/alts", StringComparison.Ordinal) ? ComputeAlts(board, sw) : ComputeHints(board, sw);
            Respond(ctx, 200, res);
        }
        static Board ParseBoard(string body)
        {
            var lines = body.Replace("\r", "").Split('\n');
            var b = new Board { N = 8, Conn = false, Total = -1, Grid = new string[8] };
            int gi = 0;
            bool inGrid = false;
            foreach (var raw in lines)
            {
                var line = raw.Trim();
                if (line.Length == 0) continue;
                if (inGrid)
                {
                    if (gi < b.Grid.Length) b.Grid[gi++] = line;
                    continue;
                }
                if (line.Equals("GRID")) { inGrid = true; continue; }
                var parts = line.Split(' ', StringSplitOptions.RemoveEmptyEntries);
                if (parts.Length >= 2)
                {
                    if (parts[0] == "N") { b.N = int.Parse(parts[1]); b.Grid = new string[b.N]; }
                    else if (parts[0] == "CONN") b.Conn = parts[1] == "1";
                    else if (parts[0] == "OUTSIDE") b.Outside = parts[1] == "1";
                    else if (parts[0] == "QUAD") b.Quad = parts[1] == "1";
                    else if (parts[0] == "TRIPLE") b.Triple = parts[1] == "1";
                    else if (parts[0] == "DOMINO") b.Domino = parts[1] == "1";
                    else if (parts[0] == "CANCELLATION" || parts[0] == "NEG") b.Cancellation = parts[1] == "1" || parts[1] == "true";
                    else if (parts[0] == "CROSS" || parts[0] == "X") b.Cross = parts[1] == "1" || parts[1] == "true";
                    else if (parts[0] == "TOTAL") b.Total = int.Parse(parts[1]);
                    else if (parts[0] == "TARGET") { b.TargetCell = int.Parse(parts[1]); b.TargetVal = int.Parse(parts[2]); }
                    else if (parts[0] == "COST") b.Cost = int.Parse(parts[1]);
                    else if (parts[0] == "LIMIT") b.Limit = int.Parse(parts[1]);
                }
            }
            return b;
        }

        class Ctx
        {
            public int N;
            public string[] Grid;
            public List<Candidate> Cands = new List<Candidate>();
            public int[,] Facts; // -1 unknown, 0 safe, 1 mine
            public bool Multi;
            public bool Liar;
            public bool WallMode;
            public bool Cancellation;
            public bool Cross;
            public int M;
        }

        static Ctx BuildCtx(Board b)
        {
            int N = b.N;
            var c = new Ctx { N = N, Grid = b.Grid, Facts = new int[N, N], Multi = b.Multi, Liar = b.Liar, WallMode = b.WallMode, Cancellation = b.Cancellation, Cross = b.Cross };
            for (int r = 0; r < N; r++) for (int cc = 0; cc < N; cc++)
            {
                char ch = b.Grid[r][cc];
                int value = b.WallMode ? Wall.Decode(ch) : Board.ClueValue(ch);
                if (value >= 0) { c.Facts[r, cc] = 0; c.Cands.Add(new Candidate { Kind = 'C', Cell = r * N + cc, Value = value, R = r, C = cc }); }
                else if (ch == '?') c.Facts[r, cc] = 0;
                else if (ch == 'F') c.Facts[r, cc] = 1;
                else if (ch == '.') c.Facts[r, cc] = -1;
                else throw new FormatException("Invalid clue code.");
            }
            if (b.Conn) c.Cands.Add(new Candidate { Kind = 'K' });
            if (b.Outside) c.Cands.Add(new Candidate { Kind = 'O' });
            if (b.Quad) c.Cands.Add(new Candidate { Kind = 'Q' });
            if (b.Triple) c.Cands.Add(new Candidate { Kind = 'X' });
            if (b.Domino) c.Cands.Add(new Candidate { Kind = 'D' });
            if (b.Total >= 0) c.Cands.Add(new Candidate { Kind = 'T', Value = b.Total });
            c.M = c.Cands.Count;
            return c;
        }

        // Build a CSPCore solver with facts, optional flip literal, and selected candidate constraints.
        static (Solver, BoolArray2D) BuildSolver(Ctx c, BigInteger? mask, int flipCell = -1, int flipVal = -1)
        {
            int N = c.N;
            var s = new Solver();
            var isBomb = s.BoolArray(N, N);
            for (int r = 0; r < N; r++) for (int q = 0; q < N; q++)
            {
                if (c.Facts[r, q] == 1) s.Ensure(isBomb[r, q]);
                else if (c.Facts[r, q] == 0) s.Ensure(~isBomb[r, q]);
            }
            for (int i = 0; i < c.M; i++)
            {
                if (mask is BigInteger selected && (selected & (BigInteger.One << i)).IsZero) continue;
                var cd = c.Cands[i];
                if (cd.Kind == 'C') s.Ensure(c.WallMode ? Wall.Constraint(isBomb, N, cd.R, cd.C, cd.Value)
                    : MakeClue(isBomb, N, cd.R, cd.C, cd.Value, c.Multi, c.Liar, c.Cancellation, c.Cross));
                else if (cd.Kind == 'K') s.Ensure(MakeConn(isBomb, N));
                else if (cd.Kind == 'O') EnsureOutside(s, isBomb, N);
                else if (cd.Kind == 'Q')
                    for (int r = 0; r < N - 1; r++) for (int q = 0; q < N - 1; q++)
                        s.Ensure(isBomb[r, q] | isBomb[r + 1, q] | isBomb[r, q + 1] | isBomb[r + 1, q + 1]);
                else if (cd.Kind == 'X')
                    foreach (var (a, b, d) in TripleBlocks(N))
                        s.Ensure(~isBomb[a / N, a % N] | ~isBomb[b / N, b % N] | ~isBomb[d / N, d % N]);
                else if (cd.Kind == 'D') EnsureDomino(s, isBomb, N);
                else if (cd.Kind == 'T') s.Ensure(MakeTotal(isBomb, N, cd.Value));
            }
            if (flipCell >= 0)
            {
                int fr = flipCell / N, fc = flipCell % N;
                if (flipVal == 1) s.Ensure(isBomb[fr, fc]); else s.Ensure(~isBomb[fr, fc]);
            }
            return (s, isBomb);
        }

        internal static int[] ForcedMoves(Board board)
        {
            var (solver, mines) = BuildSolver(BuildCtx(board), null);
            solver.AddAnswerKey(mines);
            if (!solver.SolveIrrefutably())
                throw new InvalidOperationException("棋盘上的线索、旗子与关卡规则互相矛盾。");

            int n = board.N;
            var moves = new int[n * n];
            Array.Fill(moves, -1);
            for (int r = 0; r < n; r++) for (int c = 0; c < n; c++)
                if (board.Grid[r][c] == '.' && ((BoolVar)mines[r, c]).Solution is bool mine)
                    moves[r * n + c] = mine ? 1 : 0;
            return moves;
        }
        static int MineWeight(int r, int c, bool multi) => multi && (r + c) % 2 == 1 ? 2 : 1;
        static int CancellationSign(int r, int c) => ((r + c) & 1) == 0 ? 1 : -1;
        // [X] plus-line region: centre plus the four axis arms at distances 1..2,
        // boundary-clipped. The four arms never overlap except at the centre.
        static List<(int r, int c)> CrossCells(int N, int r, int c)
        {
            var cells = new List<(int, int)> { (r, c) };
            for (int d = 1; d <= 2; d++)
                foreach (var (rr, cc) in new[] { (r - d, c), (r + d, c), (r, c - d), (r, c + d) })
                    if (rr >= 0 && rr < N && cc >= 0 && cc < N) cells.Add((rr, cc));
            return cells;
        }
        static BoolExpr MakeClue(BoolArray2D isBomb, int N, int r, int c, int val, bool multi, bool liar, bool cancellation = false, bool cross = false)
        {
            var terms = new List<IntExpr>();
            if (cross)
            {
                foreach (var (rr, cc) in CrossCells(N, r, c))
                    terms.Add(isBomb[rr, cc].Cond(1, 0));
                var crossSum = new IntArray1D(terms).Sum();
                return crossSum == val;
            }
            for (int dr = -1; dr <= 1; dr++) for (int dc = -1; dc <= 1; dc++)
            {
                if (dr == 0 && dc == 0) continue;
                int rr = r + dr, cc = c + dc;
                if (rr >= 0 && rr < N && cc >= 0 && cc < N)
                    terms.Add(isBomb[rr, cc].Cond(cancellation ? CancellationSign(rr, cc) : MineWeight(rr, cc, multi), 0));
            }
            var sum = new IntArray1D(terms).Sum();
            if (cancellation) return (sum == val) | (sum == -val);
            return liar ? (sum == val - 1) | (sum == val + 1) : sum == val;
        }
        static BoolExpr MakeConn(BoolArray2D isBomb, int N)
        {
            return Graph.ActiveVerticesConnected(isBomb, true);
        }
        static void EnsureOutside(Solver s, BoolArray2D mines, int n)
        {
            var safe = s.BoolArray(n, n);
            var extended = s.BoolArray(n + 2, n + 2);
            for (int r=0;r<n-1;r++) for (int c=0;c<n-1;c++) {
                var a=mines[r,c]; var b=mines[r,c+1]; var d=mines[r+1,c]; var e=mines[r+1,c+1];
                s.Ensure(a | ~b | ~d | e); s.Ensure(~a | b | d | ~e);
            }
            for (int r = 0; r < n; r++) for (int c = 0; c < n; c++)
            {
                s.Ensure((safe[r,c] & ~mines[r,c]) | (~safe[r,c] & mines[r,c]));
                s.Ensure((extended[r+1,c+1] & mines[r,c]) | (~extended[r+1,c+1] & ~mines[r,c]));
            }
            for (int r = 0; r < n + 2; r++) for (int c = 0; c < n + 2; c++)
                if (r == 0 || c == 0 || r == n + 1 || c == n + 1) s.Ensure(extended[r,c]);
            s.Ensure(Graph.ActiveVerticesConnected(safe, false));
            s.Ensure(Graph.ActiveVerticesConnected(extended, false));
        }
        static BoolExpr MakeTotal(BoolArray2D isBomb, int N, int val)
        {
            var terms = new List<IntExpr>();
            for (int r = 0; r < N; r++) for (int c = 0; c < N; c++) terms.Add(isBomb[r, c].Cond(1, 0));
            return new IntArray1D(terms).Sum() == val;
        }
        // Returns null if UNSAT, else model (bool mines flattened).
        static int SolveCalls = 0;
        static bool[] Solve(Ctx c, BigInteger mask, int flipCell = -1, int flipVal = -1)
        {
            SolveCalls++;
            var (s, isBomb) = BuildSolver(c, mask, flipCell, flipVal);
            if (!s.FindAnswer()) return null;
            var model = new bool[c.N * c.N];
            for (int r = 0; r < c.N; r++) for (int q = 0; q < c.N; q++)
                model[r * c.N + q] = ((BoolVar)isBomb[r, q]).Solution.Value;
            return model;
        }
        static IEnumerable<(int, int, int)> TripleBlocks(int N)
        {
            for (int r = 0; r < N; r++) for (int c = 0; c < N; c++)
                foreach (var (dr, dc) in new[] { (0, 1), (1, 0), (1, 1), (1, -1) })
                {
                    int rr = r + 2 * dr, cc = c + 2 * dc;
                    if (rr >= 0 && rr < N && cc >= 0 && cc < N)
                        yield return (r * N + c, (r + dr) * N + c + dc, rr * N + cc);
                }
        }

        // [D] every mine has exactly one in-board orthogonal mine neighbour.
        // Same clauses as engine.js addDominoClauses: for each cell v,
        // -x_v OR (at least one orth neighbour), plus one pairwise
        // -x_v -x_u -x_w clause for every pair of orth neighbours.
        static void EnsureDomino(Solver s, BoolArray2D isBomb, int N)
        {
            for (int r = 0; r < N; r++) for (int c = 0; c < N; c++)
            {
                var nb = new List<(int r, int c)>();
                if (r > 0) nb.Add((r - 1, c));
                if (r + 1 < N) nb.Add((r + 1, c));
                if (c > 0) nb.Add((r, c - 1));
                if (c + 1 < N) nb.Add((r, c + 1));
                BoolExpr atLeast = ~isBomb[r, c];
                foreach (var (nr, nc) in nb) atLeast = atLeast | isBomb[nr, nc];
                s.Ensure(atLeast);
                for (int i = 0; i < nb.Count; i++) for (int j = i + 1; j < nb.Count; j++)
                {
                    var (r1, c1) = nb[i]; var (r2, c2) = nb[j];
                    s.Ensure(~isBomb[r, c] | ~isBomb[r1, c1] | ~isBomb[r2, c2]);
                }
            }
        }

        static bool CheckDomino(bool[] model, int N)
        {
            for (int r = 0; r < N; r++) for (int c = 0; c < N; c++)
            {
                int v = r * N + c;
                if (!model[v]) continue;
                int partners = 0;
                if (r > 0 && model[v - N]) partners++;
                if (r + 1 < N && model[v + N]) partners++;
                if (c > 0 && model[v - 1]) partners++;
                if (c + 1 < N && model[v + 1]) partners++;
                if (partners != 1) return false;
            }
            return true;
        }
        static bool CheckCandidate(Candidate cd, bool[] model, int N, bool multi, bool liar, bool wall, bool cancellation = false, bool cross = false)
        {
            if (cd.Kind == 'C')
            {
                if (wall) return Wall.Read(model, N, cd.R, cd.C) == cd.Value;
                if (cross)
                {
                    int crossCount = 0;
                    foreach (var (rr, cc) in CrossCells(N, cd.R, cd.C))
                        if (model[rr * N + cc]) crossCount++;
                    return crossCount == cd.Value;
                }
                int sum = 0;
                for (int dr = -1; dr <= 1; dr++) for (int dc = -1; dc <= 1; dc++)
                {
                    if (dr == 0 && dc == 0) continue;
                    int rr = cd.R + dr, cc = cd.C + dc;
                    if (rr >= 0 && rr < N && cc >= 0 && cc < N && model[rr * N + cc])
                        sum += cancellation ? CancellationSign(rr, cc) : MineWeight(rr, cc, multi);
                }
                if (cancellation) return sum == cd.Value || sum == -cd.Value;
                return liar ? Math.Abs(sum - cd.Value) == 1 : sum == cd.Value;
            }
            if (cd.Kind == 'T')
            {
                int tcnt = 0;
                for (int i = 0; i < N * N; i++) if (model[i]) tcnt++;
                return tcnt == cd.Value;
            }
            if (cd.Kind == 'Q')
            {
                for (int r = 0; r < N - 1; r++) for (int c = 0; c < N - 1; c++)
                {
                    int i = r * N + c;
                    if (!model[i] && !model[i + 1] && !model[i + N] && !model[i + N + 1]) return false;
                }
                return true;
            }
            if (cd.Kind == 'X') return TripleBlocks(N).All(t => !model[t.Item1] || !model[t.Item2] || !model[t.Item3]);
            if (cd.Kind == 'D') return CheckDomino(model, N);
            if (cd.Kind == 'O')
            {
                var visited = new bool[N*N]; int safeComponents = 0;
                for (int i = 0; i < N*N; i++) if (!visited[i])
                {
                    bool mine = model[i], edge = false; var queue = new Queue<int>(); queue.Enqueue(i); visited[i] = true;
                    while (queue.Count > 0)
                    {
                        int v = queue.Dequeue(), r = v/N, c = v%N;
                        edge |= r == 0 || c == 0 || r == N-1 || c == N-1;
                        foreach (var (dr,dc) in new[] { (-1,0),(1,0),(0,-1),(0,1) })
                        {
                            int rr = r+dr, cc = c+dc;
                            if (rr < 0 || cc < 0 || rr >= N || cc >= N) continue;
                            int u = rr*N+cc; if (!visited[u] && model[u] == mine) { visited[u] = true; queue.Enqueue(u); }
                        }
                    }
                    if (mine && !edge || !mine && ++safeComponents > 1) return false;
                }
                return true;
            }
            // connected
            var mines = new List<int>();
            for (int i = 0; i < N * N; i++) if (model[i]) mines.Add(i);
            if (mines.Count <= 1) return true;
            var seen = new bool[N * N];
            var st = new Stack<int>();
            st.Push(mines[0]); seen[mines[0]] = true; int cnt = 1;
            while (st.Count > 0)
            {
                int v = st.Pop(); int r = v / N, q = v % N;
                for (int dr = -1; dr <= 1; dr++) for (int dc = -1; dc <= 1; dc++)
                {
                    if (dr == 0 && dc == 0) continue;
                    int rr = r + dr, cc = q + dc;
                    if (rr < 0 || rr >= N || cc < 0 || cc >= N) continue;
                    int u = rr * N + cc;
                    if (model[u] && !seen[u]) { seen[u] = true; cnt++; st.Push(u); }
                }
            }
            return cnt == mines.Count;
        }

        // Minimum hitting set (all weights 1) via iterative deepening DFS.
        static BigInteger MinHittingSet(List<BigInteger> sets, int m)
        {
            bool Dfs(BigInteger chosen, int count, int limit, ref BigInteger outMask)
            {
                BigInteger bestSet = 0; int bestCnt = m + 1;
                foreach (var sm in sets)
                {
                    if ((sm & chosen) != 0) continue;
                    int pc = Popcount(sm);
                    if (pc < bestCnt) { bestCnt = pc; bestSet = sm; if (pc == 1) break; }
                }
                if (bestSet == 0) { outMask = chosen; return true; }
                if (count == limit) return false;
                BigInteger tmp = bestSet;
                while (tmp != 0)
                {
                    BigInteger bit = tmp & -tmp; tmp -= bit;
                    if (Dfs(chosen | bit, count + 1, limit, ref outMask)) return true;
                }
                return false;
            }
            for (int k = 1; k <= m; k++)
            {
                BigInteger outMask = 0;
                if (Dfs(0, 0, k, ref outMask)) return outMask;
            }
            return 0;
        }
        static int Popcount(BigInteger x) { int c = 0; while (x != 0) { x &= x - 1; c++; } return c; }

        static string ComputeHints(Board board, Stopwatch sw)
        {
            var c = BuildCtx(board);
            SolveCalls = 0;
            var iterCounts = new List<int>();
            int N = c.N, n = N * N;
            var sb = new StringBuilder();
            var allMask = (BigInteger.One << c.M) - 1;
            // Backbone under all clues + [C]
            var baseModel = Solve(c, allMask);
            if (baseModel == null) return "ERR inconsistent\n";
            var backbone = new List<(int cell, int val)>();
            for (int i = 0; i < n; i++)
            {
                int r = i / N, q = i % N;
                if (c.Facts[r, q] != -1) continue;
                var flipModel = Solve(c, allMask, i, 1 - (baseModel[i] ? 1 : 0));
                if (flipModel == null) backbone.Add((i, baseModel[i] ? 1 : 0));
            }
            sb.Append("OK " + sw.ElapsedMilliseconds + " " + c.M + " " + backbone.Count + "\n");
            // Per-target minimal evidence via implicit hitting sets
            var hints = new List<ResultHint>();
            var unfound = new List<(int cell, int val)>();
            foreach (var (cell, val) in backbone)
            {
                var flipLiteral = 1 - val; // force opposite
                var model = Solve(c, 0, cell, flipLiteral);
                if (model == null) { unfound.Add((cell, val)); iterCounts.Add(0); continue; }
                var sets = new List<BigInteger>();
                var seenSets = new HashSet<BigInteger>();
                ResultHint found = null;
                int iters = 0;
                for (int iter = 0; iter < (board.Quad ? 1200 : 300); iter++)
                {
                    iters++;
                    BigInteger viol = 0;
                    for (int ci = 0; ci < c.M; ci++)
                    {
                        if (!CheckCandidate(c.Cands[ci], model, N, c.Multi, c.Liar, c.WallMode, c.Cancellation, c.Cross)) viol |= BigInteger.One << ci;
                    }
                    if (viol != 0 && seenSets.Add(viol)) sets.Add(viol);
                    if (sets.Count == 0) break;
                    var hs = MinHittingSet(sets, c.M);
                    if (hs == 0) break;
                    var testModel = Solve(c, hs, cell, flipLiteral);
                    if (testModel == null)
                    {
                        int cost = Popcount(hs);
                        var ev = new List<int>();
                        for (int ci = 0; ci < c.M; ci++) if ((hs & (BigInteger.One << ci)) != 0) ev.Add(ci);
                        found = new ResultHint { Cell = cell, Value = val, Cost = cost, Evidence = ev };
                        break;
                    }
                    model = testModel;
                }
                if (found != null) hints.Add(found); else unfound.Add((cell, val));
                iterCounts.Add(iters);
            }
            hints.Sort((a, b) => a.Cost != b.Cost ? a.Cost.CompareTo(b.Cost) : a.Cell.CompareTo(b.Cell));
            foreach (var h in hints)
            {
                var toks = new List<string>();
                foreach (var ci in h.Evidence)
                {
                    var cd = c.Cands[ci];
                    if (cd.Kind == 'C') toks.Add($"clue:{cd.Cell}:{cd.Value}");
                    else if (cd.Kind == 'K') toks.Add("conn");
                    else if (cd.Kind == 'O') toks.Add("outside");
                    else if (cd.Kind == 'Q') toks.Add("quad");
                    else if (cd.Kind == 'X') toks.Add("triple");
                    else if (cd.Kind == 'D') toks.Add("domino");
                    else toks.Add($"total:{cd.Value}");
                }
                sb.Append("H " + h.Cost + " " + h.Cell + " " + h.Value + " " + string.Join(" ", toks) + "\n");
            }
            foreach (var (cell, val) in unfound)
                sb.Append("U " + cell + " " + val + "\n");
            sb.Append("S " + SolveCalls + " " + string.Join(",", iterCounts) + "\n");
            sb.Append("DONE " + sw.ElapsedMilliseconds + "\n");
            return sb.ToString();
        }

        // All minimum-cost evidence sets for one fixed target cell:
        // enumerate k-subsets of candidates in increasing k; keep every subset S with
        //   S consistent (SAT)  and  S & (target = 1-val) UNSAT.
        // Request extras: TARGET <cell> <val>, optional COST <k> (known min cost), LIMIT <n>.
        static string ComputeAlts(Board board, Stopwatch sw)
        {
            var c = BuildCtx(board);
            int N = c.N, n = N * N, M = c.M;
            int cell = board.TargetCell, val = board.TargetVal;
            if (cell < 0 || cell >= n || (val != 0 && val != 1)) return "ERR bad target\n";
            int startK = board.Cost > 0 ? board.Cost : 1;
            if (startK > M) startK = M;
            int limit = board.Limit > 0 ? board.Limit : 60;
            SolveCalls = 0;
            var results = new List<(int k, BigInteger mask)>();
            int foundK = 0, total = 0;
            for (int k = startK; k <= M; k++)
            {
                int local = 0;
                void Rec(int start, int left, BigInteger mask)
                {
                    if (left == 0)
                    {
                        if (Solve(c, mask, cell, 1 - val) != null) return; // does not force
                        if (Solve(c, mask) == null) return;                // inconsistent subset
                        local++;
                        if (results.Count < limit) results.Add((k, mask));
                        return;
                    }
                    for (int i = start; i <= M - left; i++)
                        Rec(i + 1, left - 1, mask | (BigInteger.One << i));
                }
                Rec(0, k, 0);
                if (local > 0) { foundK = k; total = local; break; }
            }
            var sb = new StringBuilder();
            sb.Append("OK " + sw.ElapsedMilliseconds + " " + foundK + " " + total + " " + results.Count + "\n");
            foreach (var r in results)
            {
                var toks = new List<string>();
                for (int ci = 0; ci < M; ci++)
                {
                    if ((r.mask & (BigInteger.One << ci)) == 0) continue;
                    var cd = c.Cands[ci];
                    if (cd.Kind == 'C') toks.Add($"clue:{cd.Cell}:{cd.Value}");
                    else if (cd.Kind == 'K') toks.Add("conn");
                    else if (cd.Kind == 'O') toks.Add("outside");
                    else if (cd.Kind == 'Q') toks.Add("quad");
                    else if (cd.Kind == 'X') toks.Add("triple");
                    else if (cd.Kind == 'D') toks.Add("domino");
                    else toks.Add($"total:{cd.Value}");
                }
                sb.Append("A " + r.k + " " + cell + " " + val + " " + string.Join(" ", toks) + "\n");
            }
            sb.Append("DONE " + sw.ElapsedMilliseconds + "\n");
            return sb.ToString();
        }
    }
}
