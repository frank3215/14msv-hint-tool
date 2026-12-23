using System;
using System.Globalization;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Text.RegularExpressions;
using Godot;
using MinesweeperAnalyzer;
using Newtonsoft.Json.Linq;

namespace BetterHints
{
    public static class Bridge
    {
        private static readonly ConditionalWeakTable<Player, ProofButton> Buttons =
            new ConditionalWeakTable<Player, ProofButton>();
        private static readonly Regex Coordinate = new Regex(@"^\((\d+),(\d+)\)(!)?$");
        private const string ClueCodes = "0123456789ABCD";
        private const string WallCodes = "012345678abcdefghijklmn";
        private static readonly int[] WallValues = { 0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 22, 23, 24, 33, 111, 112, 113, 122, 1111 };
        private static readonly string Worker = System.Environment.GetEnvironmentVariable("MSV_PROOF_WORKER");

        public static void OnHint(Player player, string[] cores)
        {
            if (string.IsNullOrEmpty(Worker)) return;
            try
            {
                if (!player.Grid.HintCells.Any(hit => hit.Item3 == "!")) return;
                ProofButton button;
                if (!Buttons.TryGetValue(player, out button))
                {
                    var sidebar = new ProofSidebar(Worker);
                    button = new ProofButton(sidebar);
                    player.AddChild(button);
                    player.AddChild(sidebar);
                    Buttons.Add(player, button);
                }
                button.SetHint(player.Grid, JObject.FromObject(BuildRequest(player.Grid, cores)));
                OnFrame(player);
            }
            catch (Exception e) { GD.PushWarning("[Better Hints] " + e.Message); }
        }

        public static void OnFrame(Player player)
        {
            ProofButton button;
            if (!Buttons.TryGetValue(player, out button) || !button.HasHint) return;
            try
            {
                var grid = player.Grid;
                if (!button.Matches(grid)) { button.ClearHint(); return; }
                var tutorial = player.GetNodeOrNull<Control>("/root/TutorialOverlay");
                var message = player.GetNodeOrNull<Control>("/root/MessageBoxOverlay");
                if (tutorial?.Visible == true || message?.Visible == true || player.PaintControl?.UI?.Visible == true)
                {
                    button.Hide();
                    button.Sidebar.Hide();
                    return;
                }
                var sidebar = button.Sidebar;
                sidebar.Tick();
                if (!TryPlace(player, grid, out var rect, out var left))
                {
                    button.Hide();
                    sidebar.Hide();
                    return;
                }
                if (sidebar.Expanded)
                {
                    button.Hide();
                    sidebar.Place(rect.Position, rect.Size.x, rect.Size.y);
                    sidebar.Show();
                }
                else
                {
                    sidebar.Hide();
                    var top = Mathf.Clamp(grid.GridOrigin.y + 14, rect.Position.y + 20, rect.End.y - 40);
                    button.RectPosition = new Vector2(left ? rect.End.x - button.RectSize.x : rect.Position.x, top);
                    button.Show();
                }
            }
            catch (Exception e)
            {
                button.ClearHint();
                GD.PushWarning("[Better Hints] " + e.Message);
            }
        }

        private static bool TryPlace(Player player, PuzzleGrid grid, out Rect2 rect, out bool left)
        {
            const float margin = 16, gap = 20, maxWidth = 276, minWidth = 165;
            var end = player.RectSize.x - margin;
            if (player.GetNodeOrNull<Node2D>("RightButtons")?.Visible == true)
                end = Mathf.Min(end, player.GetNode<Control>("RightButtons/FlagYesButton").RectPosition.x - 8);
            var rightArrow = player.GetNodeOrNull<Control>("RightArrowButton");
            if (rightArrow?.Visible == true) end = Mathf.Min(end, rightArrow.RectPosition.x - 8);
            var right = grid.GridOrigin.x + grid.State.GetLength(1) * grid.GridScale + gap;
            var rightWidth = Mathf.Min(maxWidth, end - right);
            var bottom = player.RectSize.y - 44;
            if (rightWidth >= minWidth)
            {
                left = false;
                rect = new Rect2(right, 91, rightWidth, bottom - 91);
                return true;
            }

            var start = margin;
            var leftArrow = player.GetNodeOrNull<Control>("LeftArrowButton");
            if (leftArrow?.Visible == true) start = Mathf.Max(start, leftArrow.RectPosition.x + leftArrow.RectSize.x + 8);
            var leftEnd = grid.GridOrigin.x - gap;
            var width = Mathf.Min(maxWidth, leftEnd - start);
            var rules = player.GetNodeOrNull<Control>("RuleTexts");
            var top = Mathf.Max(91, rules == null ? 91 : rules.GetRect().End.y + 10);
            var extra = player.GetNodeOrNull<Control>("ExtraRuleBox");
            if (extra?.Visible == true && leftEnd - width < extra.GetRect().End.x)
                bottom = Mathf.Min(bottom, extra.RectPosition.y - 8);
            left = true;
            rect = new Rect2(leftEnd - width, top, width, bottom - top);
            return width >= minWidth && bottom - top >= 260;
        }

        private static object BuildRequest(PuzzleGrid grid, string[] cores)
        {
            var board = grid.State;
            var solver = grid.Solver;
            var n = board.GetLength(0);
            if (solver.PaperPuzzle || n != board.GetLength(1) || solver.CellsXY.Count != n * n)
                return new { unavailable = "当前盘面不是证明器支持的完整方形棋盘。" };

            var rows = new string[n];
            var multi = solver.MetaInfo.Contains("[M]");
            var liar = solver.MetaInfo.Contains("[L]");
            var wall = solver.MetaInfo.Contains("[W]");
            if (wall && (multi || liar))
                return new { unavailable = "暂不支持 [W] 与 [M] 或 [L] 混合的线索。" };
            for (var r = 0; r < n; r++)
            {
                var row = new char[n];
                for (var c = 0; c < n; c++)
                {
                    if (multi && solver.Coloring[r, c] != (r + c) % 2)
                        return new { unavailable = "当前多雷染色方式尚未支持。" };
                    var symbol = board[r, c];
                    int clue = wall ? ReadWallClue(grid, r, c) : ReadSupportedClue(grid, r, c, multi, liar);
                    row[c] = symbol == '#' ? '.' : symbol == 'F' ? 'F' : clue < 0 ? '?' : (wall ? WallCodes : ClueCodes)[clue];
                }
                rows[r] = new string(row);
            }

            var evidence = new List<object>();
            var targets = new List<int>();
            var unsupported = new List<string>();
            var exactTotal = cores.Any(t => t.StartsWith("[R]:", StringComparison.Ordinal));
            foreach (var token in cores)
            {
                var core = token.Split(':')[0];
                if (core == "[C]") evidence.Add(new { kind = "conn" });
                else if (core == "[Q]") evidence.Add(new { kind = "quad" });
                else if (core == "[T]") evidence.Add(new { kind = "triple" });
                else if (core == "[R]" && grid.UseMineCount)
                    evidence.Add(new { kind = "total", value = solver.MineCount });
                else if (exactTotal && core.StartsWith("[R>=", StringComparison.Ordinal)) continue;
                else
                {
                    var match = Coordinate.Match(core);
                    if (!match.Success) { unsupported.Add(core); continue; }
                    var r = int.Parse(match.Groups[1].Value);
                    var c = int.Parse(match.Groups[2].Value);
                    if (r >= n || c >= n) { unsupported.Add(core); continue; }
                    if (match.Groups[3].Success)
                    {
                        if (board[r, c] == '#') targets.Add(r * n + c);
                    }
                    else
                    {
                        var code = (wall ? WallCodes : ClueCodes).IndexOf(rows[r][c]);
                        if (code < 0) unsupported.Add("特殊线索 " + core);
                        else evidence.Add(new { kind = "clue", cell = r * n + c, value = wall ? WallValues[code] : code });
                    }
                }
            }
            if (unsupported.Count > 0)
                return new { unavailable = "这条原版提示使用了尚未支持的证据：" + string.Join("、", unsupported) };
            if (targets.Count == 0)
                return new { unavailable = "这条提示没有可证明的目标格。" };
            return new { N = n, rows, evidence, multi, liar, wall, targets = targets.Distinct().ToArray() };
        }

        private static int ReadWallClue(PuzzleGrid grid, int r, int c)
        {
            if (grid.State[r, c] != 'T') return -1;
            var solver = grid.Solver;
            // Read only the printed clue, using the same template as PuzzleGrid.
            int mask = 0;
            for (int k = 0; k < TapaTemplate.nCells; k++)
            {
                var p = (r + TapaTemplate.CellX[k], c + TapaTemplate.CellY[k]);
                if (solver.CellsXYDict.Contains(p) && solver.CellHasMine(p.Item1, p.Item2)) mask |= 1 << k;
            }
            string text = TapaTemplate.TapaStrings[mask].Replace(" ", "").Replace("\n", "");
            return int.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out int value)
                ? Array.IndexOf(WallValues, value) : -1;
        }

        private static int ReadSupportedClue(PuzzleGrid grid, int r, int c, bool multi, bool liar)
        {
            var symbol = grid.State[r, c];
            // The game stores the error direction in the symbol; the proof gets only the displayed number.
            if (liar)
            {
                if (symbol != 'L' && symbol != 'G' && !(multi && (symbol == 'D' || symbol == 'E'))) return -1;
            }
            else if (symbol != 'O' && !(symbol == 'M' && multi)) return -1;
            var region = grid.Solver.GetClueAffectedRegion(grid.State, r, c);
            if (region.Count != (1 + Math.Min(1, r) + Math.Min(1, grid.State.GetLength(0) - 1 - r)) *
                (1 + Math.Min(1, c) + Math.Min(1, grid.State.GetLength(1) - 1 - c)) ||
                region.Any(p => Math.Abs(p.Item1 - r) > 1 || Math.Abs(p.Item2 - c) > 1)) return -1;
            // [M] clues are weighted, but a literal vanilla O clue is not.
            if (multi && symbol == 'O' && region.Any(p => grid.Solver.Coloring[p.Item1, p.Item2] != 0))
                return -1;
            var value = grid.Solver.GetClueNumber(grid.State, r, c);
            return value >= 0 && value <= (multi ? 12 : 8) + (liar ? 1 : 0) ? value : -1;
        }

        private sealed class ProofButton : Button
        {
            private char[,] board;
            private char[,] state;
            private MinesweeperAnalyzer.MinesweeperSolver solver;
            private (int, int, string)[] hints;
            public bool HasHint => hints != null;
            public ProofSidebar Sidebar { get; }

            public ProofButton(ProofSidebar sidebar)
            {
                Sidebar = sidebar;
                Name = "BetterHintsProof";
                Text = "查看证明";
                FocusMode = FocusModeEnum.None;
                MouseDefaultCursorShape = CursorShape.PointingHand;
                RectMinSize = new Vector2(112, 36);
                RectSize = RectMinSize;
                AddFontOverride("font", ProofSidebar.Font(15));
                AddStyleboxOverride("normal", ProofSidebar.Style("#151a15", "#687c55"));
                AddStyleboxOverride("hover", ProofSidebar.Style("#252f21", "#a6c68b"));
                AddStyleboxOverride("pressed", ProofSidebar.Style("#374b2d", "#a6c68b"));
                AddColorOverride("font_color", new Color("#edf3e8"));
                Hide();
            }

            public void SetHint(PuzzleGrid grid, JObject request)
            {
                board = grid.State;
                state = (char[,])board.Clone();
                solver = grid.Solver;
                hints = grid.HintCells.ToArray();
                Sidebar.SetHint(request);
            }

            public bool Matches(PuzzleGrid grid)
            {
                if (!ReferenceEquals(grid.State, board) || !ReferenceEquals(grid.Solver, solver) ||
                    hints.Length == 0 || !grid.HintCells.SequenceEqual(hints)) return false;
                for (var r = 0; r < board.GetLength(0); r++)
                    for (var c = 0; c < board.GetLength(1); c++)
                        if (state[r, c] != board[r, c]) return false;
                return true;
            }

            public void ClearHint()
            {
                board = state = null;
                solver = null;
                hints = null;
                Sidebar.Reset();
                Hide();
            }

            public override void _Pressed()
            {
                if (!HasHint || !(GetParent() is Player player) || !Matches(player.Grid)) return;
                Sidebar.Expand();
                OnFrame(player);
            }
        }
    }
}
