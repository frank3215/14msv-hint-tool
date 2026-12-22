using System.Collections.Generic;
using Godot;

namespace BetterHints
{
    internal sealed class BoardFigure : Control
    {
        private readonly Font cellFont = ProofSidebar.Font(12);
        private readonly Font smallCellFont = ProofSidebar.Font(10);
        private readonly Font badgeFont = ProofSidebar.Font(9);
        private ProofFigure figure;
        internal const int Padding = 5;
        private static readonly Dictionary<string, string> RegionColors = new Dictionary<string, string> {
            { "wr-violet", "#533872" }, { "wr-mint", "#1c564e" }, { "wr-rose", "#69334e" },
            { "wr-gold", "#66541e" }, { "wr-indigo", "#3b417b" }, { "wr-lime", "#385922" },
            { "wr-blue", "#204a76" }, { "wr-orange", "#743d25" }, { "wr-shared", "#2c3035" }
        };

        public BoardFigure() { MouseFilter = MouseFilterEnum.Ignore; }

        public void SetFigure(ProofFigure value, float width, float height)
        {
            figure = value;
            Visible = figure != null;
            RectSize = new Vector2(width, height);
            Update();
        }

        public override void _Draw()
        {
            if (figure == null) return;
            var size = Mathf.Min(RectSize.x, RectSize.y);
            var step = (size - 2 * Padding) / figure.Size;
            if (step <= 1) return;
            var panel = new Vector2(Mathf.Floor((RectSize.x - size) / 2), 0);
            DrawRect(new Rect2(panel, new Vector2(size, size)), new Color("#324033"));
            DrawRect(new Rect2(panel + Vector2.One, new Vector2(size - 2, size - 2)), new Color("#0a0e0a"));
            var origin = panel + new Vector2(Padding, Padding);
            for (int i = 0; i < figure.Cells.Length; i++)
            {
                var cell = figure.Cells[i];
                var start = origin + new Vector2(i % figure.Size, i / figure.Size) * step;
                DrawCell(cell, new Rect2(start, new Vector2(step - 1, step - 1)));
            }
            foreach (var region in figure.Regions)
            {
                var start = origin + new Vector2(region.Col, region.Row) * step;
                var rect = new Rect2(start, new Vector2(region.Width * step - 1, region.Height * step - 1));
                if (!region.Quad) DrawRect(rect, new Color(0.59f, 0.37f, 0.94f, 0.16f));
                Outline(rect, new Color("#c08cff"), 1.5f, false);
                Badge(region.Text, rect.End - new Vector2(1, 0), true, "#382254", "#f4e8ff");
                Badge(region.Badge, start, false, "#ffcf4d", "#18170e");
            }
            foreach (var line in figure.Lines ?? System.Array.Empty<FigureLine>())
            {
                var center = Vector2.One * ((step - 1) / 2);
                var from = origin + new Vector2(line.From % figure.Size, line.From / figure.Size) * step + center;
                var to = origin + new Vector2(line.To % figure.Size, line.To / figure.Size) * step + center;
                DrawLine(from, to, new Color(line.Color), 1.5f, true);
            }
            // Draw badges last so overlapping group outlines do not cover the references in prose.
            for (int i = 0; i < figure.Cells.Length; i++)
            {
                var cell = figure.Cells[i];
                var start = origin + new Vector2(i % figure.Size, i / figure.Size) * step;
                Badge(cell.Badge, start - new Vector2(2, 3), false, "#ffcf4d", "#18170e");
                Badge(cell.Clue, start + new Vector2(step + (cell.Has("clue-inset") ? -4 : 1), -3), true, "#cfe8ff", "#112237");
            }
        }

        private void DrawCell(FigureCell cell, Rect2 rect)
        {
            string fill = "#192119", text = "#bbc5b9";
            if (cell.Has("weight-two")) fill = "#454a45";
            if (cell.Has("known") || cell.Has("q")) text = "#a0ac9f";
            if (cell.Has("hl")) { fill = "#636321"; text = "#ffffad"; }
            if (cell.Has("flag")) { fill = "#3d3200"; text = "#ffe066"; }
            if (cell.Has("mine")) { fill = "#42400e"; text = "#fff075"; }
            if (cell.Has("safe")) { fill = "#002c32"; text = "#a0e6ed"; }
            if (cell.Has("pcomp0")) fill = "#454500";
            if (cell.Has("pcomp1")) fill = "#3d2b5e";
            if (cell.Has("pcomp2")) fill = "#1d4444";
            if (cell.Has("pcomp3")) fill = "#4a2a2a";
            if (cell.Has("preached")) fill = "#183144";
            foreach (var mark in cell.Marks)
                if (RegionColors.TryGetValue(mark, out var regionColor)) fill = regionColor;
            DrawRect(rect, new Color(fill));
            if (cell.Has("wr-shared")) DrawHatching(rect);
            if (cell.Has("weight-two")) DrawRect(new Rect2(rect.Position, new Vector2(rect.Size.x, 2)), new Color("#8e8e8e"));
            for (var i = 0; i < cell.Routes.Length; i++)
                Outline(rect.Grow(-i), new Color(cell.Routes[i]), 1, false);

            string border = null;
            bool dashed = false;
            if (cell.Has("shared")) { border = "#8a8a8a"; dashed = true; }
            if (cell.Has("pfrontier")) { border = "#e2ebf2"; dashed = true; }
            if (cell.Has("cutset")) { border = "#c08cff"; dashed = true; }
            if (cell.Has("use")) { border = "#ffffff"; dashed = false; }
            if (cell.Has("focus")) { border = "#7fb6ff"; dashed = true; }
            if (cell.Has("new")) { border = "#ffcf4d"; dashed = false; }
            if (cell.Has("bad")) { border = "#ff4d4d"; dashed = false; }
            if (cell.Has("assumed")) { border = "#6fd3ff"; dashed = true; }
            if (cell.Has("pcountref")) { border = "#a8a8a8"; dashed = true; }
            if (cell.Has("pbound")) { border = "#4ea3ff"; dashed = false; }
            bool target = cell.Has("target");
            if (border != null) Outline(rect.Grow(target ? -2 : 0), new Color(border), 1.5f, dashed);
            if (target) Outline(rect, new Color("#35e18d"), 1.5f, false);
            var center = rect.Position + rect.Size / 2;
            if (!string.IsNullOrEmpty(cell.Badge) || !string.IsNullOrEmpty(cell.Clue)) center.y += 2;
            if (!string.IsNullOrEmpty(cell.CaseMark) && cell.Has("flag")) center.y -= 3;
            if (cell.Text == "⚑")
            {
                var p = center + new Vector2(-3, -5);
                DrawLine(p, p + new Vector2(0, 10), new Color(text), 1.5f);
                DrawColoredPolygon(new[] { p, p + new Vector2(8, 2), p + new Vector2(0, 5) }, new Color(text));
            }
            else if (cell.Text.Length != 0)
            {
                var lines = cell.Text.Split('\n');
                var font = cell.Has("wall-segments") || rect.Size.x < 17 || (cell.Text.Length > 1 && rect.Size.x < 21)
                    ? smallCellFont : cellFont;
                var baseline = center.y + (font.GetAscent() - font.GetDescent()) / 2 - (lines.Length - 1) * font.GetHeight() / 2;
                foreach (var line in lines)
                {
                    DrawString(font, new Vector2(center.x - font.GetStringSize(line).x / 2, baseline), line, new Color(text));
                    baseline += font.GetHeight();
                }
            }
            if (!string.IsNullOrEmpty(cell.CaseMark))
            {
                var width = badgeFont.GetStringSize(cell.CaseMark).x + 2;
                var corner = rect.End - new Vector2(width + 1, badgeFont.GetHeight());
                DrawRect(new Rect2(corner, new Vector2(width, badgeFont.GetHeight())), new Color("#102c40"));
                DrawString(badgeFont, corner + new Vector2(1, badgeFont.GetAscent()), cell.CaseMark, new Color("#d5f3ff"));
            }
        }

        private void DrawHatching(Rect2 rect)
        {
            var ink = new Color(1, 1, 1, 0.21f);
            for (float sum = 4; sum < rect.Size.x + rect.Size.y; sum += 5)
            {
                var from = new Vector2(Mathf.Max(0, sum - rect.Size.y), Mathf.Min(sum, rect.Size.y));
                var to = new Vector2(Mathf.Min(sum, rect.Size.x), Mathf.Max(0, sum - rect.Size.x));
                DrawLine(rect.Position + from, rect.Position + to, ink);
            }
        }

        private void Badge(string text, Vector2 corner, bool right, string fill, string ink)
        {
            if (string.IsNullOrEmpty(text)) return;
            var width = badgeFont.GetStringSize(text).x + 4;
            if (right) corner.x -= width;
            DrawRect(new Rect2(corner, new Vector2(width, 11)), new Color(fill));
            DrawString(badgeFont, corner + new Vector2(2, 1 + badgeFont.GetAscent()), text, new Color(ink));
        }

        private void Outline(Rect2 rect, Color color, float width, bool dashed)
        {
            var a = rect.Position + Vector2.One;
            var c = rect.End - Vector2.One;
            var b = new Vector2(c.x, a.y);
            var d = new Vector2(a.x, c.y);
            Edge(a, b); Edge(b, c); Edge(c, d); Edge(d, a);
            void Edge(Vector2 from, Vector2 to)
            {
                if (!dashed) { DrawLine(from, to, color, width); return; }
                var diff = to - from;
                var length = diff.Length();
                var dir = diff.Normalized();
                for (float i = 0; i < length; i += 5)
                    DrawLine(from + dir * i, from + dir * Mathf.Min(i + 3, length), color, width);
            }
        }
    }
}
