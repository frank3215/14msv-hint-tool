using System;
using System.Collections.Generic;
using System.Globalization;
using System.Text;
using Godot;

namespace BetterHints
{
    internal sealed class ProofText : Control
    {
        private const string NoLineStart = "，。、；：！？）》】」』…％,.;:!?)]}";
        private const string NoLineEnd = "（《【「『([{";
        private readonly Font font = ProofSidebar.Font(13);
        private readonly Dictionary<string, float> widths = new Dictionary<string, float>();
        private List<Line> lines = new List<Line>();
        private Color accent;

        public ProofText()
        {
            MouseFilter = MouseFilterEnum.Ignore;
            RectClipContent = true;
        }

        internal sealed class Line
        {
            public readonly List<TextRun> Runs = new List<TextRun>();
            public bool EndsSentence;
        }

        private sealed class Glyph
        {
            public string Text;
            public float Width;
            public bool Strong;
            public bool Space => Text != "\n" && char.IsWhiteSpace(Text, 0);
        }

        public float LineHeight => Mathf.Ceil(font.GetHeight()) + 1;

        public List<Line> Wrap(TextRun[] runs, float width)
        {
            var glyphs = new List<Glyph>();
            foreach (var run in runs ?? Array.Empty<TextRun>())
            {
                if (string.IsNullOrEmpty(run.Text)) continue;
                var elements = StringInfo.GetTextElementEnumerator(run.Text.Replace("\r\n", "\n").Replace('\r', '\n'));
                while (elements.MoveNext())
                {
                    var text = elements.GetTextElement();
                    if (!widths.TryGetValue(text, out var advance))
                        widths[text] = advance = text == "\n" ? 0 : font.GetStringSize(text).x;
                    glyphs.Add(new Glyph { Text = text, Width = advance, Strong = run.Strong });
                }
            }

            var result = new List<Line>();
            for (int start = 0; start < glyphs.Count;)
            {
                while (start < glyphs.Count && glyphs[start].Space) start++;
                if (start == glyphs.Count) break;
                int end = start, boundary = -1;
                float used = 0;
                while (end < glyphs.Count && glyphs[end].Text != "\n")
                {
                    if (end > start && used + glyphs[end].Width > width) break;
                    used += glyphs[end++].Width;
                    if (end == glyphs.Count || CanBreak(glyphs[end - 1], glyphs[end])) boundary = end;
                }
                if (boundary > start && end < glyphs.Count && glyphs[end].Text != "\n") end = boundary;
                int trim = end;
                while (trim > start && glyphs[trim - 1].Space) trim--;
                result.Add(BuildLine(glyphs, start, trim));
                start = end < glyphs.Count && glyphs[end].Text == "\n" ? end + 1 : end;
            }
            return result;
        }

        private static bool CanBreak(Glyph left, Glyph right)
        {
            var a = left.Text[0];
            var b = right.Text[0];
            if (NoLineStart.IndexOf(b) >= 0 || NoLineEnd.IndexOf(a) >= 0) return false;
            if (left.Space || right.Space) return true;
            return !(a < 128 && b < 128 && char.IsLetterOrDigit(a) && char.IsLetterOrDigit(b));
        }

        private static Line BuildLine(List<Glyph> glyphs, int start, int end)
        {
            var line = new Line { EndsSentence = end > start && "。；！？".IndexOf(glyphs[end - 1].Text[0]) >= 0 };
            while (start < end)
            {
                bool strong = glyphs[start].Strong;
                var text = new StringBuilder();
                do { text.Append(glyphs[start++].Text); }
                while (start < end && glyphs[start].Strong == strong);
                line.Runs.Add(new TextRun { Text = text.ToString(), Strong = strong });
            }
            return line;
        }

        public void ShowLines(List<Line> value, Color highlight)
        {
            lines = value;
            accent = highlight;
            Update();
        }

        public override void _Draw()
        {
            var ink = new Color("#e0e8de");
            float y = font.GetAscent() + 1;
            foreach (var line in lines)
            {
                float x = 0;
                foreach (var run in line.Runs)
                {
                    DrawString(font, new Vector2(x, y), run.Text, run.Strong ? accent : ink);
                    x += font.GetStringSize(run.Text).x;
                }
                y += LineHeight;
            }
        }
    }
}
