using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Text;
using System.Threading;
using System.Threading.Tasks;
using Godot;
using Newtonsoft.Json;
using Newtonsoft.Json.Linq;

namespace BetterHints
{
    internal sealed class ProofResponse
    {
        public string Error { get; set; }
        public ProofMethod[] Methods { get; set; }
    }

    internal sealed class ProofMethod
    {
        public string Name { get; set; }
        public ProofPage[] Pages { get; set; }
    }

    internal sealed class ProofPage
    {
        public string Title { get; set; }
        public string Tone { get; set; }
        public TextRun[] Text { get; set; }
        public ProofFigure Figure { get; set; }
    }

    internal sealed class TextRun
    {
        public string Text { get; set; }
        public bool Strong { get; set; }
    }

    internal sealed class ProofFigure
    {
        public int Size { get; set; }
        public FigureCell[] Cells { get; set; }
        public FigureRegion[] Regions { get; set; }
        public FigureLine[] Lines { get; set; }
    }

    internal sealed class FigureLine
    {
        public int From { get; set; }
        public int To { get; set; }
        public string Color { get; set; }
    }

    internal sealed class FigureCell
    {
        public string Text { get; set; }
        public string Badge { get; set; }
        public string Clue { get; set; }
        public string CaseMark { get; set; }
        public string[] Marks { get; set; }
        public string[] Routes { get; set; }
        public bool Has(string mark) => Array.IndexOf(Marks, mark) >= 0;
    }

    internal sealed class FigureRegion
    {
        public int Row { get; set; }
        public int Col { get; set; }
        public int Height { get; set; }
        public int Width { get; set; }
        public bool Quad { get; set; }
        public string Text { get; set; }
        public string Badge { get; set; }
    }

    internal sealed class ActionButton : Button
    {
        private readonly Action action;
        public ActionButton(string text, Action action, int fontSize = 14)
        {
            this.action = action;
            Text = text;
            FocusMode = FocusModeEnum.None;
            MouseDefaultCursorShape = CursorShape.PointingHand;
            AddFontOverride("font", ProofSidebar.Font(fontSize));
            AddStyleboxOverride("normal", ProofSidebar.Style("#1b231b", "#475941"));
            AddStyleboxOverride("hover", ProofSidebar.Style("#283827", "#94b685"));
            AddStyleboxOverride("pressed", ProofSidebar.Style("#364c32", "#a6c68b"));
            AddStyleboxOverride("disabled", ProofSidebar.Style("#171c17", "#292f29"));
            AddColorOverride("font_color", new Color("#eaf1e8"));
            AddColorOverride("font_color_disabled", new Color("#7c877c"));
        }
        public override void _Pressed() { if (!Disabled) action(); }
    }

    internal sealed class ProofSidebar : PanelContainer
    {
        private readonly string worker;
        private readonly Label status, scope, continuation, position, singleTarget;
        private readonly Control content;
        private readonly ProofText body;
        private readonly BoardFigure figure;
        private readonly HBoxContainer stepHeader, navigation;
        private readonly ActionButton previous, next, target, method;
        private readonly Dictionary<int, ProofResponse> cache = new Dictionary<int, ProofResponse>();
        private JObject request;
        private int[] cells = Array.Empty<int>();
        private int selected, selectedMethod, index, resumeStep, resumePart;
        private ProofMethod[] methods;
        private ProofPage[] pages;
        private readonly List<ScreenPage> screenPages = new List<ScreenPage>();
        private Vector2 fittedSize;
        private CancellationTokenSource cancellation;
        private Task<ProofResponse> pending;

        public bool Expanded { get; private set; }

        private const float FigureGap = 7;

        private sealed class ScreenPage
        {
            public int Step, Part, Parts;
            public List<ProofText.Line> Lines;
            public float FigureSize;
        }

        public ProofSidebar(string worker)
        {
            this.worker = worker;
            Name = "BetterHintsSidebar";
            MouseFilter = MouseFilterEnum.Stop;
            AddStyleboxOverride("panel", Style("#121913", "#435c3f", 10));

            var column = new VBoxContainer();
            column.AddConstantOverride("separation", 6);
            AddChild(column);
            var header = new HBoxContainer();
            column.AddChild(header);
            var heading = Caption("形式化证明", 16, "#eff7ee");
            heading.SizeFlagsHorizontal = (int)SizeFlags.ExpandFill;
            header.AddChild(heading);
            var close = new ActionButton("收起", Collapse, 12) { RectMinSize = new Vector2(45, 25) };
            header.AddChild(close);

            var meta = new HBoxContainer();
            meta.AddConstantOverride("separation", 6);
            column.AddChild(meta);
            status = Caption("", 12, "#a5c99d");
            status.SizeFlagsHorizontal = (int)SizeFlags.ExpandFill;
            meta.AddChild(status);
            singleTarget = Caption("", 12, "#b9c9b6");
            meta.AddChild(singleTarget);
            target = new ActionButton("", AdvanceTarget, 12) { RectMinSize = new Vector2(0, 23) };
            target.HintTooltip = "点击切换原版提示的目标格";
            meta.AddChild(target);
            method = new ActionButton("", AdvanceMethod, 12) { RectMinSize = new Vector2(0, 23) };
            method.HintTooltip = "点击切换同一目标格的证法";
            method.Hide();
            column.AddChild(method);
            column.AddChild(new HSeparator { MouseFilter = MouseFilterEnum.Ignore });

            stepHeader = new HBoxContainer();
            column.AddChild(stepHeader);
            scope = Caption("", 13, "#c1dfb7");
            scope.ClipText = true;
            scope.SizeFlagsHorizontal = (int)SizeFlags.ExpandFill;
            stepHeader.AddChild(scope);
            continuation = Caption("", 11, "#a8b5a5");
            stepHeader.AddChild(continuation);

            content = new Control {
                MouseFilter = MouseFilterEnum.Ignore,
                RectClipContent = true,
                SizeFlagsVertical = (int)SizeFlags.ExpandFill
            };
            column.AddChild(content);
            figure = new BoardFigure { Name = "StepFigure" };
            content.AddChild(figure);
            body = new ProofText { Name = "StepText" };
            content.AddChild(body);

            navigation = new HBoxContainer();
            navigation.AddConstantOverride("separation", 5);
            column.AddChild(navigation);
            previous = new ActionButton("上一页", () => DrawPage(index - 1), 12) { RectMinSize = new Vector2(48, 28) };
            next = new ActionButton("下一页", () => DrawPage(index + 1), 12) { RectMinSize = new Vector2(48, 28) };
            position = Caption("", 12, "#c7d1c5");
            position.Align = Label.AlignEnum.Center;
            position.ClipText = true;
            position.SizeFlagsHorizontal = (int)SizeFlags.ExpandFill;
            navigation.AddChild(previous);
            navigation.AddChild(position);
            navigation.AddChild(next);
            Hide();
        }

        internal static DynamicFont Font(int size)
        {
            var font = new DynamicFont { Size = size, FontData = GD.Load<DynamicFontData>("res://font/SourceHanSansSC-Heavy.otf") };
            font.AddFallback(GD.Load<DynamicFontData>("res://font/NotoSans-ExtraBold.ttf"));
            return font;
        }

        internal static StyleBoxFlat Style(string fill, string border, int padding = 4)
        {
            var style = new StyleBoxFlat {
                BgColor = new Color(fill), BorderColor = new Color(border),
                ContentMarginLeft = padding, ContentMarginRight = padding,
                ContentMarginTop = padding, ContentMarginBottom = padding
            };
            style.SetBorderWidthAll(1);
            style.SetCornerRadiusAll(5);
            return style;
        }

        private static Label Caption(string text, int size, string color)
        {
            var label = new Label { Text = text, MouseFilter = MouseFilterEnum.Ignore };
            label.AddFontOverride("font", Font(size));
            label.AddColorOverride("font_color", new Color(color));
            return label;
        }

        public void SetHint(JObject input)
        {
            Reset();
            request = input;
            cells = request["targets"]?.ToObject<int[]>() ?? Array.Empty<int>();
        }

        public void Reset()
        {
            Collapse();
            request = null;
            cache.Clear();
            methods = null;
            pages = null;
            screenPages.Clear();
            selected = selectedMethod = index = resumeStep = resumePart = 0;
        }

        public void Expand()
        {
            if (Expanded || request == null) return;
            Expanded = true;
            var error = (string)request["unavailable"];
            if (error != null) ShowError(error);
            else LoadTarget(keepPosition: true);
        }

        private void Collapse()
        {
            Expanded = false;
            CancelPending();
            Hide();
        }

        public override void _ExitTree() { CancelPending(); }

        private void AdvanceTarget()
        {
            if (!Expanded || cells.Length < 2) return;
            selected = (selected + 1) % cells.Length;
            LoadTarget();
        }

        private void LoadTarget(bool keepPosition = false)
        {
            CancelPending();
            methods = null;
            method.Hide();
            pages = null;
            screenPages.Clear();
            if (!keepPosition) selectedMethod = resumeStep = resumePart = 0;
            if (cells.Length == 0) { ShowError("这条提示没有可证明的目标格。"); return; }
            int cell = cells[selected], size = (int)request["N"];
            var coordinates = $"({cell / size + 1},{cell % size + 1})";
            singleTarget.Text = $"目标 {coordinates}";
            singleTarget.Visible = cells.Length == 1;
            target.Text = $"{selected + 1}/{cells.Length}  {coordinates}  ›";
            target.Visible = cells.Length > 1;
            if (cache.TryGetValue(cell, out var response)) { ShowProof(response); return; }
            SetStatus("正在生成…", "#b9c9b6");
            ClearPage();
            var input = (JObject)request.DeepClone();
            input["cell"] = cell;
            var json = input.ToString(Formatting.None);
            cancellation = new CancellationTokenSource();
            var token = cancellation.Token;
            pending = Task.Run(() => GenerateProof(worker, json, token));
        }

        public void Tick()
        {
            if (pending == null || !pending.IsCompleted) return;
            var response = pending.Status == TaskStatus.RanToCompletion ? pending.Result
                : new ProofResponse { Error = "证明器未能完成计算。" };
            CancelPending();
            cache[cells[selected]] = response;
            ShowProof(response);
        }

        private void CancelPending()
        {
            if (cancellation == null) return;
            cancellation.Cancel();
            cancellation.Dispose();
            cancellation = null;
            pending = null;
        }

        private static ProofResponse GenerateProof(string worker, string json, CancellationToken token)
        {
            if (token.IsCancellationRequested) return null;
            try
            {
                using (var process = Process.Start(new ProcessStartInfo {
                    FileName = worker, UseShellExecute = false, RedirectStandardInput = true,
                    RedirectStandardOutput = true, StandardInputEncoding = new UTF8Encoding(false),
                    StandardOutputEncoding = Encoding.UTF8
                }))
                {
                    var read = process.StandardOutput.ReadToEndAsync();
                    try
                    {
                        process.StandardInput.Write(json);
                        process.StandardInput.Close();
                        var timer = Stopwatch.StartNew();
                        while (!process.WaitForExit(100))
                        {
                            if (token.IsCancellationRequested) return null;
                            if (timer.Elapsed.TotalSeconds >= 25)
                                return new ProofResponse { Error = "这条证明的搜索耗时过长。" };
                        }
                        if (process.ExitCode != 0) throw new IOException("证明器未正常退出。");
                        return JsonConvert.DeserializeObject<ProofResponse>(read.GetAwaiter().GetResult())
                            ?? new ProofResponse { Error = "证明器未返回结果。" };
                    }
                    finally
                    {
                        if (!process.HasExited) process.Kill();
                    }
                }
            }
            catch (Exception e) { return new ProofResponse { Error = e.Message }; }
        }

        private void SetStatus(string text, string color)
        {
            status.Text = text;
            status.AddColorOverride("font_color", new Color(color));
        }

        private void ShowError(string error)
        {
            SetStatus("无法生成证明", "#e7ac94");
            method.Hide();
            if (cells.Length == 0) singleTarget.Visible = target.Visible = false;
            SetPages(new[] { new ProofPage { Text = new[] { new TextRun { Text = error } } } });
        }

        private void ClearPage()
        {
            stepHeader.Hide();
            figure.Hide();
            body.Hide();
            navigation.Hide();
        }

        private void ShowProof(ProofResponse response)
        {
            if (response?.Methods == null || response.Methods.Length == 0)
            {
                ShowError(response?.Error ?? "没有可显示的证明步骤。");
                return;
            }
            SetStatus("已校验", "#a5c99d");
            methods = response.Methods;
            ShowMethod();
        }

        private void AdvanceMethod()
        {
            if (!Expanded || methods == null || methods.Length < 2) return;
            selectedMethod = (selectedMethod + 1) % methods.Length;
            resumeStep = resumePart = 0;
            ShowMethod();
        }

        private void ShowMethod()
        {
            var choice = methods[selectedMethod];
            method.Visible = methods.Length > 1;
            method.Text = $"证法 {selectedMethod + 1}/{methods.Length}：{choice.Name}  ›";
            SetPages(choice.Pages);
        }

        private void SetPages(ProofPage[] value)
        {
            pages = value;
            screenPages.Clear();
            stepHeader.Visible = !string.IsNullOrEmpty(pages[0].Title);
            // Reserve a stable header and footer before measuring the space between them.
            scope.Text = pages[0].Title ?? "";
            navigation.Show();
        }

        private void FitPages()
        {
            var size = content.RectSize.Floor();
            var lineHeight = body.LineHeight;
            if (pages == null || size.x <= 1 || size.y < lineHeight ||
                (screenPages.Count > 0 && size == fittedSize)) return;
            fittedSize = size;
            screenPages.Clear();
            int resume = 0;
            for (int stepIndex = 0; stepIndex < pages.Length; stepIndex++)
            {
                var step = pages[stepIndex];
                var lines = body.Wrap(step.Text, size.x - 1);
                bool hasFigure = step.Figure != null;
                float gap = hasFigure ? FigureGap : 0;
                int boardSize = step.Figure?.Size ?? 0;
                float maximum = hasFigure
                    ? Mathf.Max(0, Mathf.Min(174, Mathf.Min(size.x - 4, size.y - gap - lineHeight)))
                    : 0;
                maximum = Mathf.Min(maximum, boardSize * 24 + 2 * BoardFigure.Padding);
                float minimum = Mathf.Min(maximum, boardSize * 14 + 2 * BoardFigure.Padding);
                int capacity = Math.Max(1, (int)((size.y - minimum - gap) / lineHeight));
                var parts = SplitLines(lines, capacity);
                int longest = 0;
                foreach (var part in parts) longest = Math.Max(longest, part.Count);
                // Keep the figure the same size across continuation pages.
                float figureSize = Mathf.Floor(Mathf.Min(maximum, size.y - gap - longest * lineHeight));
                for (int part = 0; part < parts.Count; part++)
                {
                    if (stepIndex == resumeStep && part <= resumePart) resume = screenPages.Count;
                    screenPages.Add(new ScreenPage {
                        Step = stepIndex, Part = part, Parts = parts.Count,
                        Lines = parts[part], FigureSize = Mathf.Max(0, figureSize)
                    });
                }
            }
            DrawPage(resume);
        }

        private static List<List<ProofText.Line>> SplitLines(List<ProofText.Line> lines, int capacity)
        {
            var parts = new List<List<ProofText.Line>>();
            int count = Math.Max(1, (lines.Count + capacity - 1) / capacity);
            for (int start = 0, remaining = count; remaining > 0; remaining--)
            {
                int left = lines.Count - start;
                // Balance pages and prefer ending at punctuation when doing so adds no pages.
                int length = (left + remaining - 1) / remaining;
                if (remaining > 1)
                {
                    int earliest = Math.Max(1, Math.Max(length - 2, left - (remaining - 1) * capacity));
                    for (int n = length; n >= earliest; n--)
                    {
                        if (!lines[start + n - 1].EndsSentence) continue;
                        length = n;
                        break;
                    }
                }
                parts.Add(lines.GetRange(start, length));
                start += length;
            }
            return parts;
        }

        private void DrawPage(int page)
        {
            if (page < 0 || page >= screenPages.Count) return;
            index = page;
            var fitted = screenPages[page];
            resumeStep = fitted.Step;
            resumePart = fitted.Part;
            var step = pages[fitted.Step];
            scope.Text = step.Title ?? "";
            continuation.Visible = fitted.Parts > 1;
            continuation.Text = $"本步 {fitted.Part + 1}/{fitted.Parts}";
            var width = fittedSize.x;
            figure.SetFigure(step.Figure, width, fitted.FigureSize);
            float textTop = fitted.FigureSize > 0 ? fitted.FigureSize + FigureGap : 0;
            body.RectPosition = new Vector2(0, textTop);
            body.RectSize = new Vector2(width, fitted.Lines.Count * body.LineHeight);
            body.ShowLines(fitted.Lines, new Color(step.Tone == "conflict" ? "#ffadad" : step.Tone == "result" ? "#b7e8a9" : "#ffda76"));
            body.Show();
            position.Text = $"{page + 1} / {screenPages.Count}";
            previous.Disabled = page == 0;
            next.Disabled = page + 1 == screenPages.Count;
        }

        public void Place(Vector2 origin, float width, float height)
        {
            var size = new Vector2(width, height);
            if (RectPosition != origin) RectPosition = origin;
            if (RectSize != size) RectSize = size;
            FitPages();
        }
    }
}
