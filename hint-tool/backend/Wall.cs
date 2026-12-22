using System.Linq;
using System.Collections.Generic;
using CSPCore;

static class Wall
{
    const string Codes = "012345678abcdefghijklmn";
    static readonly int[] Values = { 0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 22, 23, 24, 33, 111, 112, 113, 122, 1111 };
    static readonly (int r, int c)[] Offsets = { (-1,-1), (-1,0), (-1,1), (0,1), (1,1), (1,0), (1,-1), (0,-1) };
    static readonly int[] MaskValues = Enumerable.Range(0, 256).Select(RunValue).ToArray();

    internal static int Decode(char code) => Codes.IndexOf(code) is int i && i >= 0 ? Values[i] : -1;

    static int RunValue(int mask)
    {
        if (mask == 255) return 8;
        var lengths = new List<int>();
        bool Mine(int i) => (mask & (1 << (i & 7))) != 0;
        for (int k = 0; k < 8; k++)
        {
            if (!Mine(k) || Mine(k - 1)) continue;
            int len = 1;
            while (Mine(k + len)) len++;
            lengths.Add(len);
        }
        lengths.Sort();
        return lengths.Aggregate(0, (value, len) => 10 * value + len);
    }

    static (int r, int c)[] Ring(int r, int c) => Offsets.Select(d => (r + d.r, c + d.c)).ToArray();
    static bool InBoard(int n, (int r, int c) p) => p.r >= 0 && p.r < n && p.c >= 0 && p.c < n;

    internal static int Read(bool[] model, int n, int r, int c)
    {
        var ring = Ring(r, c);
        int mask = 0;
        for (int k = 0; k < 8; k++)
            if (InBoard(n, ring[k]) && model[ring[k].r * n + ring[k].c]) mask |= 1 << k;
        return MaskValues[mask];
    }

    internal static BoolExpr Constraint(BoolArray2D mines, int n, int r, int c, int value)
    {
        var ring = Ring(r, c);
        var present = Enumerable.Range(0, 8).Where(k => InBoard(n, ring[k])).ToArray();
        int available = present.Sum(k => 1 << k);
        var layouts = new List<BoolExpr>();
        for (int mask = available; ; mask = (mask - 1) & available)
        {
            if (MaskValues[mask] == value)
                layouts.Add(BoolExpr.FoldAnd(present.Select(k =>
                    (mask & (1 << k)) != 0 ? mines[ring[k].r, ring[k].c] : ~mines[ring[k].r, ring[k].c]).ToArray()));
            if (mask == 0) break;
        }
        return BoolExpr.FoldOr(layouts);
    }
}
