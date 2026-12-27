#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Compare the rolling registers with the unique modular sequence, including widths one and two.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool BoardRecurrence(int n, int[] ways)
    {
        Prove.Assume(1 <= n && n <= 1000);
        Prove.Assume(ways.Length == n + 3 && ways[0] == 1 && ways[1] == 1 && ways[2] == 2);
        Prove.Assume(Contract.ForAll(0, ways.Length, i => 0 <= ways[i] && ways[i] < 1000000007));
        Prove.Assume(Contract.ForAll(3, ways.Length, i => ways[i] == (ways[i - 3] + 2L * ways[i - 1]) % 1000000007L));
        return new Solution().NumTilings(n) == ways[n];
    }

    // The low two bits describe this column and the next two describe
    // the following column. A tile must cover the first vacant cell.
    static int Place(int mask, int target, int tile)
    {
        int first = (mask & 1) == 0 ? 1 : 2;
        if ((mask & tile) != 0 || (tile & first) == 0) return 0;
        int filled = mask | tile;
        // If a cell remains, the top horizontal domino was placed first.
        // Only the bottom horizontal domino fits the remaining two cells.
        if ((filled & 3) != 3)
        {
            if ((filled & 10) != 0) return 0;
            filled |= 10;
        }
        return (filled >> 2) == target ? 1 : 0;
    }

    static int Choices(int mask, int target)
    {
        if (mask == 3) return target == 0 ? 1 : 0;
        // One vertical and two horizontal dominoes, then all four L shapes.
        return Place(mask, target, 3) + Place(mask, target, 5) + Place(mask, target, 10)
            + Place(mask, target, 7) + Place(mask, target, 11)
            + Place(mask, target, 13) + Place(mask, target, 14);
    }

    static long Next(int target, long clear, long top, long bottom, long both) =>
        Choices(0, target) * clear + Choices(1, target) * top +
        Choices(2, target) * bottom + Choices(3, target) * both;

    // Three exact column extensions yield an identity with integer
    // coefficients. It therefore holds for residues modulo 1,000,000,007.
    static bool FromMask(int mask)
    {
        long a = Choices(mask, 0);
        long b = Choices(mask, 1);
        long c = Choices(mask, 2);
        long d = Choices(mask, 3);
        long second = Next(0, a, b, c, d);
        long top = Next(1, a, b, c, d);
        long bottom = Next(2, a, b, c, d);
        long filled = Next(3, a, b, c, d);
        long third = Next(0, second, top, bottom, filled);
        return third == 2 * second + (mask == 0 ? 1 : 0) &&
            (mask != 0 || a == 1 && second == 2);
    }

    // Each incoming tiling has exactly one of the four frontier masks.
    [Prove, NoThrow, NoOverflow]
    static bool TilingFrontier() =>
        FromMask(0) && FromMask(1) && FromMask(2) && FromMask(3);

    [LoopProof("NumTilings")]
    static long NumTilingsLoop(int n, int a, int b, int c, int i, int[] ways)
    {
        Prove.Invariant(3 <= i && i <= n + 1);
        Prove.Invariant(a == ways[i - 3] && b == ways[i - 2] && c == ways[i - 1]);
        return n + 1 - i;
    }
}
#endif
