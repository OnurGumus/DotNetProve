#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Checks the original plot and the neighbors that exist.</summary>
    static bool Free(int[] bed, int i) =>
        bed[i] == 0 && (i == 0 || bed[i - 1] == 0) && (i + 1 == bed.Length || bed[i + 1] == 0);

    /// <summary>Existing flowers occupy nonadjacent plots in a nonempty binary row.</summary>
    static bool Valid(int[] bed) =>
        1 <= bed.Length && bed.Length <= 20000 &&
        Contract.ForAll(0, bed.Length, i => bed[i] == 0 || bed[i] == 1) &&
        Contract.ForAll(1, bed.Length, i => bed[i] == 0 || bed[i - 1] == 0);

    /// <summary>Extending a prefix gains at most one flower. On a free plot
    /// the option of taking it therefore always beats or ties skipping it.</summary>
    static bool Step(int[] bed, int[] best, int i) =>
        best[i] <= best[i + 1] && best[i + 1] <= (long)best[i] + 1 &&
        best[i + 2] == (Free(bed, i) ? (long)best[i] + 1 : best[i + 1]);

    /// <summary>Compute the capacity of every prefix independently of the greedy scan.</summary>
    /// <remarks>Slot i + 1 covers the first i plots. Skipping plot i preserves
    /// that capacity. Taking it adds one to the capacity without its left neighbor.
    /// Two initial zeroes handle the left edge without a negative index.</remarks>
    static int[] Capacities(int[] bed)
    {
        var best = new int[bed.Length + 2];
        for (int i = 0; i < bed.Length; i++)
        {
            Prove.Invariant(best[0] == 0 && best[1] == 0);
            Prove.Invariant(0 <= best[i] && best[i] <= best[i + 1] && best[i + 1] <= i);
            Prove.Invariant(best[i + 1] <= best[i] + 1);
            Prove.Invariant(Contract.ForAll(0, i, k => Step(bed, best, k)));

            int skip = best[i + 1];
            best[i + 2] = Free(bed, i) ? Math.Max(skip, best[i] + 1) : skip;
        }
        return best;
    }

    /// <summary>The answer must match the capacity, including when n is zero.</summary>
    /// <remarks>Every rise places exactly one flower on a free plot after a flat
    /// step. This constructs a legal plan. Any surplus flowers can be omitted.</remarks>
    [Prove, NoThrow, NoOverflow]
    static bool FitsExactly(int[] bed, int n)
    {
        Prove.Assume(Valid(bed));
        Prove.Assume(0 <= n && n <= bed.Length);
        Prove.Modifies(bed, 0, 0);

        var best = Capacities(bed);
        bool answer = new Solution().CanPlaceFlowers(bed, n);
        return answer == (best[bed.Length + 1] >= n) &&
            best[1] == 0 && Contract.ForAll(0, bed.Length, i =>
                best[i + 2] == best[i + 1] ||
                best[i + 2] == (long)best[i + 1] + 1 && Free(bed, i) && best[i] == best[i + 1]);
    }

    /// <summary>No legal plan can place more flowers than the capacity table allows.</summary>
    /// <param name="bed">The original row, unchanged throughout the proof.</param>
    /// <param name="chosen">Any legal set of additions, independent of the scan.</param>
    /// <remarks>If the competitor skipped the last plot, its count also fits
    /// the shorter prefix. This is the bound it needs to take the next plot.</remarks>
    [Prove, NoThrow, NoOverflow]
    static bool Unbeatable(int[] bed, bool[] chosen)
    {
        Prove.Assume(Valid(bed));
        Prove.Assume(chosen.Length == bed.Length);
        Prove.Assume(Contract.ForAll(0, bed.Length, i => !chosen[i] || Free(bed, i)));
        Prove.Assume(Contract.ForAll(1, bed.Length, i => !chosen[i] || !chosen[i - 1]));
        Prove.Modifies(bed, 0, 0);
        Prove.Modifies(chosen, 0, 0);

        var best = Capacities(bed);
        int other = 0;
        for (int i = 0; i < bed.Length; i++)
        {
            Prove.Invariant(0 <= other && other <= i && other <= best[i + 1]);
            Prove.Invariant(other <= best[i] || (i > 0 && chosen[i - 1]));
            if (chosen[i]) other++;
        }
        return other <= best[bed.Length + 1];
    }
}
#endif
