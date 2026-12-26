#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>If the answer is nonempty, its first block matches both
    /// words and each following block repeats the preceding one.</summary>
    /// <remarks>An empty answer passes this check. Longest rules it out
    /// whenever a common block exists.</remarks>
    [Prove, NoThrow, NoOverflow]
    static bool DividesBoth(string a, string b)
    {
        Prove.Assume(1 <= a.Length && a.Length <= 1000);
        Prove.Assume(1 <= b.Length && b.Length <= 1000);

        string result = new Solution().GcdOfStrings(a, b);
        int n = result.Length;
        return n == 0 || (n <= a.Length && n <= b.Length &&
            a.Length % n == 0 && b.Length % n == 0 &&
            Contract.ForAll(0, n, i => a[i] == result[i] && b[i] == result[i]) &&
            Contract.ForAll(n, a.Length, i => a[i] == a[i - n]) &&
            Contract.ForAll(n, b.Length, i => b[i] == b[i - n]));
    }

    /// <summary>Every possible common block is a prefix. An arbitrary
    /// valid prefix provides a lower bound on the answer's length.</summary>
    /// <param name="a">The word that supplies the common prefix.</param>
    /// <param name="b">The second word built from that prefix.</param>
    /// <param name="d">Any valid block length. If the search reaches this
    /// length, both scans must succeed before the next decrement.</param>
    [Prove, NoThrow, NoOverflow]
    static bool Longest(string a, string b, int d)
    {
        Prove.Assume(1 <= a.Length && a.Length <= 1000);
        Prove.Assume(1 <= b.Length && b.Length <= 1000);
        Prove.Assume(1 <= d && d <= a.Length && d <= b.Length);
        Prove.Assume(a.Length % d == 0 && b.Length % d == 0);
        Prove.Assume(Contract.ForAll(0, d, i => a[i] == b[i]));
        Prove.Assume(Contract.ForAll(d, a.Length, i => a[i] == a[i - d]));
        Prove.Assume(Contract.ForAll(d, b.Length, i => b[i] == b[i - d]));

        return new Solution().GcdOfStrings(a, b).Length >= d;
    }
}
#endif
