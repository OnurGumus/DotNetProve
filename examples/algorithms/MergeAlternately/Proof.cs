#if PROOF
static class Proof
{
    /// <summary>Specifies the letter at output position k by checking which input ran out.</summary>
    /// <remarks>Before either word runs out, the low bit selects the word and
    /// the remaining bits give the index within that word.</remarks>
    public static char Expected(string a, string b, int k)
    {
        if (k >= 2 * a.Length) return b[k - a.Length];
        if (k >= 2 * b.Length) return a[k - b.Length];
        return (k & 1) == 0 ? a[k >> 1] : b[k >> 1];
    }

    /// <summary>Checks the full length and an arbitrary position in the intermediate array.</summary>
    /// <remarks>Every UTF-16 code unit is allowed, which includes all lowercase inputs.</remarks>
    [Prove, NoThrow, NoOverflow]
    static bool Buffer(string a, string b, int k)
    {
        Prove.Assume(1 <= a.Length && a.Length <= 100);
        Prove.Assume(1 <= b.Length && b.Length <= 100);
        Prove.Assume(0 <= k && k < a.Length + b.Length);
        var output = Solution.Interleave(a, b);
        return output.Length == a.Length + b.Length && output[k] == Expected(a, b, k);
    }

    /// <summary>Checks the same property on the string the caller actually receives.</summary>
    /// <remarks>Keeping this separate exposes any missing support for the conversion.</remarks>
    [Prove, NoThrow, NoOverflow]
    static bool MergedString(string a, string b, int k)
    {
        Prove.Assume(1 <= a.Length && a.Length <= 100);
        Prove.Assume(1 <= b.Length && b.Length <= 100);
        Prove.Assume(0 <= k && k < a.Length + b.Length);
        var output = new Solution().MergeAlternately(a, b);
        return output.Length == a.Length + b.Length && output[k] == Expected(a, b, k);
    }
}
#endif
