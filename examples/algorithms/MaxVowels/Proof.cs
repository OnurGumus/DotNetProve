#if PROOF
static class Proof
{
    /// <summary>Compare the result with the largest number of matching positions
    /// in any length-k substring. The literal defines membership independently
    /// of the solution's character test and includes repeated vowels in the count.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool MostVowels(string s, int k)
    {
        Prove.Assume(1 <= k && k <= s.Length && s.Length <= 100000);
        var windows = Prove.Windows(s, k);
        var counts = Prove.Count(windows, "aeiou");
        int expected = Prove.Max(counts);
        return new Solution().MaxVowels(s, k) == expected;
    }
}
#endif
