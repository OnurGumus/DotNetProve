#if PROOF
static class Proof
{
    const string Vowels = "AEIOUaeiou";

    /// <summary>The first vowel from the left takes the last vowel from the right,
    /// the second takes the second to last, and so on. Non-vowels stay put.</summary>
    /// <param name="s">Any text within the problem's length bounds.</param>
    /// <param name="i">The output position to check.</param>
    /// <param name="j">Any proposed source position in the original text.</param>
    /// <remarks>Count strictly before i and strictly after j. Equal counts
    /// identify matching vowel occurrences even when their letters repeat.</remarks>
    [Prove, NoThrow, NoOverflow]
    static bool ReversesOnlyVowels(string s, int i, int j)
    {
        Prove.Assume(1 <= s.Length && s.Length <= 300000);
        Prove.Assume(0 <= i && i < s.Length && 0 <= j && j < s.Length);

        int before = s.AsSpan(0, i).CountAny(Vowels.AsSpan());
        int after = s.AsSpan(j + 1).CountAny(Vowels.AsSpan());
        string result = new Solution().ReverseVowels(s);

        if (result.Length != s.Length) return false;
        if (!Vowels.Contains(s[i])) return result[i] == s[i];
        return !Vowels.Contains(s[j]) || before != after || result[i] == s[j];
    }
}
#endif
