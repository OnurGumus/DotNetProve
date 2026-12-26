#if PROOF
static class Proof
{
    /// <summary>Track every prefix of s that can be formed by deleting characters from t.</summary>
    /// <remarks>Skipping the current character keeps every true entry. Using it
    /// can extend a prefix by one. Work backwards so the shorter prefix still
    /// describes the previous row. Otherwise one 'a' could satisfy both letters of "aa".</remarks>
    static bool CanMatch(string s, string t)
    {
        var possible = new bool[s.Length + 1];
        possible[0] = true; // Deleting everything always produces the empty prefix.
        for (int j = 0; j < t.Length; j++)
            for (int i = s.Length; i > 0; i--)
                if (s[i - 1] == t[j] && possible[i - 1])
                    possible[i] = true;
        return possible[s.Length];
    }

    /// <summary>Check that taking the earliest match agrees with considering every choice.</summary>
    /// <param name="s">The required characters, in order. An empty string always fits.</param>
    /// <param name="t">The available characters. A position can be used only once.</param>
    [Prove, NoThrow, NoOverflow]
    static bool ExactlyWhenEmbedded(string s, string t)
    {
        Prove.Assume(s.Length <= 100 && t.Length <= 10000);
        bool expected = CanMatch(s, t);
        return new Solution().IsSubsequence(s, t) == expected;
    }
}
#endif
