#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Ask separately how often each lowercase letter appears.
    /// This gives a reference for the solution's single pass over the word.</summary>
    static int[] LetterCounts(string input)
    {
        var counts = new int[26];
        for (int i = 0; i < counts.Length; i++)
            counts[i] = input.AsSpan().Count((char)('a' + i));
        return counts;
    }

    /// <summary>Compare the set of present letters and the number of letters
    /// in every frequency group. The result must agree in both directions.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool SameLettersAndFrequencies(string word1, string word2)
    {
        Prove.Assume(1 <= word1.Length && word1.Length <= 100000);
        Prove.Assume(1 <= word2.Length && word2.Length <= 100000);
        Prove.Assume(Contract.ForAll(0, word1.Length, i => 'a' <= word1[i] && word1[i] <= 'z'));
        Prove.Assume(Contract.ForAll(0, word2.Length, i => 'a' <= word2[i] && word2[i] <= 'z'));

        var a = LetterCounts(word1);
        var b = LetterCounts(word2);
        bool sameLetters = Contract.ForAll(0, 26, i => (a[i] == 0) == (b[i] == 0));
        bool sameGroups = Contract.ForAll(0, word1.Length + 1,
            f => a.AsSpan().Count(f) == b.AsSpan().Count(f));

        bool result = new Solution().CloseStrings(word1, word2);
        return result == (word1.Length == word2.Length && sameLetters && sameGroups);
    }
}
#endif
