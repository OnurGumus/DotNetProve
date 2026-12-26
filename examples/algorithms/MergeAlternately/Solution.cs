public class Solution
{
    /// <summary>Alternates letters starting with word1, then appends the longer word's suffix.</summary>
    /// <remarks>Both inputs contain 1 to 100 lowercase English letters.
    /// The proof checks the buffer and the string conversion separately.</remarks>
    public string MergeAlternately(string word1, string word2) =>
        new string(Interleave(word1, word2));

    /// <summary>Fills one output position per iteration in linear time.</summary>
    /// <remarks>Each complete pair consumes one letter from each word.
    /// After the pairs, subtract the number of letters supplied by the shorter word
    /// to recover the position in the longer one.</remarks>
    internal static char[] Interleave(string a, string b)
    {
        var output = new char[a.Length + b.Length];
        int pairs = Math.Min(a.Length, b.Length);
        for (int i = 0; i < output.Length; i++)
        {
            if (i < 2 * pairs)
                output[i] = i % 2 == 0 ? a[i / 2] : b[i / 2];
            else
                output[i] = a.Length > b.Length ? a[i - pairs] : b[i - pairs];
        }
        return output;
    }
}
