public class Solution
{
    /// <summary>Finds the longest block whose repetitions form both words.</summary>
    /// <param name="str1">Supplies the prefix to test at each length.</param>
    /// <param name="str2">Must repeat that same prefix a whole number of times.</param>
    /// <remarks>LeetCode 1071 allows 1 to 1,000 uppercase letters per word.
    /// Every character comparison is ordinal, so the same search works on
    /// arbitrary UTF-16 code units within those length bounds.</remarks>
    /// <returns>The common block, or the empty string if no such block exists.</returns>
    public string GcdOfStrings(string str1, string str2)
    {
        // Every common block is a prefix. Try longer ones first, checking
        // the characters only when both words fit a whole number of blocks.
        for (int size = Math.Min(str1.Length, str2.Length); size > 0; size--)
        {
            if (str1.Length % size == 0 && str2.Length % size == 0 &&
                Matches(str1, str1, size) && Matches(str2, str1, size))
                return str1.Substring(0, size);
        }
        return "";
    }

    /// <summary>Checks the first block against the prefix, then each later
    /// character against the one exactly one block earlier.</summary>
    /// <remarks>Once the first block agrees, each successful comparison
    /// carries that agreement forward by one block. The caller checks
    /// divisibility first so the last block cannot be partial.</remarks>
    private static bool Matches(string text, string source, int size)
    {
        for (int i = 0; i < text.Length; i++)
        {
            if (text[i] != (i < size ? source[i] : text[i - size]))
                return false;
        }
        return true;
    }
}
