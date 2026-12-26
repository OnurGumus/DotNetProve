#if PROOF
static class Proof
{
    /// <summary>Count the letters and one separator per word in a suffix.</summary>
    /// <remarks>Start at a word boundary. A word begins at the first non-space
    /// character after a space or at the beginning of the string.</remarks>
    static int Size(string s, int from)
    {
        int size = 0;
        for (int i = from; i < s.Length; i++)
        {
            if (s[i] == ' ') continue;
            size++;
            if (i == 0 || s[i - 1] == ' ') size++;
        }
        return size;
    }

    /// <summary>Follow any non-space character. Its word moves past the words
    /// to its right, but the character keeps its place within that word.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool WordPositions(string s, int position)
    {
        Prove.Assume(1 <= s.Length && s.Length <= 10000);
        Prove.Assume(0 <= position && position < s.Length && s[position] != ' ');

        int start = s.LastIndexOf(' ', position) + 1;
        int next = s.IndexOf(' ', position);
        int end = next < 0 ? s.Length : next;
        string result = new Solution().ReverseWords(s);

        int offset = Size(s, end);
        return result.Length == Size(s, 0) - 1 &&
            result[offset + (position - start)] == s[position] &&
            (offset == 0 || result[offset - 1] == ' ');
    }
}
#endif
