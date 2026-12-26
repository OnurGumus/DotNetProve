/// <summary>LeetCode 151. Reverse the order of words and normalize spaces.</summary>
public class Solution
{
    /// <summary>Reads the input from the right and copies each whole word in its original direction.</summary>
    /// <param name="s">One to 10,000 characters containing at least one word, with spaces as separators.</param>
    /// <returns>Words in reverse order, with one space between neighbors and none at either end.</returns>
    /// <remarks>Each input character is visited once and copied at most once.
    /// The scan and the output buffer both scale linearly with the input length.</remarks>
    public string ReverseWords(string s)
    {
        // Budget one extra slot so that even the final word can get a space.
        var buffer = new char[s.Length + 1];
        int written = 0, end = s.Length;
        int i = s.Length;
        while (i > 0)
        {
            i--;
            if (s[i] == ' ')
            {
                end = i;
            }
            else if (i == 0 || s[i - 1] == ' ')
            {
                // At the first letter, the whole word is now known.
                int length = end - i;
                // Copy forward so the letters inside the word keep their order.
                s.AsSpan(i, length).CopyTo(buffer.AsSpan(written));
                written += length;
                buffer[written++] = ' ';
                end = i;
            }
        }
        // Omit the final separator. At least one word was guaranteed.
        return new string(buffer, 0, written - 1);
    }
}
