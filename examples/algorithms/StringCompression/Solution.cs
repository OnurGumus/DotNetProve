/// <summary>LeetCode 443. Replace each consecutive run with its symbol and, for repeats, its decimal length.</summary>
public class Solution
{
    /// <summary>Compresses the input in place and returns the length of the meaningful prefix.</summary>
    /// <param name="chars">One to 2,000 characters. Digits are valid input symbols.</param>
    /// <returns>The number of encoded characters. Slots after this prefix are unspecified.</returns>
    /// <remarks>A run never takes more space than its input, so writing a complete
    /// run leaves the next unread character intact. The scan uses constant extra space.</remarks>
    public int Compress(char[] chars)
    {
        int write = 0, start = 0;
        for (int read = 0; read < chars.Length; read++)
        {
            if (read + 1 < chars.Length && chars[read] == chars[read + 1]) continue;

            // The last symbol is still intact. Counts have at most four digits.
            int count = read - start + 1;
            chars[write++] = chars[read];
            if (count >= 1000) chars[write++] = (char)('0' + count / 1000);
            if (count >= 100) chars[write++] = (char)('0' + count / 100 % 10);
            if (count >= 10) chars[write++] = (char)('0' + count / 10 % 10);
            if (count > 1) chars[write++] = (char)('0' + count % 10);
            start = read + 1;
        }
        return write;
    }
}
