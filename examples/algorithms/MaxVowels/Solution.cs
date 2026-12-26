/// <summary>LeetCode 1456. Find the largest vowel count among all length-k substrings.</summary>
public class Solution
{
    /// <summary>Slide a window one character at a time, counting each occurrence separately.</summary>
    /// <param name="s">One to 100,000 lowercase English letters.</param>
    /// <param name="k">A positive substring length no greater than the text length.</param>
    /// <returns>The highest count in a complete window, or zero if there are no vowels.</returns>
    /// <remarks>After processing position i, the count covers the last k characters
    /// or the whole prefix if it is shorter. Each character enters once and leaves
    /// at most once, so the scan takes linear time and constant extra space.</remarks>
    public int MaxVowels(string s, int k)
    {
        int count = 0, best = 0;
        for (int i = 0; i < s.Length; i++)
        {
            if (IsVowel(s[i])) count++;
            if (i >= k && IsVowel(s[i - k])) count--;
            if (i + 1 >= k && count >= best) best = count;
        }
        return best;
    }

    /// <summary>Only the five lowercase English vowels contribute to the count.</summary>
    private static bool IsVowel(char c) =>
        c == 'a' || c == 'e' || c == 'i' || c == 'o' || c == 'u';
}
