/// <summary>LeetCode 392. Find the letters of one string in another, in order.</summary>
public class Solution
{
    /// <summary>Uses the earliest available occurrence of each required character.</summary>
    /// <param name="s">The string to match, with at most 100 characters.</param>
    /// <param name="t">The text to scan, with at most 10,000 characters.</param>
    /// <returns>True when deleting zero or more characters from t can produce s.</returns>
    /// <remarks>Taking an earlier match leaves at least as much text for the remaining
    /// characters. Each text position is visited at most once, so repeated letters
    /// need distinct positions. The scan uses constant extra space.</remarks>
    public bool IsSubsequence(string s, string t)
    {
        int matched = 0;
        for (int j = 0; j < t.Length; j++)
        {
            // Check before indexing so an empty or completed pattern always succeeds.
            if (matched == s.Length) break;
            if (s[matched] == t[j]) matched++;
        }
        return matched == s.Length;
    }
}
