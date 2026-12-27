/// <summary>LeetCode 2390. Use the live prefix of the buffer as a stack.</summary>
public class Solution
{
    /// <summary>A star discards the most recent surviving letter. The next push reuses its slot.</summary>
    /// <param name="s">Up to 100,000 letters and stars. Each star has a letter to remove.</param>
    public string RemoveStars(string s)
    {
        var stack = new char[s.Length];
        int size = 0;
        for (int i = 0; i < s.Length; i++)
        {
            if (s[i] == '*') size--;
            else stack[size++] = s[i];
        }
        return new string(stack, 0, size);
    }
}
