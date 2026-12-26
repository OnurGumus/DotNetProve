/// <summary>LeetCode 2390. Use the live prefix of the buffer as a stack.</summary>
public class Solution
{
    /// <summary>A star discards the most recent surviving letter. The next push reuses its slot.</summary>
    /// <param name="s">Up to 100,000 letters and stars. Each star has a letter to remove.</param>
#if PROOF
    /// <param name="depth">The number of letters minus stars before each boundary.</param>
    /// <param name="p">Any position to follow until the end of the scan.</param>
    public string RemoveStars(string s, int[] depth, int p)
#else
    public string RemoveStars(string s)
#endif
    {
        var stack = new char[s.Length];
        int size = 0;
#if PROOF
        bool survives = s[p] != '*' && System.Diagnostics.Contracts.Contract.ForAll(
            p + 1, depth.Length, j => depth[j] > depth[p]);
#endif
        for (int i = 0; i < s.Length; i++)
        {
#if PROOF
            Prove.Invariant(size == depth[i] && 0 <= size && size <= i);
            Prove.Invariant(!survives || i <= p || 0 <= depth[p] && depth[p] < size && depth[p] < stack.Length && stack[depth[p]] == s[p]);
            Prove.Modifies(stack, 0, stack.Length);
#endif
            if (s[i] == '*') size--;
            else stack[size++] = s[i];
        }
        return new string(stack, 0, size);
    }
}
