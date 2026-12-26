#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>A letter survives if the balance never falls back to its old depth.
    /// Its final position equals that depth, even when several letters have the same value.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool SurvivingPrefix(string s, int[] depth, int p)
    {
        Prove.Assume(1 <= s.Length && s.Length <= 100000 && 0 <= p && p < s.Length);
        Prove.Assume(depth.Length == s.Length + 1 && depth[0] == 0);
        Prove.Assume(Contract.ForAll(0, depth.Length, j => 0 <= depth[j] && depth[j] <= j));
        Prove.Assume(Contract.ForAll(0, s.Length, j =>
            depth[j + 1] == (long)depth[j] + (s[j] == '*' ? -1 : 1)));

        var result = new Solution().RemoveStars(s, depth, p);
        if (result.Length != depth[s.Length]) return false;
        return s[p] == '*' || Contract.Exists(p + 1, depth.Length, j => depth[j] <= depth[p]) ||
            result[depth[p]] == s[p];
    }
}
#endif
