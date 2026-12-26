#if PROOF
static class Proof
{
    /// <summary>Check every starting day against any possible earlier challenger k.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool FirstWarmer(int[] t, int day, int k)
    {
        Prove.Assume(1 <= t.Length && t.Length <= 100000);
        Prove.Assume(0 <= day && day < t.Length && 0 <= k && k < t.Length);
        Prove.Modifies(t, 0, 0);
        int[] waits = new Solution().DailyTemperatures(t, k);
        int d = waits[day];
        return waits.Length == t.Length && 0 <= d && d < t.Length - day &&
            (d == 0 || t[day + d] > t[day]) &&
            (k <= day || d != 0 && day + d <= k || t[k] <= t[day]);
    }
}
#endif
