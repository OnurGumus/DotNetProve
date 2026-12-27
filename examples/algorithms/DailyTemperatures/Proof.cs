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
        int[] waits = new Solution().DailyTemperatures(t);
        int d = waits[day];
        return waits.Length == t.Length && 0 <= d && d < t.Length - day &&
            (d == 0 || t[day + d] > t[day]) &&
            (k <= day || d != 0 && day + d <= k || t[k] <= t[day]);
    }

    [LoopProof("Wait")]
    static long WaitLoop(int[] t, int next, int day, int k)
    {
        Prove.Invariant(day < next && next <= t.Length);
        Prove.Invariant(k <= day || k >= next || t[k] <= t[day]);
        return t.Length - next;
    }

    [LoopProof("DailyTemperatures")]
    static long DailyTemperaturesLoop(int[] t, int[] waits, int i, int k)
    {
        Prove.Invariant(-1 <= i && i < t.Length);
        // For every solved day, k cannot be a warmer day we skipped.
        Prove.Invariant(System.Diagnostics.Contracts.Contract.ForAll(i + 1, t.Length, j =>
            0 <= waits[j] && waits[j] < t.Length - j &&
            (waits[j] == 0 || t[j + waits[j]] > t[j]) &&
            (k <= j || waits[j] != 0 && j + waits[j] <= k || t[k] <= t[j])));
        return i + 1;
    }
}
#endif
