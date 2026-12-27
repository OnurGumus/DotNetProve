#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>The first ping sees an empty history with room for every legal call.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool EmptyHistory()
    {
        var counter = new RecentCounter();
        return counter.First == 0 && counter.Used == 0 && counter.Times.Length == 10000;
    }

    /// <summary>Append the timestamp and locate the first live call. Ordered times
    /// make every later call live as well. Observe any old slot to check preservation.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool InclusiveWindow(RecentCounter counter, int t, int k)
    {
        var times = counter.Times;
        int n = counter.Used;
        Prove.Assume(1 <= t && t <= 1000000000);
        Prove.Assume(times.Length == 10000 && 0 <= n && n < times.Length);
        Prove.Assume(0 <= counter.First && counter.First <= n && 0 <= k && k <= n);
        Prove.Assume(Contract.ForAll(0, counter.First, j => times[j] < t - 3000));
        int old = times[k];
        int count = counter.Ping(t);
        return counter.Used == n + 1 && counter.Times[n] == t &&
            (k == n || counter.Times[k] == old) &&
            0 <= counter.First && counter.First <= n && count == n + 1 - counter.First &&
            counter.Times[counter.First] >= t - 3000 && (k >= counter.First || old < t - 3000);
    }

    [LoopProof("Ping")]
    static long PingLoop(int[] history, int i, int end, int t)
    {
        Prove.Invariant(0 <= i && i <= end && history[end] == t);
        Prove.Invariant(System.Diagnostics.Contracts.Contract.ForAll(0, i, j => history[j] < t - 3000));
        return end - i;
    }
}
#endif
