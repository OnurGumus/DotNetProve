/// <summary>LeetCode 933. Ordered timestamps make expired calls a prefix.</summary>
public class RecentCounter
{
    // The problem permits at most 10,000 calls. Keep two indices into that history.
    private readonly int[] times = new int[10000];
    private int first, used;
#if PROOF
    internal int[] Times => times;
    internal int First => first;
    internal int Used => used;
#endif

    /// <summary>Count both endpoints. Each position enters and leaves the window at most once.</summary>
    public int Ping(int t)
    {
        var history = times;
        int i = first, end = used;
        history[end] = t;
        // The new call is a sentinel. It cannot be older than itself.
        while (history[i] < t - 3000)
        {
#if PROOF
            Prove.Invariant(0 <= i && i <= end && history[end] == t);
            Prove.Invariant(System.Diagnostics.Contracts.Contract.ForAll(0, i, j => history[j] < t - 3000));
            Prove.Decreases(end - i);
#endif
            i++;
        }
        first = i;
        used = end + 1;
        return used - first;
    }
}
