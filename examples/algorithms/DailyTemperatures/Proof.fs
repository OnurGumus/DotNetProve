module LeetCode.DailyTemperatures.Proof

/// Check every starting day against any possible earlier challenger k.
[<Prove; NoThrow; NoOverflow>]
let FirstWarmer (t: int[]) (day: int) (k: int) =
    Prove.Assume(1 <= t.Length && t.Length <= 100000)
    Prove.Assume(0 <= day && day < t.Length && 0 <= k && k < t.Length)
    Prove.Modifies(t, 0, 0)
    let waits = Solution().DailyTemperatures(t)
    let d = waits[day]
    waits.Length = t.Length && 0 <= d && d < t.Length - day &&
        (d = 0 || t[day + d] > t[day]) &&
        (k <= day || d <> 0 && day + d <= k || t[k] <= t[day])

[<LoopProof("Wait")>]
let WaitLoop (t: int[]) (next: int) (day: int) (k: int) =
    Prove.Invariant(day < next && next <= t.Length)
    Prove.Invariant(k <= day || k >= next || t[k] <= t[day])
    int64 (t.Length - next)

[<LoopProof("DailyTemperatures")>]
let DailyTemperaturesLoop (t: int[]) (waits: int[]) (i: int) (k: int) =
    Prove.Invariant(-1 <= i && i < t.Length)
    // The same arbitrary observer k follows every jump through the suffix.
    Prove.Invariant(System.Diagnostics.Contracts.Contract.ForAll(i + 1, t.Length, fun j ->
        0 <= waits[j] && waits[j] < t.Length - j &&
        (waits[j] = 0 || t[j + waits[j]] > t[j]) &&
        (k <= j || waits[j] <> 0 && j + waits[j] <= k || t[k] <= t[j])))
    int64 (i + 1)
