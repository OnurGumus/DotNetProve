module LeetCode.DailyTemperatures.Proof

/// Check every starting day against any possible earlier challenger k.
[<Prove; NoThrow; NoOverflow>]
let FirstWarmer (t: int[]) (day: int) (k: int) =
    Prove.Assume(1 <= t.Length && t.Length <= 100000)
    Prove.Assume(0 <= day && day < t.Length && 0 <= k && k < t.Length)
    Prove.Modifies(t, 0, 0)
    let waits = Solution().DailyTemperatures(t, k)
    let d = waits[day]
    waits.Length = t.Length && 0 <= d && d < t.Length - day &&
        (d = 0 || t[day + d] > t[day]) &&
        (k <= day || d <> 0 && day + d <= k || t[k] <= t[day])
