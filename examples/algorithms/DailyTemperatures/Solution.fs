namespace LeetCode.DailyTemperatures

open System

/// LeetCode 739. Jump across days already known to be no warmer.
type Solution() =
    /// When a later day is no warmer, skip directly to its first warmer successor.
#if PROOF
    // The extra index observes a single position and never affects a jump.
    static member internal Wait(t: int[], waits: int[], day: int, k: int) =
#else
    static member internal Wait(t: int[], waits: int[], day: int) =
#endif
        let mutable next = day + 1
        while next < t.Length && t[next] <= t[day] do
#if PROOF
            Prove.Invariant(day < next && next <= t.Length)
            Prove.Invariant(k <= day || k >= next || t[k] <= t[day])
            Prove.Decreases(int64 (t.Length - next))
#endif
            next <- if waits[next] = 0 then t.Length else next + waits[next]
        if next = t.Length then 0 else next - day

    /// A backwards scan reuses each solved suffix as a chain of jumps.
#if PROOF
    member _.DailyTemperatures(t: int[], k: int) =
#else
    member _.DailyTemperatures(t: int[]) =
#endif
        let waits = Array.zeroCreate<int> t.Length
        let mutable i = t.Length - 1
        while i >= 0 do
#if PROOF
            Prove.Invariant(-1 <= i && i < t.Length)
            // The same arbitrary observer k follows every jump through the suffix.
            Prove.Invariant(System.Diagnostics.Contracts.Contract.ForAll(i + 1, t.Length, fun j ->
                0 <= waits[j] && waits[j] < t.Length - j &&
                (waits[j] = 0 || t[j + waits[j]] > t[j]) &&
                (k <= j || waits[j] <> 0 && j + waits[j] <= k || t[k] <= t[j])))
            Prove.Decreases(int64 (i + 1))
            waits[i] <- Solution.Wait(t, waits, i, k)
#else
            waits[i] <- Solution.Wait(t, waits, i)
#endif
            i <- i - 1
        waits
