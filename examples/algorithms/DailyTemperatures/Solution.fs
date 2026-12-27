namespace LeetCode.DailyTemperatures

open System

/// LeetCode 739. Jump across days already known to be no warmer.
type Solution() =
    /// When a later day is no warmer, skip directly to its first warmer successor.
    static member internal Wait(t: int[], waits: int[], day: int) =
        let mutable next = day + 1
        while next < t.Length && t[next] <= t[day] do
            next <- if waits[next] = 0 then t.Length else next + waits[next]
        if next = t.Length then 0 else next - day

    /// A backwards scan reuses each solved suffix as a chain of jumps.
    member _.DailyTemperatures(t: int[]) =
        let waits = Array.zeroCreate<int> t.Length
        let mutable i = t.Length - 1
        while i >= 0 do
            waits[i] <- Solution.Wait(t, waits, i)
            i <- i - 1
        waits
