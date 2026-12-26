module LeetCode.RecentCounter.Proof

open System.Diagnostics.Contracts

/// Both cursors start at the beginning of the empty history.
[<Prove; NoThrow; NoOverflow>]
let EmptyHistory () =
    let counter = RecentCounter()
    counter.First = 0 && counter.Used = 0 && counter.Times.Length = 10000

/// The timestamp at the new start qualifies. Every earlier slot has expired.
[<Prove; NoThrow; NoOverflow>]
let InclusiveWindow (counter: RecentCounter) (t: int) (k: int) =
    let times = counter.Times
    let n = counter.Used
    Prove.Assume(1 <= t && t <= 1000000000)
    Prove.Assume(times.Length = 10000 && 0 <= n && n < times.Length)
    Prove.Assume(0 <= counter.First && counter.First <= n && 0 <= k && k <= n)
    Prove.Assume(Contract.ForAll(0, counter.First, fun j -> times[j] < t - 3000))
    let old = times[k]
    let count = counter.Ping(t)
    counter.Used = n + 1 && counter.Times[n] = t &&
        (k = n || counter.Times[k] = old) &&
        0 <= counter.First && counter.First <= n && count = n + 1 - counter.First &&
        counter.Times[counter.First] >= t - 3000 && (k >= counter.First || old < t - 3000)
