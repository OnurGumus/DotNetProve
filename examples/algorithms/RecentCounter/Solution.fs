namespace LeetCode.RecentCounter

/// LeetCode 933. The active part of the history is always a suffix.
type RecentCounter() =
    let times = Array.zeroCreate<int> 10000
    let mutable first = 0
    let mutable used = 0
    member internal _.Times = times
    member internal _.First = first
    member internal _.Used = used

    /// Retain calls exactly 3,000 milliseconds old. The newest call stops the scan.
    member _.Ping(t: int) =
        let history = times
        let mutable i = first
        let finish = used
        history[finish] <- t
        while history[i] < t - 3000 do
            i <- i + 1
        first <- i
        used <- finish + 1
        used - first
