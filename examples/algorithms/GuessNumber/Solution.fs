namespace LeetCode.GuessNumber

/// LeetCode 374. Keep the hidden number inside a closed interval.
type Solution() =
    // Local stand-in for the judge's feedback.
    member val Pick = 0 with get, set
    member private this.guess(n: int) = if n < this.Pick then 1 elif n > this.Pick then -1 else 0

    /// Maintain a closed interval. Subtract before adding to avoid overflowing the midpoint.
    member this.GuessNumber(n: int) =
        let mutable lo = 1
        let mutable hi = n
        while lo < hi do
#if PROOF
            Prove.Invariant(1 <= lo && lo <= this.Pick && this.Pick <= hi && hi <= n)
            Prove.Decreases(int64 (hi - lo))
#endif
            let mid = lo + (hi - lo) / 2
            if this.guess(mid) > 0 then lo <- mid + 1 else hi <- mid
        lo
