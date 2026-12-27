module LeetCode.GuessNumber.Proof

open System

/// Every legal hidden number is found, even when the upper bound is Int32.MaxValue.
[<Prove; NoThrow; NoOverflow>]
let FindsHiddenNumber (n: int) (pick: int) =
    Prove.Assume(1 <= pick && pick <= n)
    let game = Solution(Pick = pick)
    game.GuessNumber(n) = pick && game.Pick = pick

[<LoopProof("GuessNumber")>]
let GuessNumberLoop (n: int) (lo: int) (hi: int) (pick: int) =
    Prove.Invariant(1 <= lo && lo <= pick && pick <= hi && hi <= n)
    int64 (hi - lo)
