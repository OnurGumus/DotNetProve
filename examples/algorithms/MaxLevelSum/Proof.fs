module LeetCode.MaxLevelSum.Proof

open System

/// A replacement beats every earlier contender, and a tie preserves the first winner.
[<Prove; NoThrow; NoOverflow>]
let EarliestPeak (sum: int) (best: int) (earlier: int) =
    Prove.Assume(earlier <= best)
    (Solution.Better(sum, best) = false || sum > earlier) &&
        (Solution.Better(sum, best) || best >= sum) &&
        (best <> sum || Solution.Better(sum, best) = false)
