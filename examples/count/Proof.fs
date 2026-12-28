module Proof

[<Prove; NoThrow; NoOverflow>]
let endsAtN (n: int) =
    Solution.countTo n = max 0 n

[<Prove; NoThrow; NoOverflow>]
let twoPerRow (n: int) =
    Solution.countPairs n = 2L * int64 (max 0 n)
