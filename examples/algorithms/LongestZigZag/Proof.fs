module LeetCode.LongestZigZag.Proof

open System

/// Extending an attainable maximum dominates every legal extension by one edge.
[<Prove; NoThrow; NoOverflow>]
let AlternatingExtension (longest: int) (candidate: int) =
    Prove.Assume(0 <= candidate && candidate <= longest && longest < 49999)
    Solution.Extend(longest) >= candidate + 1 &&
        Solution.Extend(longest) <= 49999 && Solution.Extend(longest) - 1 = longest
