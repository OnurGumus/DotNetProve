module LeetCode.RemoveStars.Proof

open System.Diagnostics.Contracts

/// A later return to the old depth erases this letter. Otherwise its position stays fixed.
[<Prove; NoThrow; NoOverflow>]
let SurvivingPrefix (s: string) (depth: int[]) (p: int) =
    Prove.Assume(1 <= s.Length && s.Length <= 100000 && 0 <= p && p < s.Length)
    Prove.Assume(depth.Length = s.Length + 1 && depth[0] = 0)
    Prove.Assume(Contract.ForAll(0, depth.Length, fun j -> 0 <= depth[j] && depth[j] <= j))
    Prove.Assume(Contract.ForAll(0, s.Length, fun j ->
        int64 depth[j+1] = int64 depth[j] + (if s[j] = '*' then -1L else 1L)))

    let result = Solution().RemoveStars(s)
    result.Length = depth[s.Length] &&
        (s[p] = '*' || Contract.Exists(p + 1, depth.Length, fun j -> depth[j] <= depth[p]) ||
         result[depth[p]] = s[p])

[<LoopProof("RemoveStars")>]
let RemoveStarsLoop (s: string) (depth: int[]) (p: int) (stack: char[]) (size: int) (i: int) =
    Prove.Invariant(0 <= i && i <= s.Length)
    Prove.Invariant(size = depth[i] && 0 <= size && size <= i)
    Prove.Invariant(s[p] = '*' || i <= p ||
        Contract.Exists(p + 1, depth.Length, fun j -> depth[j] <= depth[p]) ||
        0 <= depth[p] && depth[p] < size && depth[p] < stack.Length && stack[depth[p]] = s[p])
    Prove.Modifies(stack, 0, stack.Length)
    int64 (s.Length - i)
