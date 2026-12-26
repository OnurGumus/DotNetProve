module LeetCode.RottingOranges.Proof

open System

/// Exactly one fresh cell changes per successful infection and the second attempt fails.
[<Prove; NoThrow; NoOverflow>]
let InfectOnce (row: int[]) (c: int) (i: int) =
    Prove.Assume(0 <= c && c < row.Length && row.Length <= 10)
    Prove.Assume(0 <= i && i < row.Length)
    let old = row[i]
    let fresh = row[c] = 1
    let changed = Solution.Infect(row, c)
    changed = fresh && row[i] = (if i = c && fresh then 2 else old) && not (Solution.Infect(row, c))
