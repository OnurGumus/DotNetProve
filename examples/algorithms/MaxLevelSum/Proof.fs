module LeetCode.MaxLevelSum.Proof

open System
open System.Linq

/// A replacement beats every earlier contender, and a tie preserves the first winner.
[<Prove; NoThrow; NoOverflow>]
let EarliestPeak (sum: int) (best: int) (earlier: int) =
    Prove.Assume(earlier <= best)
    (Solution.Better(sum, best) = false || sum > earlier) &&
        (Solution.Better(sum, best) || best >= sum) &&
        (best <> sum || Solution.Better(sum, best) = false)

/// The running total is exact even at the largest level with all values of the same sign.
[<Prove; NoThrow; NoOverflow>]
let LevelTotal (taken: int) (sum: int) (value: int) =
    Prove.Assume(0 <= taken && taken < 10000)
    Prove.Assume(-100000 * taken <= sum && sum <= 100000 * taken)
    Prove.Assume(-100000 <= value && value <= 100000)
    let next = Solution.Accumulate(sum, value)
    int64 next = int64 sum + int64 value && next > Int32.MinValue &&
        -100000 * (taken + 1) <= next && next <= 100000 * (taken + 1)

/// Initialize from the first real level and retain the earliest one-based index at each tie.
[<Prove; NoThrow; NoOverflow>]
let WinnerIndex (level: int) (answer: int) (best: int) (sum: int) =
    Prove.Assume(1 <= level && level <= 10000 && 0 <= answer && answer < level)
    Prove.Assume(-1000000000 <= sum && sum <= 1000000000)
    Prove.Assume((level = 1 && best = -2147483648) || (level > 1 && answer >= 1))
    let replace = Solution.Better(sum, best)
    let winner = (if replace then level else answer)
    1 <= winner && winner <= level &&
        (winner = level) = (level = 1 || sum > best) &&
        (sum <> best || winner = answer)

[<Prove; NoThrow; NoOverflow>]
let FirstHighestTotal (root: TreeNode) =
    Prove.Assume(Prove.IsTree(root, nameof root.left, nameof root.right))
    let levels = Prove.TreeLevels(root, nameof root.``val``)
    Prove.Assume(levels.Length > 0)
    Prove.Assume(levels.Sum(fun row -> int64 row.Length) <= 10000L)
    Prove.Assume(levels.Min(fun row -> row.Min()) >= -100000)
    Prove.Assume(levels.Max(fun row -> row.Max()) <= 100000)
    let sums = levels.Select(fun row -> row.Sum()).ToArray()
    Solution().MaxLevelSum(root) = Array.IndexOf(sums, sums.Max()) + 1
