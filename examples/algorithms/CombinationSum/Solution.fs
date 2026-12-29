namespace LeetCode.CombinationSum

open System
open System.Collections.Generic

/// LeetCode 216. Build increasing digit sequences so each subset has one representation.
type Solution() =
    /// The suffix from first through nine must have enough choices.
    static member internal CanStart(first: int, left: int, sum: int) = first + left <= 10 && first <= sum

    static member internal Snapshot(digits: int[]) = digits.AsSpan().ToArray()

    static member private Choose(digits: int[], result: ResizeArray<IList<int>>, first: int, left: int, sum: int) =
        if left = 0 then
            if sum = 0 then result.Add(Solution.Snapshot digits)
        else
            let mutable d = first
            while Solution.CanStart(d, left, sum) do
                digits[digits.Length - left] <- d
                Solution.Choose(digits, result, d + 1, left - 1, sum - d)
                d <- d + 1

    /// Choose digits in increasing order. Save a copy only when both budgets run out.
    member _.CombinationSum3(k: int, n: int) : IList<IList<int>> =
        let result = ResizeArray<IList<int>>()
        let digits = Array.zeroCreate<int> k
        Solution.Choose(digits, result, 1, k, n)
        result
