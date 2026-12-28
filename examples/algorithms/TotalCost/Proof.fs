module LeetCode.TotalCost.Proof

open System
open System.Diagnostics.Contracts

[<Prove; NoThrow; NoOverflow>]
let HiringCost (costs: int[]) (k: int) (candidates: int) =
    Prove.Assume(1 <= candidates && candidates <= costs.Length && costs.Length <= 100000)
    Prove.Assume(1 <= k && k <= costs.Length)
    Prove.Assume(Contract.ForAll(0, costs.Length, fun i -> 1 <= costs[i] && costs[i] <= 100000))
    let total = Solution().TotalCost(costs, k, candidates)
    total = Prove.SumOfRemovedMinima(costs, k, fun before after ->
        before < candidates || after < candidates)

[<Prove; NoThrow; NoOverflow>]
let WindowWinner (costs: int[]) (lo: int) (hi: int) (j: int) =
    Prove.Assume(0 <= lo && int64 lo <= int64 hi + 1L && hi < costs.Length)
    Prove.Assume(0 <= j && j < costs.Length && (j < lo || j > hi))
    let left = Solution.Candidates(costs, 0, lo)
    let right = Solution.Candidates(costs, hi + 1, costs.Length)
    let w = Solution.Hire(costs, left, right, lo, hi)
    0 <= w && w < costs.Length && (w < lo || w > hi) &&
        (costs[w] < costs[j] || costs[w] = costs[j] && w <= j) &&
        left.Count = lo - (if w < lo && lo > hi then 1 else 0) &&
        right.Count = costs.Length - (hi + 1) - (if w > hi && lo > hi then 1 else 0)

[<Prove; NoThrow; NoOverflow>]
let FirstHire (costs: int[]) (candidates: int) =
    Prove.Assume(1 <= candidates && candidates <= costs.Length && costs.Length <= 100000)
    Prove.Assume(Contract.ForAll(0, costs.Length, fun j -> 1 <= costs[j] && costs[j] <= 100000))
    let price = Solution().TotalCost(costs, 1, candidates)
    Contract.ForAll(0, costs.Length, fun j ->
        (candidates <= j && j < costs.Length - candidates) || price <= int64 costs[j]) &&
        Contract.Exists(0, costs.Length, fun j ->
            (j < candidates || j >= costs.Length - candidates) && price = int64 costs[j])

/// For disjoint ordered sides the cheaper head wins and the earlier index resolves equal costs.
[<Prove; NoThrow; NoOverflow>]
let EarlierWorker (left: int) (right: int) (i: int) (j: int) =
    Prove.Assume(0 <= i && i < j && j < 100000)
    Prove.Assume(1 <= left && left <= 100000 && 1 <= right && right <= 100000)
    Solution.PickLeft(left, right) = (left < right || left = right && i < j)

/// For an arbitrary index, refill transfers exactly the new boundary worker and never crosses sides.
[<Prove; NoThrow; NoOverflow>]
let DisjointWindows (lo: int) (hi: int) (front: bool) (index: int) =
    Prove.Assume(0 <= lo && lo <= 100000 && lo - 1 <= hi && hi < 100000)
    Prove.Assume(0 <= index && index < 100000)
    let worker = Solution.Refill(lo, hi, front)
    let start = lo + (if worker >= 0 && front then 1 else 0)
    let limit = hi - (if worker >= 0 && not front then 1 else 0)
    ((worker < 0) = (lo > hi)) && start <= limit + 1 &&
        ((index < start) = (index < lo || front && index = worker)) &&
        ((index > limit) = (index > hi || not front && index = worker)) &&
        ((start <= index && index <= limit) = (lo <= index && index <= hi && index <> worker))

/// The cheaper head beats any live candidate from either side under cost then index order.
[<Prove; NoThrow; NoOverflow>]
let GlobalMinimum (left: int) (right: int) (i: int) (j: int) (cost: int) (index: int) (fromLeft: bool) =
    Prove.Assume(0 <= i && i < j && j < 100000 && 0 <= index && index < 100000)
    Prove.Assume(1 <= cost && cost <= 100000 && 1 <= left && left <= 100000 && 1 <= right && right <= 100000)
    Prove.Assume(not fromLeft || left < cost || (left = cost && i <= index))
    Prove.Assume(fromLeft || right < cost || (right = cost && j <= index))
    let first = Solution.PickLeft(left, right)
    let price = (if first then left else right)
    let winner = (if first then i else j)
    price < cost || (price = cost && winner <= index)
