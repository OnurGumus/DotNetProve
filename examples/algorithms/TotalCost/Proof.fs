module LeetCode.TotalCost.Proof

open System

/// Sum k hires from the first or last candidates remaining, minimizing cost then original index.
[<Prove; NoThrow; NoOverflow>]
let HiringTotal (costs: int[]) (k: int) (candidates: int) =
    Prove.Assume(Prove.HiringWindow(costs, k, candidates, 100000, 100000))
    Prove.HiringCost(costs, k, candidates, Solution().TotalCost(costs, k, candidates))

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
    let worker = if Solution.HasWorker(lo, hi) then (if front then lo else hi) else -1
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
