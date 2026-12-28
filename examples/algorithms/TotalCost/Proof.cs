using System.Diagnostics.Contracts;
#if PROOF
static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool HiringCost(int[] costs, int k, int candidates)
    {
        Prove.Assume(1 <= candidates && candidates <= costs.Length && costs.Length <= 100000);
        Prove.Assume(1 <= k && k <= costs.Length);
        Prove.Assume(Contract.ForAll(0, costs.Length, i => 1 <= costs[i] && costs[i] <= 100000));
        long total = new Solution().TotalCost(costs, k, candidates);
        return total == Prove.SumOfRemovedMinima(costs, k, (before, after) =>
            before < candidates || after < candidates);
    }

    [Prove, NoThrow, NoOverflow]
    static bool WindowWinner(int[] costs, int lo, int hi, int j)
    {
        Prove.Assume(0 <= lo && lo <= hi + 1L && hi < costs.Length);
        Prove.Assume(0 <= j && j < costs.Length && (j < lo || j > hi));
        var left = Solution.Candidates(costs, 0, lo);
        var right = Solution.Candidates(costs, hi + 1, costs.Length);
        int w = Solution.Hire(costs, left, right, lo, hi);
        return 0 <= w && w < costs.Length && (w < lo || w > hi) &&
            (costs[w] < costs[j] || costs[w] == costs[j] && w <= j) &&
            left.Count == lo - (w < lo && lo > hi ? 1 : 0) &&
            right.Count == costs.Length - (hi + 1) - (w > hi && lo > hi ? 1 : 0);
    }

    [Prove, NoThrow, NoOverflow]
    static bool FirstHire(int[] costs, int candidates)
    {
        Prove.Assume(1 <= candidates && candidates <= costs.Length && costs.Length <= 100000);
        Prove.Assume(Contract.ForAll(0, costs.Length, j => 1 <= costs[j] && costs[j] <= 100000));
        long price = new Solution().TotalCost(costs, 1, candidates);
        return Contract.ForAll(0, costs.Length, j =>
                (candidates <= j && j < costs.Length - candidates) || price <= costs[j]) &&
            Contract.Exists(0, costs.Length, j =>
                (j < candidates || j >= costs.Length - candidates) && price == costs[j]);
    }

    /// <summary>For disjoint ordered sides the cheaper head wins and the earlier index resolves equal costs.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool EarlierWorker(int left, int right, int i, int j)
    {
        Prove.Assume(0 <= i && i < j && j < 100000);
        Prove.Assume(1 <= left && left <= 100000 && 1 <= right && right <= 100000);
        return Solution.PickLeft(left, right) == (left < right || left == right && i < j);
    }

    /// <summary>For an arbitrary index, refill transfers exactly the new boundary worker and never crosses sides.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool DisjointWindows(int lo, int hi, bool front, int index)
    {
        Prove.Assume(0 <= lo && lo <= 100000 && lo - 1 <= hi && hi < 100000);
        Prove.Assume(0 <= index && index < 100000);
        int worker = Solution.Refill(lo, hi, front);
        int start = lo + (worker >= 0 && front ? 1 : 0);
        int end = hi - (worker >= 0 && !front ? 1 : 0);
        return ((worker < 0) == (lo > hi)) && start <= end + 1 &&
            ((index < start) == (index < lo || front && index == worker)) &&
            ((index > end) == (index > hi || !front && index == worker)) &&
            ((start <= index && index <= end) == (lo <= index && index <= hi && index != worker));
    }

    /// <summary>The cheaper head beats any live candidate from either side under cost then index order.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool GlobalMinimum(int left, int right, int i, int j, int cost, int index, bool fromLeft)
    {
        Prove.Assume(0 <= i && i < j && j < 100000 && 0 <= index && index < 100000);
        Prove.Assume(1 <= cost && cost <= 100000 && 1 <= left && left <= 100000 && 1 <= right && right <= 100000);
        Prove.Assume(!fromLeft || left < cost || (left == cost && i <= index));
        Prove.Assume(fromLeft || right < cost || (right == cost && j <= index));
        bool first = Solution.PickLeft(left, right);
        int price = (first ? left : right);
        int winner = (first ? i : j);
        return price < cost || (price == cost && winner <= index);
    }
}
#endif
