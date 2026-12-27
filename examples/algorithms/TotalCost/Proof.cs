#if PROOF
static class Proof
{
    /// <summary>Sum k hires from the first or last candidates remaining, minimizing cost then original index.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool HiringTotal(int[] costs, int k, int candidates)
    {
        Prove.Assume(Prove.HiringWindow(costs, k, candidates, 100000, 100000));
        return Prove.HiringCost(costs, k, candidates, new Solution().TotalCost(costs, k, candidates));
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
        int worker = Solution.HasWorker(lo, hi) ? (front ? lo : hi) : -1;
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
