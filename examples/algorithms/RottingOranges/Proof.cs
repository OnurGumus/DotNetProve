#if PROOF
using System.Linq;

static class Proof
{
    /// <summary>Exactly one fresh cell changes per successful infection and the second attempt fails.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool InfectOnce(int[] row, int c, int i)
    {
        Prove.Assume(0 <= c && c < row.Length && row.Length <= 10);
        Prove.Assume(0 <= i && i < row.Length);
        int old = row[i];
        bool fresh = row[c] == 1;
        bool changed = Solution.Infect(row, c);
        return changed == fresh && row[i] == (i == c && fresh ? 2 : old) && !Solution.Infect(row, c);
    }

    /// <summary>The new tail preserves FIFO distance order and attains the shortest possible unseen path.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool EarliestMinute(int layer, int tail, int predecessor)
    {
        Prove.Assume(0 <= layer && layer < 100);
        Prove.Assume(layer <= tail && tail - layer <= 1);
        Prove.Assume(layer <= predecessor && predecessor < 100);
        int time = Solution.Arrival(layer);
        return tail <= time && time - layer == 1 && time <= predecessor + 1 &&
            (predecessor != layer || time == predecessor + 1);
    }

    /// <summary>Maintain the fresh count and maximum time when infection succeeds or has no effect.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool RemainingFruit(int[] row, int column, int fresh, int minutes, int time, int reached, int initial)
    {
        Prove.Assume(0 <= column && column < row.Length && row.Length <= 10);
        Prove.Assume(0 <= reached && reached <= initial && initial <= 100 && fresh == initial - reached);
        Prove.Assume(0 <= minutes && minutes <= time && time <= 100);
        Prove.Assume(row[column] != 1 || fresh > 0);
        bool changed = Solution.Infect(row, column);
        int infected = reached + (changed ? 1 : 0);
        int left = fresh - (changed ? 1 : 0);
        int last = (changed ? time : minutes);
        int answer = Solution.Finish(left, last);
        return left >= 0 && left + infected == initial &&
            last >= minutes && (infected == initial ? answer == last : answer == -1);
    }

    [Prove, NoThrow, NoOverflow]
    static bool MaximumDistance(int[][] grid)
    {
        Prove.Assume(Prove.Rectangular(grid, 10, 10));
        Prove.Assume(Prove.DisjointRows(grid));
        var fresh = Prove.Cells(grid, 1);
        var times = Prove.Distances(Prove.Cells(grid, 2), fresh, fresh, Adjacency.Orthogonal);
        int expected = Enumerable.Contains(times, -1) ? -1 : times.DefaultIfEmpty(0).Max();
        return new Solution().OrangesRotting(grid) == expected;
    }
}
#endif
