using System.Diagnostics.Contracts;

/// <summary>LeetCode 452. Shoot the right endpoint of the earliest ending balloon still intact.</summary>
public class Solution
{
    /// <summary>An endpoint hit counts. Shoot again only beyond the previous arrow.</summary>
    internal static bool Misses(int start, int end) => start > end;

    /// <summary>Compare endpoints directly so extreme coordinates cannot overflow a subtraction.</summary>
    public int FindMinArrowShots(int[][] ranges)
    {
        var ends = new int[ranges.Length];
        for (int i = 0; i < ranges.Length; i++) ends[i] = ranges[i][1];
        Array.Sort(ends, ranges);
        var starts = new int[ranges.Length];
        for (int i = 0; i < ranges.Length; i++) starts[i] = ranges[i][0];
        return Scan(starts, ends
#if PROOF
            , Prove.Observation<int[]>(0), Prove.Observation<int[]>(1), Prove.Observation<int>(2)
#endif
        );
    }

#if PROOF
    internal static int Scan(int[] starts, int[] ends, int[] points, int[] groups, int j = 0)
#else
    internal static int Scan(int[] starts, int[] ends)
#endif
    {
        int end = ends[0], count = 1;
#if PROOF
        points[0] = end;
        groups[0] = count;
#endif
        for (int i = 1; i < starts.Length; i++)
        {
#if PROOF
            Prove.Invariant(1 <= i && i <= starts.Length && 1 <= count && count <= i);
            Prove.Invariant(points[0] == ends[0] && groups[0] == 1);
            Prove.Invariant(points[i - 1] == end && groups[i - 1] == count && end <= ends[i - 1]);
            Prove.Invariant(j >= i || starts[j] <= points[j] && points[j] <= ends[j]);
            Prove.Invariant(j == 0 || j >= i ||
                (groups[j] == groups[j - 1] && points[j] == points[j - 1]) ||
                ((long)groups[j] == (long)groups[j - 1] + 1 &&
                    starts[j] > points[j - 1] && points[j] == ends[j]));
            Prove.Modifies(points, 0, points.Length);
            Prove.Modifies(groups, 0, groups.Length);
            Prove.Decreases(starts.Length - i);
#endif
            if (Misses(starts[i], end))
            {
                end = ends[i];
                count++;
            }
#if PROOF
            points[i] = end;
            groups[i] = count;
#endif
        }
        return count;
    }
}
