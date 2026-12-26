/// <summary>LeetCode 452. Shoot the right endpoint of the earliest ending balloon still intact.</summary>
public class Solution
{
    /// <summary>An endpoint hit counts. Shoot again only beyond the previous arrow.</summary>
    internal static bool Misses(int start, int end) => start > end;

    /// <summary>Compare endpoints directly so extreme coordinates cannot overflow a subtraction.</summary>
    public int FindMinArrowShots(int[][] ranges)
    {
        Array.Sort(ranges, (a, b) => a[1].CompareTo(b[1]));
        int end = ranges[0][1], answer = 1;
        for (int i = 1; i < ranges.Length; i++)
        {
            if (!Misses(ranges[i][0], end)) continue;
            end = ranges[i][1];
            answer++;
        }
        return answer;
    }
}
