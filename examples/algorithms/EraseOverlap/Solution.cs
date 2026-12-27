/// <summary>LeetCode 435. Keep the earliest finishing interval that fits after the previous choice.</summary>
public class Solution
{
    /// <summary>Touching endpoints are allowed. Keeping one more interval saves one removal.</summary>
    internal static bool Compatible(int start, int end) => start >= end;

    /// <summary>Compare endpoints directly so extreme coordinates cannot overflow a subtraction.</summary>
    public int EraseOverlapIntervals(int[][] ranges)
    {
        Array.Sort(ranges, (a, b) => a[1].CompareTo(b[1]));
        int end = ranges[0][1], answer = ranges.Length - 1;
        for (int i = 1; i < ranges.Length; i++)
        {
            if (!Compatible(ranges[i][0], end)) continue;
            end = ranges[i][1];
            answer--;
        }
        return answer;
    }
}
