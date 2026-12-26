/// <summary>LeetCode 2215. Report each value that occurs on exactly one side.</summary>
public class Solution
{
    const int Offset = 1000;
    const int Range = 2 * Offset + 1;

    /// <summary>Map each possible integer to one slot. Repeated visits set the same flag.</summary>
    /// <remarks>Adding 1,000 sends the smallest value to slot zero and the
    /// largest to slot 2,000. Setting a flag twice still records one value.</remarks>
    static bool[] Mark(int[] nums)
    {
        var seen = new bool[Range];
        for (int i = 0; i < nums.Length; i++)
        {
            seen[nums[i] + Offset] = true;
        }
        return seen;
    }

    /// <summary>Scan the possible values once, emitting just those unique to the first table.</summary>
    /// <remarks>Subtracting the offset recovers the original value. Visiting
    /// each slot once in increasing order prevents duplicate output.</remarks>
    static int[] Only(bool[] include, bool[] exclude)
    {
        var buffer = new int[Range];
        int count = 0;
        for (int i = 0; i < Range; i++)
        {
            if (include[i] && !exclude[i])
            {
                buffer[count++] = i - Offset;
            }
        }
        // Copy only the populated prefix. Zero is a valid output value.
        var row = new int[count];
        Array.Copy(buffer, row, count);
        return row;
    }

    /// <summary>Return the distinct values in each array that are missing from the other.</summary>
    /// <param name="nums1">First array of 1 to 1,000 values from −1,000 through 1,000.</param>
    /// <param name="nums2">Second array with the same bounds. The two arrays may coincide.</param>
    /// <returns>First-only values in row zero and second-only values in row one.</returns>
    public IList<IList<int>> FindDifference(int[] nums1, int[] nums2)
    {
        var a = Mark(nums1);
        var b = Mark(nums2);
        var left = Only(a, b);
        var right = Only(b, a);
        return new IList<int>[] { left, right };
    }
}
