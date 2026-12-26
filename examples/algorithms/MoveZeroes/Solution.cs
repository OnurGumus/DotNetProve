/// <summary>LeetCode 283. Keep nonzero values in order and move zeroes to the end.</summary>
public class Solution
{
    /// <summary>Maintains a gap of zeroes between the packed prefix and the unread suffix.</summary>
    /// <param name="nums">One to 10,000 signed integers, updated in place.</param>
    /// <remarks>Each nonzero value takes the next free slot, so even repeated values
    /// keep their original order. The two cursors need constant space and make one pass.</remarks>
    public void MoveZeroes(int[] nums)
    {
        int write = 0;
        for (int read = 0; read < nums.Length; read++)
        {
            if (nums[read] == 0) continue;
            // Without a gap, clearing the source would erase the value we just kept.
            if (write != read)
            {
                nums[write] = nums[read];
                nums[read] = 0;
            }
            write++;
        }
    }
}
