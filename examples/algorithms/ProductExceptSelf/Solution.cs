/// <summary>LeetCode 238. Multiply all entries except the one at the output index.</summary>
public class Solution
{
    /// <summary>Builds the products to the left, then includes the products to the right.</summary>
    /// <param name="nums">Two to 100,000 values from -30 to 30. Every prefix, suffix
    /// and answer must fit a signed 32-bit integer.</param>
    /// <returns>At each index, the product of the entries strictly before and after it.</returns>
    /// <remarks>The output doubles as scratch space. Two linear passes use constant
    /// extra space, and neither pass divides by a potentially zero factor.</remarks>
    public int[] ProductExceptSelf(int[] nums)
    {
        var answer = new int[nums.Length];
        int prefix = 1;
        for (int i = 0; i < nums.Length; i++)
        {
            // Save before multiplying so the current number stays out.
            answer[i] = prefix;
            prefix = unchecked(prefix * nums[i]);
        }

        int suffix = 1, end = nums.Length;
        while (end > 0)
        {
            end--;
            // Only positions after end contributed to suffix. Zeros need no special case.
            answer[end] = unchecked(answer[end] * suffix);
            suffix = unchecked(suffix * nums[end]);
        }
        return answer;
    }
}
