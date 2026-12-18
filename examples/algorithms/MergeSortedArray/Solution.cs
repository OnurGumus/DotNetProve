public class Solution
{
    public void Merge(int[] nums1, int m, int[] nums2, int n)
    {
        int i = m, j = n;
        while (j > 0)
        {
            int dest = i + j - 1;
            if (i > 0 && nums1[i - 1] > nums2[j - 1])
                nums1[dest] = nums1[--i];
            else
                nums1[dest] = nums2[--j];
        }
    }
}
