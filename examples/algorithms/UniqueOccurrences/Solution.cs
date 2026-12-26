/// <summary>LeetCode 1207. Decide whether all present values have different frequencies.</summary>
public class Solution
{
    /// <summary>Translate the range −1,000 through 1,000 to consecutive slots starting at zero.</summary>
    static void Profile(int[] arr, int[] counts)
    {
        for (int i = 0; i < arr.Length; i++)
            counts[arr[i] + 1000]++;
    }

    /// <summary>Let each positive frequency name its first owner. A second claim
    /// proves that two distinct values occur equally often.</summary>
    /// <param name="arr">One to 1,000 integers from −1,000 through 1,000.</param>
    public bool UniqueOccurrences(int[] arr)
    {
        var counts = new int[2001];
        Profile(arr, counts);

        var owner = new int[arr.Length + 1];
        for (int i = 0; i < counts.Length; i++)
        {
            int frequency = counts[i];
            if (frequency == 0) continue;
            if (owner[frequency] != 0) return false;
            // Store i + 1 so zero is available for an unclaimed frequency.
            owner[frequency] = i + 1;
        }
        return true;
    }
}
