/// <summary>LeetCode 2336. Represent the set by the numbers that have been removed.</summary>
public class SmallestInfiniteSet
{
    // Only 1,000 operations are allowed. At least one of the first 1,001 numbers remains.
    private readonly bool[] missing = new bool[1001];
    internal bool[] Missing => missing;

    /// <summary>Slot zero represents one. False is the default state of every positive number.</summary>
    internal static int First(bool[] removed)
    {
        for (int i = 0; i < removed.Length; i++)
        {
            if (!removed[i]) return i;
        }
        return removed.Length;
    }

    /// <summary>Mark the first available number absent before returning it.</summary>
    public int PopSmallest()
    {
        int i = First(missing);
        missing[i] = true;
        return i + 1;
    }

    /// <summary>Restoring a present number has no effect.</summary>
    public void AddBack(int num) => missing[num - 1] = false;
}
