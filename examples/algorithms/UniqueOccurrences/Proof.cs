#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Count each possible value independently. Slot zero stands
    /// for −1000 and the final slot stands for 1000.</summary>
    static int[] Frequencies(int[] input)
    {
        var counts = new int[2001];
        for (int i = 0; i < counts.Length; i++)
            counts[i] = input.AsSpan().Count(-1000 + i);
        return counts;
    }

    /// <summary>Every positive count must differ from every earlier count.
    /// Missing values may share zero.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool DistinctFrequencies(int[] arr)
    {
        Prove.Assume(1 <= arr.Length && arr.Length <= 1000);
        Prove.Assume(Contract.ForAll(0, arr.Length, i => -1000 <= arr[i] && arr[i] <= 1000));
        Prove.Modifies(arr, 0, 0);
        var counts = Frequencies(arr);
        bool result = new Solution().UniqueOccurrences(arr);
        bool distinct = Contract.ForAll(0, counts.Length, i =>
            counts[i] == 0 || Contract.ForAll(0, i, j => counts[j] != counts[i]));
        return result == distinct;
    }
}
#endif
