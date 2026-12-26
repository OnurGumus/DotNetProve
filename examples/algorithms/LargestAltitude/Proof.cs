#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Point zero is the start. Each leg adds its gain to the previous point.</summary>
    static int[] Heights(int[] gain)
    {
        var height = new int[gain.Length + 1];
        for (int i = 0; i < gain.Length; i++)
            height[i + 1] = height[i] + gain[i];
        return height;
    }

    /// <summary>The maximum must be reached on the ride, even if the start
    /// is the only point that reaches it.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool HighestPoint(int[] gain)
    {
        Prove.Assume(1 <= gain.Length && gain.Length <= 100);
        Prove.Assume(Contract.ForAll(0, gain.Length, i => -100 <= gain[i] && gain[i] <= 100));
        Prove.Modifies(gain, 0, 0);

        int expected = Heights(gain).Max();
        return new Solution().LargestAltitude(gain) == expected;
    }
}
#endif
