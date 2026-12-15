using System.Diagnostics.Contracts;

// Decisions used when pruning equivalent worker orderings. The caller
// resolves both locations before asking whether they commute.
[Pure]
static class ScheduleReduction
{
    public static bool Independent(bool sameRegion, bool eitherWrites,
        ulong a, int aBytes, ulong b, int bBytes)
    {
        Contract.Requires(aBytes == 1 || aBytes == 4);
        Contract.Requires(bBytes == 1 || bBytes == 4);
        // Overlap means one field starts at a byte of the other field.
        Contract.Ensures(Contract.Result<bool>() == (!sameRegion || !eitherWrites ||
            (a != b &&
             (aBytes == 1 || (unchecked(a + 1) != b && unchecked(a + 2) != b && unchecked(a + 3) != b)) &&
             (bBytes == 1 || (unchecked(b + 1) != a && unchecked(b + 2) != a && unchecked(b + 3) != a)))));

        // Distances wrap with the logical addresses. An exclusive end can
        // itself wrap to zero, even when the last byte is exactly ulong.MaxValue.
        return !eitherWrites || !sameRegion ||
            (unchecked(b - a) >= (ulong)aBytes && unchecked(a - b) >= (ulong)bBytes);
    }

    // Earlier runnable siblings and already sleeping workers are candidates.
    // The scheduler still checks independence before deferring any of them.
#if SELF_PROOF
    [NoOverflow]
#endif
    public static int SleepCandidates(int runnable, int sleeping, int chosen)
    {
        Contract.Requires(runnable >= 0 && runnable <= 15);
        Contract.Requires(sleeping >= 0 && sleeping <= 15);
        Contract.Requires(chosen >= 0 && chosen < 4);
        Contract.Requires((runnable & ~sleeping & (1 << chosen)) != 0);
        Contract.Ensures((Contract.Result<int>() & ~runnable) == 0);
        Contract.Ensures(((Contract.Result<int>() & 1) != 0) == ((runnable & 1) != 0 && (chosen > 0 || (sleeping & 1) != 0)));
        Contract.Ensures(((Contract.Result<int>() & 2) != 0) == ((runnable & 2) != 0 && (chosen > 1 || (sleeping & 2) != 0)));
        Contract.Ensures(((Contract.Result<int>() & 4) != 0) == ((runnable & 4) != 0 && (chosen > 2 || (sleeping & 4) != 0)));
        Contract.Ensures((Contract.Result<int>() & 8) == (runnable & sleeping & 8));

        return runnable & (sleeping | ((1 << chosen) - 1));
    }
}
