using System.Diagnostics.Contracts;

// Decisions used when pruning equivalent worker orderings. The caller
// resolves both locations before asking whether they commute.
[Pure]
static class ScheduleReduction
{
    public const int MaxWorkers = 4;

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

    public static bool ValidWorkers(int count, bool instance)
    {
        Contract.Ensures(Contract.Result<bool>() == (!instance && (count == 2 || count == 3 || count == 4)));
        return !instance && count is >= 2 and <= MaxWorkers;
    }

    // Every runnable worker is either eligible or sleeping, never both.
    public static int Eligible(int runnable, int sleeping)
    {
        Contract.Ensures((Contract.Result<int>() & sleeping) == 0);
        Contract.Ensures((Contract.Result<int>() | (runnable & sleeping)) == runnable);
        return runnable & ~sleeping;
    }

    public static bool CanAcquire(int owner, int worker)
    {
        Contract.Requires(owner >= -1 && owner < 4 && worker >= 0 && worker < 4);
        Contract.Ensures(!Contract.Result<bool>() == (owner >= 0 && owner != worker));
        return owner == -1 || owner == worker;
    }

    // A failed release never frees a lock. Zero removes the final owner.
    public static int ReleaseDepth(int owner, int worker, int depth)
    {
        Contract.Requires(depth >= 0 && (depth == 0) == (owner == -1));
        Contract.Requires(worker >= 0 && worker < 4);
        Contract.Ensures((Contract.Result<int>() == -1) == (depth == 0 || worker != owner));
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() >= 0 && Contract.Result<int>() + 1 == depth);
        return owner == worker ? depth - 1 : -1;
    }

    // A leave runs exactly the finally handlers for the regions it exits.
    public static bool ExitsRegion(int source, int target, int offset, int length)
    {
        Contract.Requires(offset >= 0 && length >= 0);
        Contract.Ensures(Contract.Result<bool>() ==
            (source >= offset && source < (long)offset + length &&
             (target < offset || target >= (long)offset + length)));
        return source >= offset && source - offset < length && (target < offset || target - offset >= length);
    }
}
