#if PROOF

static class Proof
{
    /// <summary>Every slot starts available, including the spare slot beyond the call budget.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool InitiallyPresent(int i)
    {
        Prove.Assume(0 <= i && i <= 1000);
        var set = new SmallestInfiniteSet();
        return set.Missing.Length == 1001 && !set.Missing[i];
    }

    /// <summary>Pop the first available number. Check the effect on an arbitrary slot.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool FirstPresent(SmallestInfiniteSet set, int free, int i)
    {
        var slots = set.Missing;
        Prove.Assume(slots.Length == 1001);
        Prove.Assume(0 <= free && free < slots.Length && !slots[free]);
        Prove.Assume(0 <= i && i < slots.Length);

        bool absent = slots[i];
        int first = set.PopSmallest() - 1;
        return 0 <= first && first <= free &&
            (i >= first || absent) && (i != first || !absent) &&
            set.Missing[i] == (i == first || absent);
    }

    /// <summary>Restore an arbitrary number without affecting any other position.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool RestoreOne(SmallestInfiniteSet set, int num, int i)
    {
        Prove.Assume(set.Missing.Length == 1001 && 1 <= num && num <= 1000);
        Prove.Assume(0 <= i && i <= 1000);
        bool absent = set.Missing[i];
        set.AddBack(num);
        return i + 1 == num ? !set.Missing[i] : set.Missing[i] == absent;
    }

    [LoopProof("First")]
    static long FirstLoop(bool[] removed, int i)
    {
        Prove.Invariant(0 <= i && i <= removed.Length);
        Prove.Invariant(System.Diagnostics.Contracts.Contract.ForAll(0, i, j => removed[j]));
        return removed.Length - i;
    }
}
#endif
