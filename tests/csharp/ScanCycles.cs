#nullable enable

static class ScanCycles
{
    static int EndOfSevens(int[] a)
    {
        int i = 0;
        while (i < a.Length && a[i] == 7) i += 0;
        return i;
    }

    [ProveFails("repeats a loop state without progress")]
    static bool RepeatedGuard(int[] a)
    {
        Prove.Assume(a.Length > 0 && a[0] == 7);
        return EndOfSevens(a) >= 0;
    }

    // An arbitrary loop head may see a seven later in the array.
    // Execution from the entry cannot take even the first back edge.
    [Prove, NoThrow]
    static bool CannotEnter(int[] a)
    {
        Prove.Assume(a.Length == 0 || a[0] != 7);
        return EndOfSevens(a) == 0;
    }

    // A search for a short witness must respect the input domain.
    [ProveFails("skipped: loop measure does not decrease")]
    static bool OutsideSearch(int[] a)
    {
        Prove.Assume(a.Length >= 4);
        return EndOfSevens(a) >= 0;
    }

    // A stationary cursor alone is insufficient. The second visit exits.
    [ProveFails("skipped: loop measure does not decrease")]
    static bool ChangingLocal(int[] a)
    {
        int visits = 0;
        for (int i = 1; i < a.Length; i += 0)
        {
            if (a[i - 1] == a[i]) return true;
            if (++visits == 2) return true;
        }
        return true;
    }
}
