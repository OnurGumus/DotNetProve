using System.Collections.Generic;
using System.Linq;

static class PredicateCasts
{
    [ProveFails("overflows (checked conversion)")]
    static bool ThrowingAny(int[] a)
    {
        Prove.Assume(a != null && a.Length == 1 && a[0] == 256);
        return a.Any(x => checked((byte)x) == 0);
    }

    [ProveFails("overflows (checked conversion)")]
    static bool ThrowingAll(int[] a)
    {
        Prove.Assume(a != null && a.Length == 1 && a[0] == -1);
        return a.All(x => checked((byte)x) != 0);
    }

    // A different input still reaches a normal false return.
    [ProveFails("overflows (checked conversion)|returns false")]
    static bool MixedAny(int[] a)
    {
        Prove.Assume(a != null && a.Length == 1 && (a[0] == 256 || a[0] == 1));
        return a.Any(x => checked((byte)x) == 0);
    }

    [Prove]
    static bool SkipThrowingSuffix(int[] a)
    {
        Prove.Assume(a != null && a.Length == 2 && a[0] == 0 && a[1] == 256);
        return a.Any(x => checked((byte)x) == 0) && !a.All(x => checked((byte)x) != 0);
    }

    // An unreachable overflow must not hide a reachable failure.
    [ProveFails("returns false")]
    static bool WrongEarlyResult(int[] a)
    {
        Prove.Assume(a != null && a.Length == 2 && a[0] == 0 && a[1] == 256);
        return !a.Any(x => checked((byte)x) == 0);
    }

    [ProveFails("overflows (checked conversion)")]
    static bool ThrowBeforeMatch(int[] a)
    {
        Prove.Assume(a != null && a.Length == 2 && a[0] == 256 && a[1] == 0);
        return !a.Any(x => checked((byte)x) == 0);
    }

    [ProveFails("overflows (checked conversion)")]
    static bool ThrowingList() => new List<int> { 256 }.Any(x => checked((byte)x) == 0);

    // No later predicate check is reachable after a throwing element.
    [ProveFails("overflows (checked conversion)")]
    static bool ThrowBeforeDivision(int[] a)
    {
        Prove.Assume(a != null && a.Length == 2 && a[0] == 256 && a[1] == 0);
        return a.Any(x => x == 0 ? 1 / x > 0 : checked((byte)x) == 0);
    }

    [ProveFails("returns false")]
    static bool WrongEarlyAll(int[] a)
    {
        Prove.Assume(a != null && a.Length == 2 && a[0] == 0 && a[1] == 256);
        return a.All(x => checked((byte)x) != 0);
    }

    [ProveFails("overflows (checked conversion)")]
    static bool ThrowAfterMiss(int[] a)
    {
        Prove.Assume(a != null && a.Length == 2 && a[0] == 1 && a[1] == 256);
        return a.Any(x => checked((byte)x) == 0);
    }

    [Prove]
    static bool EmptyCheckedScan() =>
        !new int[0].Any(x => checked((byte)x) == 0) && new int[0].All(x => checked((byte)x) == 0);

    [ProveFails("overflows (checked conversion)")]
    static bool DiscardedAny(int[] a)
    {
        Prove.Assume(a != null && a.Length == 1 && a[0] == 256);
        _ = a.Any(x => checked((byte)x) == 0);
        return false;
    }

    [Prove]
    static bool ArbitrarySuffix(int[] a)
    {
        Prove.Assume(a != null && a.Length > 0 && a[0] == 0);
        return a.Any(x => checked((byte)x) == 0) && !a.All(x => checked((byte)x) != 0);
    }
}
