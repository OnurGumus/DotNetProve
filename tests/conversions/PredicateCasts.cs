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

    // Even a singleton query needs two callback scopes. Different values
    // rule out b being a, so the skip must come from the distinct inputs.
    [ProveFails("skipped: nested collection predicates")]
    static bool NestedAny(int[] a, int[] b)
    {
        Prove.Assume(a != null && b != null && a.Length == 1 && b.Length == 1 && a[0] == 0 && b[0] == 1);
        return a.Any(_ => b.Any(y => checked((byte)y) == 0));
    }

    [SeparateInputs, ProveFails("skipped: nested collection predicates")]
    static bool NestedOverflow(int[] a, int[] b)
    {
        Prove.Assume(a != null && b != null && a.Length == 1 && b.Length == 1 && a[0] == 0 && b[0] == 256);
        return a.Any(_ => b.Any(y => checked((byte)y) == 0));
    }

    [ProveFails("skipped: nested collection predicates")]
    static bool NestedAll(int[] b) =>
        new List<int> { 0 }.All(x => b.All(y => checked((byte)y) == x));

    [ProveFails("skipped: nested collection predicates")]
    static bool NestedInContract(int[] a) =>
        System.Diagnostics.Contracts.Contract.ForAll(0, 1, i => a.Any(x => x == i));

    // Any() has no predicate. Retain the write diagnostic for this store.
    [ProveFails("skipped: an array predicate that writes memory")]
    static bool WritesBeforeAny(int[] a)
    {
        Prove.Assume(a != null && a.Length > 0);
        return a.All(x => { a[0] = x; return a.Any(); });
    }

    // The first conversion truncates to zero, so All reaches the overflow.
    [ProveFails("overflows (checked conversion)")]
    static bool FloatCasts() =>
        new double[] { 0.25, 257.25 }.All(x => checked((byte)x) == 0);

    [Prove]
    static bool FloatShortCircuit() =>
        new double[] { 0.25, 257.25 }.Any(x => checked((byte)x) == 0);

    // Both paths use the same array length. Only one reaches the second cast.
    [ProveFails("returns false|overflows (checked conversion)")]
    static bool FloatEither(bool stop) =>
        new double[] { stop ? 1.25 : 0.25, 257.25 }.All(x => checked((byte)x) == 0);

    [ProveFails("overflows (checked conversion)")]
    static bool FloatThrowBeforeDivision() =>
        new double[] { 257.25, 0.25 }.Any(x => 1 / checked((byte)x) > 0);

    // A longer scan must still check its last element.
    [ProveFails("overflows (checked conversion)")]
    static bool PastExactScanLimit()
    {
        var a = new int[9];
        a[8] = 256;
        return a.All(x => checked((byte)x) == 0);
    }

    // An expanded scan has no symbolic witness to share with other queries.
    [Prove]
    static bool IndexedScanAndQuantifiers(int[] a)
    {
        Prove.Assume(a != null && a.Length >= 2);
        var indices = new int[] { 0, 1 };
        return indices.All(i => checked((byte)i) == i && a[i] >= 0)
            == (a[0] >= 0 && a[1] >= 0)
            && a.Any(x => x < 0) == !a.All(x => x >= 0);
    }

    // With matching values the aliased case reaches the unsupported call.
    [ProveFails("skipped: nested collection predicates")]
    static bool NestedAnyAlias(int[] a, int[] b)
    {
        Prove.Assume(a != null && b != null && a.Length == 1 && b.Length == 1 && a[0] == 0 && b[0] == 0);
        return a.Any(_ => b.Any(y => checked((byte)y) == 0));
    }
}
