#nullable enable
using System.Linq;
using static System.Diagnostics.Contracts.Contract;

// Where and Select wait until a consumer enumerates them.
static class LinqQueries
{
    [Prove] static bool Filtered(int[] a) => a.Where(x => x > 0).All(x => x > 0);
    [ProveFails("returns false")] static bool FilteredTooStrong(int[] a) => a.Where(x => x > 0).All(x => x > 1);
    [Prove] static bool Mapped(int[] a) => a.Select(x => x & 1).All(x => x >= 0);
    [ProveFails("returns false")] static bool MappedTooStrong(int[] a) => a.Select(x => x & 3).All(x => x < 3);
    [Prove] static bool Chained(int[] a) =>
        a.Where(x => x > 0 && x < 100).Select(x => x * 2).Where(x => x > 10).All(x => x >= 12 && x < 200);
    [Prove] static bool Widened(long[] a) => a.Where(x => x > 0).Select(x => (int)(x % 10)).All(x => x < 10);
    [Prove] static bool SameCount(int[] a) => a.Where(x => x > 0).Count() == a.Count(x => x > 0);
    [ProveFails("returns false")] static bool DifferentCount(int[] a)
    {
        Requires(a.Length == 1);
        return a.Where(x => x > 0).Count() == a.Count(x => x > 1);
    }
    [Prove] static bool CountFits(int[] a) => a.Where(x => x > 0).Count() <= a.Length;
    [Prove] static bool Present(int[] a)
    {
        Requires(a.Length > 2 && a[2] == 7);
        return a.Where(x => x > 5).Any() && a.Where(x => x > 5).Any(x => x == 7);
    }
    [ProveFails("returns false")] static bool MaybeAbsent(int[] a) => a.Where(x => x > 5).Any();

    [Prove] static bool InLocal(int[] a, int k)
    {
        var above = a.Where(x => x > k);
        return above.All(x => x >= k) && above.Select(x => x).All(x => x > k);
    }

    // The query reads the array when Any runs, after the write.
    [Prove] static bool ReadsLate(int[] a)
    {
        Requires(a.Length > 0);
        var fives = a.Where(x => x == 5);
        a[0] = 5;
        return fives.Any();
    }
    [ProveFails("returns false")] static bool ReadsEarly(int[] a)
    {
        Requires(a.Length > 0 && a[0] == 5);
        var fives = a.Where(x => x == 5);
        a[0] = 4;
        return fives.Any();
    }

    [Prove] static bool GuardedDivision(int[] a) => a.Where(x => x > 0).Select(x => 10 / x).All(x => x <= 10);
    [ProveFails("divides by zero")] static bool UnguardedDivision(int[] a) => a.Select(x => 10 / x).All(x => x <= 10);
    // All stops at the first 10. Count visits the zero.
    [Prove] static bool StopsEarly(int[] a)
    {
        Requires(a.Length == 2 && a[0] == 1 && a[1] == 0);
        return !a.Select(x => 10 / x).All(x => x > 100);
    }
    [ProveFails("divides by zero")] static bool VisitsAll(int[] a)
    {
        Requires(a.Length == 2 && a[0] == 1 && a[1] == 0);
        return a.Select(x => 10 / x).Count() == 2;
    }

    [Prove] static bool SmallSum(int[] a)
    {
        Requires(a.Length == 3 && a[0] == 1 && a[1] == -4 && a[2] == 6);
        return a.Where(x => x > 0).Select(x => x * 2).Sum() == 14;
    }
    [ProveFails("returns false")] static bool WrongSum(int[] a)
    {
        Requires(a.Length == 3 && a[0] == 1 && a[1] == -4 && a[2] == 6);
        return a.Where(x => x > 0).Select(x => x * 2).Sum() == 6;
    }

    [ProveFails("calls System.Linq.Enumerable::Where on null")] static bool NullSource(int[]? a) => a!.Where(x => x > 0).All(x => x > 0);
    [ProveFails("skipped: LINQ ToArray after Where")] static bool Collected(int[] a) => a.Where(x => x > 0).ToArray().Length <= a.Length;
}
