using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;

static class EmptyInputs
{
    [NoThrow, ProveFails("values = 0 items []")]
    static int Minimum(int[] values)
    {
        Contract.Requires(values != null);
        return Enumerable.Min(values);
    }

    [NoThrow, ProveFails("values = 0 items []")]
    static int Maximum(int[] values)
    {
        Contract.Requires(values != null);
        return values.Max();
    }

    [NoThrow, ProveFails("scores = 0 items []")]
    static double Mean(int[] scores)
    {
        Contract.Requires(scores != null);
        return scores.Average();
    }

    [NoThrow]
    static double GuardedMean(int[] scores) =>
        scores == null || scores.Length == 0 ? 0 : scores.Average();

    [Prove]
    static bool ExtremaBoundEveryItem(int[] values, int i)
    {
        Prove.Assume(values != null && i >= 0 && i < values.Length);
        return values.Min() <= values[i] && values.Max() >= values[i];
    }

    [Prove]
    static bool MinimumOccurs(int[] values)
    {
        Prove.Assume(values != null && values.Length > 0);
        int lowest = values.Min();
        return values.Any(x => x == lowest);
    }

    [Prove, ProveFails("returns false")]
    static bool MinimumAlwaysZero(int[] values)
    {
        Prove.Assume(values != null && values.Length > 0);
        return values.Min() == 0;
    }

    [Prove]
    static bool AverageDoesNotWrap() =>
        new[] { int.MaxValue, int.MaxValue }.Average() == int.MaxValue;

    [MustThrow(typeof(InvalidOperationException))]
    static int EmptyMaximum() => Enumerable.Max(Array.Empty<int>());

    [MustThrow(typeof(ArgumentNullException))]
    static double NullMean() => Enumerable.Average((int[])null);

    [NoThrow]
    static int CatchEmptyMinimum(int[] values)
    {
        Contract.Requires(values != null);
        try { return values.Min(); }
        catch (InvalidOperationException) { return 0; }
    }

    [NoThrow, ProveFails("on an empty collection")]
    static int EmptyListMinimum(List<int> values)
    {
        Contract.Requires(values != null && values.GetType() == typeof(List<int>));
        return values.Min();
    }

    [NoThrow]
    static double GuardedListMean(List<int> values)
    {
        Contract.Requires(values != null && values.GetType() == typeof(List<int>) && values.Count > 0);
        return values.Average();
    }

    [Prove]
    static bool UpdatedMaximum()
    {
        var values = new List<int> { -10, -1 };
        values[0] = 42;
        return values.Max() == 42;
    }

    [NoThrow, ProveFails("skipped: LINQ requires an exact List<T>")]
    static int CustomEnumeration(List<int> values)
    {
        Contract.Requires(values != null && values.Count > 0);
        return values.Min();
    }

    [NoThrow, ProveFails("values = 0 items []")]
    static int SmallestKey(int[] values)
    {
        Contract.Requires(values != null);
        return values.MinBy(x => x % 10);
    }

    [NoThrow]
    static int GuardedLargestKey(int[] values) =>
        values == null || values.Count() == 0 ? 0 : values.MaxBy(x => -x);

    [Prove]
    static bool FirstKeyWins() => new[] { 23, 11, 21 }.MinBy(x => x % 10) == 11;

    [Prove]
    static bool AllKeysEqual(int[] values)
    {
        Prove.Assume(values != null && values.Length > 0);
        return values.MaxBy(x => 0) == values[0];
    }

    [Prove, ProveFails("returns false")]
    static bool KeyIsNotItem() => new[] { 23, 11, 21 }.MinBy(x => x % 10) == 1;

    [NoThrow, ProveFails("divides by zero")]
    static int LaterKeyThrows() => new[] { 1, 0 }.MaxBy(x => 10 / x);

    [MustThrow(typeof(ArgumentNullException))]
    static int NullKeySelector() => Array.Empty<int>().MinBy((Func<int, int>)null);

    [Prove]
    static bool ListCounts(List<int> values)
    {
        Prove.Assume(values != null && values.GetType() == typeof(List<int>));
        return values.Count() == values.Count && values.LongCount() == values.Count;
    }

    [Prove]
    static bool EmptyCount() => Array.Empty<int>().Count(x => 1 / x > 0) == 0;

    [Prove]
    static bool CountSelected() => new[] { -7, 0, 2, 4 }.LongCount(x => x > 0) == 2;

    [Prove]
    static bool CountBounds(int[] values)
    {
        Prove.Assume(values != null);
        int n = values.Count(x => x > 0);
        return n >= 0 && n <= values.Length && (n > 0) == values.Any(x => x > 0);
    }

    [NoThrow, ProveFails("divides by zero")]
    static int CountVisitsAll() => new[] { 1, 0 }.Count(x => 10 / x > 0);

    [Prove]
    static bool SingletonAverage(int x) => new[] { x }.Average() == x;

    [Prove]
    static bool GenericMaximum(int[] values)
    {
        Prove.Assume(values != null && values.Length > 0);
        return Enumerable.Max<int>(values) >= values[0];
    }

    [NoThrow, ProveFails("Math.Abs of MinValue")]
    static int KeyOverflow() => new[] { 1, int.MinValue }.MinBy(x => Math.Abs(x));

    [NoThrow, ProveFails("skipped: MaxBy requires a read-only integer selector")]
    static int WritingSelector(int[] values)
    {
        Contract.Requires(values != null && values.Length > 0);
        return values.MaxBy(x => values[0] = x);
    }

    [Prove]
    static bool EmptyNullable()
    {
        int?[] values = Array.Empty<int?>();
        return values.Min() == null && values.Max() == null && values.Average() == null;
    }

    [Prove]
    static bool AllMissing()
    {
        var values = new int?[10];
        return values.Min() == null && values.Max() == null && values.Average() == null
            && values.Count() == 10 && values.LongCount() == 10;
    }

    [Prove]
    static bool SkipMissing()
    {
        int?[] values = { null, -5, null, 8 };
        return values.Min() == -5 && values.Max() == 8 && values.Average() == 1.5;
    }

    [Prove]
    static bool NullableLimits()
    {
        int?[] high = { null, int.MaxValue };
        int?[] low = { int.MinValue, null };
        return high.Min() == int.MaxValue && low.Max() == int.MinValue;
    }

    [NoThrow]
    static double? NullableMean(int?[] values)
    {
        Contract.Requires(values != null);
        return values.Average();
    }

    [Prove]
    static bool PresentItem(int?[] values, int i)
    {
        Prove.Assume(values != null && i >= 0 && i < values.Length && values[i].HasValue);
        return values.Min() <= values[i];
    }

    [Prove]
    static bool PresentMean(int?[] values, int i)
    {
        Prove.Assume(values != null && i >= 0 && i < values.Length && values[i].HasValue);
        return values.Average().HasValue;
    }

    [NoThrow, ProveFails("empty Nullable")]
    static int MissingMinimum() => new int?[1].Min().Value;

    [MustThrow(typeof(ArgumentNullException))]
    static int? NullNullableSource() => Enumerable.Max((int?[])null);

    [Prove]
    static bool UpdatedNullable(int x)
    {
        int?[] values = { 4, null };
        values[0] = null;
        values[1] = x;
        return values.Min() == x && values.Max() == x;
    }

    [Prove]
    static bool ProjectedExtrema()
    {
        int[] values = { 23, 11, 21 };
        return values.Min(x => x % 10) == 1 && values.Max(x => x % 10) == 3;
    }

    [NoThrow, ProveFails("scores = 0 items []")]
    static double ProjectedMean(int[] scores)
    {
        Contract.Requires(scores != null);
        return scores.Average(x => x % 10);
    }

    [NoThrow]
    static double GuardedProjection(int[] values) =>
        values == null || !values.Any() ? 0 : values.Average(x => x % 10);

    [NoThrow, ProveFails("divides by zero")]
    static int LaterProjectionThrows() => new[] { 1, 0 }.Min(x => 1 / x);

    [NoThrow, ProveFails("empty Nullable")]
    static double UncheckedNullableMean(int?[] values)
    {
        Contract.Requires(values != null);
        return values.Average().Value;
    }

    [Prove, ProveFails("returns false")]
    static bool AverageAlwaysZero(int[] values)
    {
        Prove.Assume(values != null && values.Length > 0 && values[0] == 1);
        return values.Average() == 0;
    }

    // A singleton witness cannot explain a failure on this domain.
    [Prove, ProveFails("skipped: fold invariant inconclusive")]
    static bool LongMeanClaim(int[] values)
    {
        Prove.Assume(values != null && values.Length > 8);
        return values.Average() == 0;
    }

    [NoThrow, ProveFails("empty Nullable")]
    static double AllMissingMean() => new int?[9].Average().Value;

    [NoThrow, ProveFails("divides by zero")]
    static int NoMatches() => 10 / new int[9].Count(x => x > 0);

    [NoThrow, ProveFails("on an empty collection")]
    static int AllMatchBeforeEmpty(int[] values, int[] other)
    {
        Contract.Requires(values != null && other != null);
        return values.Count(x => x > 0) >= 2 ? other.Min() : 0;
    }

    [Prove, ProveFails("values = 2 items [42, null]")]
    static bool NullableWitness(int?[] values)
    {
        Prove.Assume(values != null && values.Length == 2 && values[0] == 42 && !values[1].HasValue);
        return values.Max() == null;
    }

    // The second item would divide by zero if evaluation continued.
    [NoThrow, ProveFails("overflows (checked arithmetic)")]
    static int FirstKeyOverflows()
    {
        var values = new int[9];
        values[0] = int.MaxValue;
        values[1] = -1;
        return values.MinBy(x => 10 / checked(x + 1));
    }

    [NoThrow, ProveFails("overflows (checked arithmetic)")]
    static int FirstPredicateOverflows()
    {
        var values = new int[9];
        values[0] = int.MaxValue;
        values[1] = -1;
        return values.Count(x => 10 / checked(x + 1) > 0);
    }

    [NoThrow, ProveFails("values = 2 items [null, null]")]
    static double NonemptyMissingMean(int?[] values)
    {
        Contract.Requires(values != null && values.Length >= 2);
        return values.Average().Value;
    }

    [Prove, ProveFails("values = 4 items [-1, null, 0, ...]")]
    static bool NullablePrefix(int?[] values)
    {
        Prove.Assume(values != null && values.Length == 4 && values[0] == -1 &&
                     !values[1].HasValue && values[2] == 0);
        return values.Min() == null;
    }

    [Prove, ProveFails("returns false")]
    static bool PresentMean(int?[] values)
    {
        Prove.Assume(values != null && values.Length == 9 && values[0] == 42);
        return !values.Average().HasValue;
    }

    [Prove, ProveFails("skipped: fold invariant inconclusive")]
    static bool UnknownMean(int?[] values)
    {
        Prove.Assume(values != null && values.Length == 9 && values[0] == 42);
        return values.Average().Value == 0;
    }
}
