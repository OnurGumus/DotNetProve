using System.Diagnostics.Contracts;
public static class Recursion
{
    // Base case n == 0; recursive case assumes Sum(n-1)'s Ensures.
    public static int Sum(int n)
    {
        Prove.Decreases(n);
        Contract.Requires(n >= 0 && n <= 1000);
        Contract.Ensures(Contract.Result<int>() == n * (n + 1) / 2);
        return n == 0 ? 0 : n + Sum(n - 1);
    }

    // No measure: induction without a proof that it ends.
    [ProveFails("with no Prove.Decreases")]
    public static int NoMeasure(int n)
    {
        Contract.Requires(n >= 0 && n <= 1000);
        Contract.Ensures(Contract.Result<int>() == n * (n + 1) / 2);
        return n == 0 ? 0 : n + NoMeasure(n - 1);
    }

    // Loops forever, yet its Ensures "holds" by induction: caught.
    [ProveFails("doesn't go down|breaks the Requires")]
    public static int Forever(int n)
    {
        Prove.Decreases(n);
        Contract.Requires(n >= 0);
        Contract.Ensures(Contract.Result<int>() == 42);
        return Forever(n);
    }

    // Goes up, not down: never ends for n > 0, its Ensures "holds" anyway.
    [ProveFails("doesn't go down|breaks the Requires")]
    public static int Up(int n)
    {
        Prove.Decreases(n);
        Contract.Requires(n >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return n == 0 ? 0 : Up(n + 1);
    }

    // Two arguments: a measure of both. Ackermann-like order would need a
    // tuple; this one is a sum.
    public static int Steps(int a, int b)
    {
        Prove.Decreases((long)a + b);
        Contract.Requires(a >= 0 && b >= 0 && a <= 100 && b <= 100);
        Contract.Ensures(Contract.Result<int>() == a + b);
        if (a > 0) return Steps(a - 1, b) + 1;
        if (b > 0) return Steps(a, b - 1) + 1;
        return 0;
    }

    // The measure after the Ensures is still part of the contract block:
    // checked at the call to itself, not taken as given.
    [ProveFails("doesn't go down|breaks the Requires")]
    public static int ForeverLate(int n)
    {
        Contract.Requires(n >= 0);
        Contract.Ensures(Contract.Result<int>() == 42);
        Prove.Decreases(n);
        return ForeverLate(n);
    }

    // No contract but a measure: run inline (unrolled), the measure says
    // nothing there, and its callers are proved as before.
    static int Count(int n) { Prove.Decreases(n); return n <= 0 ? 0 : 1 + Count(n - 1); }
    [Prove] static bool CountsThree() => Count(3) == 3;

    [Prove] static bool UsesSum(int k) { Prove.Assume(k >= 0 && k <= 1000); return Sum(k) == k * (k + 1) / 2; }
}

// Its only contract is its type's invariant (it writes memory): its measure
// still counts.
public sealed class Shrinker
{
    public int N { get; private set; }
    public Shrinker() { N = 0; }
    public void Shrink(int n)
    {
        Prove.Decreases(n);
        if (n > 0) { N = N; Shrink(n - 1); }
    }
    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(N >= 0);
}

public static class MutualRecursion
{
    // The edge from Third to First is hidden behind an inline helper.
    [ProveFails("with no Prove.Decreases")]
    public static int First(int n)
    {
        Contract.Ensures(Contract.Result<int>() == 42);
        return Second(n);
    }

    [ProveFails("with no Prove.Decreases")]
    public static int Second(int n)
    {
        Contract.Ensures(Contract.Result<int>() == 42);
        return Third(n);
    }

    [ProveFails("with no Prove.Decreases")]
    public static int Third(int n)
    {
        Contract.Ensures(Contract.Result<int>() == 42);
        return Inline(n);
    }

    static int Inline(int n) => First(n);

    [ProveFails("relies on the contract")]
    public static bool CannotAssumeCircularProof(int n) => First(n) == 42;
}

public static class SnapshotRecursion
{
    public static long DrainLong(long[] a, int i)
    {
        Contract.Requires(a != null && i >= 0 && i < a.Length && a[i] >= 0);
        Prove.Modifies(a, i, i + 1);
        Contract.Ensures(Contract.Result<long>() == Contract.OldValue(a[i]));
        if (a[i] == 0) return 0;
        a[i]--;
        return 1 + DrainLong(a, i);
    }

    [ProveFails("Contract.OldValue measure")]
    public static int BelowZero(int[] a)
    {
        Contract.Requires(a != null && a.Length == 1 && a[0] >= -1 && a[0] <= 0);
        Prove.Modifies(a, 0, 1);
        Contract.Ensures(Contract.Result<int>() == Contract.OldValue(a[0]));
        if (a[0] == -1) return -1;
        a[0]--;
        return 1 + BelowZero(a);
    }

    [ProveFails("Prove.Decreases measure")]
    public static int ExplicitWins(int[] a)
    {
        Contract.Requires(a != null && a.Length == 1 && a[0] >= 0 && a[0] <= 1);
        Prove.Decreases(1);
        Prove.Modifies(a, 0, 1);
        Contract.Ensures(Contract.Result<int>() == Contract.OldValue(a[0]));
        if (a[0] == 0) return 0;
        a[0]--;
        return 1 + ExplicitWins(a);
    }

    [ProveFails("no Prove.Decreases")]
    public static void TwoSnapshots(int[] a)
    {
        Contract.Requires(a != null && a.Length == 2 && a[0] == 1 && a[1] == 0);
        Prove.Modifies(a, 0, 2);
        Contract.Ensures(a[0] == Contract.OldValue(a[0]));
        Contract.Ensures(a[1] == Contract.OldValue(a[1]));
        TwoSnapshots(a);
    }
}

#nullable enable
public static class StringRecursion
{
    [NoThrow, NoOverflow]
    public static char LastUnit(string text)
    {
        Contract.Requires(text.Length > 0);
        Contract.Ensures(Contract.Result<char>() == text[text.Length - 1]);
        return text.Length == 1 ? text[0] : LastUnit(text.Substring(1));
    }

    [ProveFails("string length that doesn't go down")]
    static int StalledText(string text)
    {
        Contract.Ensures(Contract.Result<int>() == 42);
        return StalledText(text.Remove(0, 0));
    }

    [ProveFails("no callee measure")]
    static int NullStep(string? text)
    {
        Contract.Ensures(Contract.Result<int>() == 0);
        return text == null ? 0 : NullStep(null);
    }

    [ProveFails("breaks its Ensures")]
    static char WrongEnd(string text)
    {
        Contract.Requires(text.Length > 0);
        Contract.Ensures(Contract.Result<char>() == text[text.Length - 1]);
        return text.Length == 1 ? text[0] : WrongEnd(text.Remove(text.Length - 1, 1));
    }

    // Progress on a different argument is valid with an explicit measure.
    static char FirstUnit(string text, int n)
    {
        Prove.Decreases(n);
        Contract.Requires(text.Length > 0 && n >= 0);
        Contract.Ensures(Contract.Result<char>() == text[0]);
        return n == 0 ? text[0] : FirstUnit(text, n - 1);
    }

    [ProveFails("with no Prove.Decreases")]
    static int AmbiguousLength(string left, string right)
    {
        Contract.Ensures(Contract.Result<int>() == 1);
        return AmbiguousLength(right, left);
    }
}
