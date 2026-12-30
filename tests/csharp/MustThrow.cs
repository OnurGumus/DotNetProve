using System;
using System.Diagnostics.Contracts;

static class RequiredExceptions
{
    static void Sort<T>(T[] items, Comparison<T> comparison)
    {
        if (items == null) throw new ArgumentNullException(nameof(items));
        if (comparison == null) throw new ArgumentNullException(nameof(comparison));
    }

    [MustThrow(typeof(ArgumentNullException))]
    static void SortRejectsNullComparison() => Sort(new int[0], null);

    static void Guard(Comparison<int> comparison)
    {
        if (comparison == null) throw new ArgumentNullException(nameof(comparison));
    }

    [MustThrow(typeof(ArgumentNullException))]
    static void RejectNullComparison() => Guard(null);

    [MustThrow(typeof(ArgumentNullException)), ProveFails("returns normally")]
    static void MissingComparisonGuard() => Unguarded(null);

    static void Unguarded(Comparison<int> comparison) { }

    static int Validate(int n)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(n);
        return n;
    }

    [MustThrow(typeof(ArgumentOutOfRangeException))]
    static int RejectNegative(int n)
    {
        Prove.Assume(n < 0);
        return Validate(n);
    }

    [MustThrow(typeof(ArgumentOutOfRangeException)), ProveFails("returns normally")]
    static int AcceptsZero(int n)
    {
        Prove.Assume(n <= 0);
        return Validate(n);
    }

    [MustThrow(typeof(ArgumentException)), ProveFails("throws System.ArgumentNullException instead")]
    static void ExactType() => throw new ArgumentNullException("name");

    [MustThrow(typeof(ArgumentException))]
    static void BothBranches(int n)
    {
        if (n == 0) throw new ArgumentException("zero");
        throw new ArgumentException();
    }

    [MustThrow(typeof(InvalidOperationException)), ProveFails("throws System.DivideByZeroException instead")]
    static void EarlierFailure(int n)
    {
        _ = 100 / n;
        throw new InvalidOperationException();
    }

    [MustThrow(typeof(DivideByZeroException))]
    static int ZeroDivisorMustThrow(int n)
    {
        Contract.Requires(n == 0);
        return 100 / n;
    }

    [Prove, ProveFails("whose contract requires a throw")]
    static bool CannotAssumeNormalReturn() => ZeroDivisorMustThrow(0) == 0;

    [MustThrow(typeof(ArgumentException)), ProveFails("does not establish a throw")]
    static void HiddenReturn(int n)
    {
        if (n == 0) throw new ArgumentException();
        Prove.Assume(false);
    }

    [NoThrow]
    static int One()
    {
        Contract.Ensures(Contract.Result<int>() == 1);
        return 1;
    }

    [MustThrow(typeof(InvalidOperationException))]
    static void ThrowAfterSummary()
    {
        if (One() == 1) throw new InvalidOperationException();
    }

    [MustThrow(typeof(InvalidOperationException)), ProveFails("returns normally")]
    static void SummaryOnOneBranch(bool useHelper)
    {
        if (useHelper && One() == 1) throw new InvalidOperationException();
    }

    [MustThrow(typeof(ArgumentOutOfRangeException)), ProveFails("returns normally")]
    static void GuardAlone(int n) => ArgumentOutOfRangeException.ThrowIfNegative(n);

    [MustThrow(typeof(OverflowException))]
    static int CheckedLimit(int n)
    {
        Prove.Assume(n == int.MaxValue);
        return checked(n + 1);
    }

    [MustThrow(typeof(IndexOutOfRangeException))]
    static int BeyondArray() => (new int[0])[0];

    [MustThrow(typeof(NullReferenceException))]
    static int NullLength(int[] xs)
    {
        Prove.Assume(xs == null);
        return xs.Length;
    }

    [MustThrow(typeof(ArgumentNullException))]
    static void NullArgument() => ArgumentException.ThrowIfNullOrEmpty(null);

    [MustThrow(typeof(ArgumentException))]
    static void EmptyArgument() => ArgumentException.ThrowIfNullOrEmpty("");

    [MustThrow(typeof(ArgumentException)), ProveFails("returns normally")]
    static bool FalseIsNormal() => false;

    [MustThrow(typeof(ArgumentException)), ProveFails("calls FailFast")]
    static void AbortIsNotThrow() => Environment.FailFast("abort");

    [MustThrow(typeof(ArgumentException)), NoThrow, ProveFails("skipped: check [NoThrow] separately")]
    static void Contradiction() => throw new ArgumentException();

    [MustThrow(typeof(int)), ProveFails("skipped: [MustThrow] needs a supported framework exception type")]
    static void NotAnException() => throw new ArgumentException();

    [MustThrow(typeof(ArgumentException)), ProveFails("returns normally")]
    static void HandlesIt()
    {
        try { throw new ArgumentException(); }
        catch (ArgumentException) { }
    }
}

sealed class RejectingConstructor
{
    [MustThrow(typeof(InvalidOperationException))]
    public RejectingConstructor() => throw new InvalidOperationException();
}
