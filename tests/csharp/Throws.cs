using System;
using System.Diagnostics.Contracts;

static class AllowedExceptions
{
    [Throws(typeof(ArgumentOutOfRangeException))]
    static int ValidateCount(int n)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(n);
        return n;
    }

    [Throws(typeof(ArgumentException))]
    static bool AlwaysReturns(int n) => n > 0;

    [Throws(typeof(ArgumentException))]
    static void AlwaysRejects() => throw new ArgumentException();

    [Throws(typeof(ArgumentException)), ProveFails("throws System.ArgumentNullException outside")]
    static void DifferentSubclass() => throw new ArgumentNullException("name");

    [Throws(typeof(ArgumentException)), Throws(typeof(ArgumentNullException))]
    static void CheckName(string name) => ArgumentException.ThrowIfNullOrEmpty(name);

    [Throws(typeof(ArgumentNullException)), ProveFails("throws System.ArgumentException outside")]
    static void MissingEmptyGuard(string name) => ArgumentException.ThrowIfNullOrEmpty(name);

    [Throws(typeof(IndexOutOfRangeException))]
    static char ReadChar(int i) => "abc"[i];

    [Throws(typeof(ArgumentOutOfRangeException))]
    static string Suffix(int start) => "abc".Substring(start);

    [MustThrow(typeof(ArgumentOutOfRangeException))]
    static int BadSearch() => "abc".IndexOf('a', -1);

    [Throws(typeof(ArgumentOutOfRangeException)), ProveFails("throws System.IndexOutOfRangeException outside")]
    static char WrongIndexType() => "abc"[3];

    [Throws(typeof(DivideByZeroException)), Throws(typeof(OverflowException))]
    static int DivideEither(int x, int y) => x / y;

    [Throws(typeof(DivideByZeroException)), ProveFails("throws System.OverflowException outside")]
    static int MissingOverflow(int x, int y) => x / y;

    [Throws(typeof(DivideByZeroException)), ProveFails("throws System.InvalidOperationException outside")]
    static int LaterFailure(int n)
    {
        int result = 100 / n;
        if (n == 1) throw new InvalidOperationException();
        return result;
    }

    [Throws(typeof(ArgumentOutOfRangeException))]
    static int CheckWithPostcondition(int n)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        if (n < 0) throw new ArgumentOutOfRangeException("n");
        return n;
    }

    [Throws(typeof(ArgumentOutOfRangeException)), Throws(typeof(OverflowException))]
    static int WidenedList(int n) => checked(CheckWithPostcondition(n) + 1);

    [Throws(typeof(InvalidOperationException)), ProveFails("whose contract allows System.ArgumentOutOfRangeException")]
    static int NarrowedList(int n) => CheckWithPostcondition(n);

    [NoThrow, ProveFails("whose contract allows System.ArgumentOutOfRangeException")]
    static int CannotAssumeNoThrow(int n) => CheckWithPostcondition(n);

    [Throws(typeof(ArgumentException)), ProveFails("breaks its Ensures")]
    static int InvalidNormalResult()
    {
        Contract.Ensures(Contract.Result<int>() > 0);
        return 0;
    }

    [Throws(typeof(ArgumentException)), ProveFails("throws System.DivideByZeroException outside")]
    static int BadList(int n)
    {
        Contract.Requires(n >= 0);
        return 1 / n;
    }

    [Throws(typeof(ArgumentException)), ProveFails("relies on the contract of AllowedExceptions::BadList")]
    static int ReliesOnBadList() => BadList(1);

    [Throws(typeof(ArgumentException)), NoThrow, ProveFails("skipped: check [NoThrow] separately")]
    static void NoThrowConflict() { }

    [Throws(typeof(ArgumentException)), MustThrow(typeof(ArgumentException)), ProveFails("skipped: check [Throws] separately")]
    static void MustThrowConflict() => throw new ArgumentException();

    [Throws(typeof(ArgumentException)), Throws(typeof(int)), ProveFails("skipped: [Throws] needs a supported framework exception type")]
    static void InvalidSecondType() { }

    [Throws(typeof(ArgumentException)), ProveFails("calls FailFast")]
    static void AbortIsNotAllowed() => Environment.FailFast("abort");
}

sealed class Count
{
    [Throws(typeof(ArgumentOutOfRangeException))]
    public Count(int n)
    {
        if (n < 0) throw new ArgumentOutOfRangeException("n");
    }
}
