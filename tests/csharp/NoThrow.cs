using System;
using System.Diagnostics.Contracts;

static class ExceptionChecks
{
    // A normal false result is allowed. Only [Prove] checks the result.
    [NoThrow]
    static bool IsZero(int n) => n == 0;

    [NoThrow, Prove, ProveFails("returns false")]
    static bool AlsoCheckResult(int n) => n != 0;

    [NoThrow, ProveFails("throws")]
    static bool RejectZero(int n) => n == 0 ? throw new ArgumentException() : false;

    [NoThrow]
    static int Divide(int x, int y)
    {
        Contract.Requires(y != 0);
        Contract.Requires(x != int.MinValue || y != -1);
        return x / y;
    }

    [NoThrow, ProveFails("divides by zero | divides MinValue by -1")]
    static int UnsafeDivide(int x, int y) => x / y;

    [NoThrow]
    static int Half(int x) => Divide(x, 2);

    [NoThrow, ProveFails("breaks the Requires")]
    static int InvalidCall() => Divide(1, 0);

    [NoThrow, NoAlloc, Pure]
    static int Wrap(int n) => unchecked(n + 1);

    [NoThrow, ProveFails("overflows (checked arithmetic)")]
    static int CheckedNext(int n) => checked(n + 1);

    static int First(int[] xs) => xs[0];

    [NoThrow]
    static int FirstOrZero(int[] xs) => xs == null || xs.Length == 0 ? 0 : First(xs);

    [NoThrow, ProveFails("out of range | reads outside its memory")]
    static int EmptyArray() => First(new int[0]);

    [NoThrow]
    static int EntryGuard(int n)
    {
        ArgumentOutOfRangeException.ThrowIfZero(n);
        return 1 / n;
    }

    static int ByContract(int n)
    {
        Contract.Requires(n > 0);
        return n;
    }

    static int ViaHelper(int n) => ByContract(n);

    [NoThrow, ProveFails("whose contract doesn't say [NoThrow]")]
    static int MissingPromise() => ViaHelper(1);

    [NoThrow, ProveFails("divides by zero")]
    static int BrokenPromise(int n)
    {
        Contract.Requires(n >= 0);
        return 1 / n;
    }

    [NoThrow, ProveFails("relies on the contract of ExceptionChecks::BrokenPromise")]
    static int CallsBrokenPromise() => BrokenPromise(1);

    [NoThrow]
    static int Caught(int n)
    {
        try { return 1 / n; }
        catch (DivideByZeroException) { return 0; }
    }
}

sealed class CheckedConstructor
{
    [NoThrow, ProveFails("throws")]
    public CheckedConstructor(int n)
    {
        if (n == 0) throw new ArgumentException();
    }
}
