using System;
using System.Diagnostics.Contracts;

static class Catches
{
    [Throws(typeof(OverflowException))]
    static int Partial(int x, int y)
    {
        try { return x / y; }
        catch (DivideByZeroException) { return 0; }
    }

    [NoThrow, ProveFails("divides MinValue by -1")]
    static int Uncaught(int x, int y) => Partial(x, y);

    [NoThrow]
    static int Both(int x, int y)
    {
        try { return x / y; }
        catch (DivideByZeroException) { return 1; }
        catch (OverflowException) { return 2; }
    }

    [Prove]
    static bool RightHandler() => Both(12, 0) == 1 && Both(int.MinValue, -1) == 2 && Both(12, 3) == 4;

    [NoThrow]
    static int Arithmetic(int x, int y)
    {
        try { return x / y; }
        catch (ArithmeticException) { return 0; }
    }

    [NoThrow]
    static int Any(int x, int y)
    {
        try { return x / y; }
        catch { return 0; }
    }

    [NoThrow]
    static int Guard(string value)
    {
        try
        {
            ArgumentException.ThrowIfNullOrEmpty(value);
            return value[0];
        }
        catch (ArgumentException) { return -1; }
    }

    [Prove]
    static bool GuardResult() => Guard(null) == -1 && Guard("") == -1 && Guard("x") == 'x';

    static void Validate(string name) => ArgumentException.ThrowIfNullOrEmpty(name);

    [NoThrow]
    static void InlineGuard(string name)
    {
        try { Validate(name); }
        catch (ArgumentException) { }
    }

    [NoThrow, ProveFails("skipped: use of a caught exception object")]
    static string Message(int y)
    {
        try { _ = 1 / y; return ""; }
        catch (Exception e) { return e.Message; }
    }

    [MustThrow(typeof(InvalidOperationException))]
    static int Translate()
    {
        try { throw new ArgumentNullException(); }
        catch (ArgumentException) { throw new InvalidOperationException(); }
    }

    [MustThrow(typeof(ArgumentNullException))]
    static int RethrowExact()
    {
        try { throw new ArgumentNullException(); }
        catch (ArgumentException) { throw; }
    }

    [Throws(typeof(ArgumentException)), ProveFails("throws System.InvalidOperationException outside")]
    static int HandlerEscapes() => Translate();

    [NoThrow]
    static int Nested(int x, int y)
    {
        try
        {
            try { return x / y; }
            catch (DivideByZeroException) { throw; }
        }
        catch (ArithmeticException) { return 5; }
    }

    [MustThrow(typeof(ArgumentException))]
    static void RestoreOuter()
    {
        try { throw new ArgumentException(); }
        catch (Exception)
        {
            try { throw new InvalidOperationException(); }
            catch (InvalidOperationException) { }
            throw;
        }
    }

    static void Mutate(int[] a, int value)
    {
        a[0] = value;
        throw new ArgumentException();
    }

    [Prove]
    static bool Mutated(int n)
    {
        var values = new int[1];
        try { Mutate(values, n); return false; }
        catch (ArgumentException) { return values[0] == n; }
    }

    [Prove, ProveFails("returns false")]
    static bool WrongFallback(int y)
    {
        try { return 1 / y == 1 / y; }
        catch (DivideByZeroException) { return false; }
    }

    [NoThrow, ProveFails("breaks its Ensures")]
    static int BadPostcondition(int y)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        try { return 0 / y; }
        catch (DivideByZeroException) { return -1; }
    }

    [NoThrow, ProveFails("skipped: try blocks")]
    static int Filtered(int x, int y)
    {
        try { return x / y; }
        catch (Exception) when (x > 0) { return 0; }
    }

    [NoThrow, ProveFails("skipped: try blocks")]
    static void Finally(int n)
    {
        try { _ = 1 / n; }
        finally { _ = 1 / n; }
    }
}
