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

    [NoThrow, ProveFails("divides by zero")]
    static void Finally(int n)
    {
        try { _ = 1 / n; }
        finally { _ = 1 / n; }
    }

    static int NestedCleanup(int[] a, int divisor)
    {
        try
        {
            try { a[0] = 2; return 1 / divisor; }
            finally { a[0] += 3; }
        }
        finally { a[0] *= 7; }
    }

    [Prove]
    static bool CleanupBeforeReturn()
    {
        var a = new int[1];
        return NestedCleanup(a, 1) == 1 && a[0] == 35;
    }

    [Prove]
    static bool CleanupBeforeCatch()
    {
        var a = new int[1];
        try { NestedCleanup(a, 0); return false; }
        catch (DivideByZeroException) { return a[0] == 35; }
    }

    [Prove, ProveFails("returns false")]
    static bool CannotSkipCleanup()
    {
        var a = new int[1];
        try { NestedCleanup(a, 0); return false; }
        catch (DivideByZeroException) { return a[0] == 2; }
    }

    [MustThrow(typeof(InvalidOperationException))]
    static void ReplacementException()
    {
        try { throw new ArgumentException(); }
        finally { throw new InvalidOperationException(); }
    }

    [Prove]
    static bool LeaveOneRegion(bool early)
    {
        int n = 0;
        try
        {
            try
            {
                try { if (early) return true; }
                finally { n++; }
                n *= 3;
            }
            finally { n += 4; }
        }
        catch (Exception) { return false; }
        return n == 7;
    }

    [Prove]
    static bool DifferentExits(int divisor)
    {
        var a = new int[1];
        try { return NestedCleanup(a, divisor) == 1 / divisor && a[0] == 35; }
        catch (DivideByZeroException) { return divisor == 0 && a[0] == 35; }
    }

    [NoThrow, ProveFails("throws System.DivideByZeroException")]
    static void TryDuringCleanup(int n)
    {
        try { _ = 1 / n; }
        finally
        {
            try { _ = 2 / n; }
            catch (DivideByZeroException) { }
        }
    }

    static int CleanupStack(int[] a, bool fail, bool replace)
    {
        try
        {
            if (fail) throw new ArgumentException();
            return 17;
        }
        finally
        {
            try
            {
                try { a[0] = 1; }
                finally
                {
                    a[0] += 2;
                    if (replace) throw new InvalidOperationException();
                    throw new DivideByZeroException();
                }
            }
            catch (DivideByZeroException) { a[0] *= 5; }
            a[0]++;
        }
    }

    [Prove]
    static bool CleanupKeepsOrReplacesExit(bool fail, bool replace)
    {
        int[] a = new int[1];
        try { return CleanupStack(a, fail, replace) == 17 && !fail && !replace && a[0] == 16; }
        catch (ArgumentException) { return fail && !replace && a[0] == 16; }
        catch (InvalidOperationException) { return replace && a[0] == 3; }
    }

    [Prove, ProveFails("returns false")]
    static bool CleanupCanReplaceReturn()
    {
        try { return CleanupStack(new int[1], false, true) == 17; }
        catch (InvalidOperationException) { return false; }
    }

    [MustThrow(typeof(ArgumentException))]
    static void ResumeExceptionAfterInnerFinally()
    {
        int n = 0;
        try { throw new ArgumentException(); }
        finally
        {
            try { n++; }
            finally { n += 2; }
            if (n != 3) throw new InvalidOperationException();
        }
    }

    [Prove]
    static bool CatchOutsideCleanup()
    {
        int n = 0;
        try
        {
            try { return false; }
            finally
            {
                try { n++; }
                finally { throw new InvalidOperationException(); }
            }
        }
        catch (InvalidOperationException) { n++; }
        return n == 2;
    }
}

#nullable enable

public sealed class ProtectedBalance
{
    public int Value;

    [ContractInvariantMethod]
    void Valid() => Contract.Invariant(Value >= 0);

    [NoThrow]
    public int ResetBalance()
    {
        Contract.Ensures(Contract.Result<int>() == Value);
        Value = 0;
        return Value;
    }

    [NoThrow]
    public static int ReadArgument(ProtectedBalance balance)
    {
        Contract.Ensures(Contract.Result<int>() == balance.Value);
        return balance.Value;
    }

    [Prove]
    public static bool ProtectedReceiver(ProtectedBalance balance)
    {
        try { return balance.ResetBalance() >= 0; }
        catch (Exception) { return false; }
    }

    [Prove]
    public static bool ProtectedArgument(ProtectedBalance balance)
    {
        try { return ReadArgument(balance) >= 0; }
        catch (Exception) { return false; }
    }

    [Prove, ProveFails("breaks the invariant of ProtectedBalance before calling")]
    public static bool InvalidReceiver(ProtectedBalance balance)
    {
        balance.Value = -1;
        try { _ = balance.ResetBalance(); }
        catch (Exception) { }
        balance.Value = 0;
        return true;
    }

    [Prove, ProveFails("breaks the invariant of ProtectedBalance before passing")]
    public static bool InvalidArgument(ProtectedBalance balance)
    {
        balance.Value = -1;
        try { _ = ReadArgument(balance); }
        catch (Exception) { }
        balance.Value = 0;
        return true;
    }

    // Only the invariant is outside the catch. A later division still
    // transfers control to the caller's handler when the divisor is zero.
    [Prove]
    public static bool CatchAfterInvariant(ProtectedBalance balance, int n)
    {
        try
        {
            int value = balance.ResetBalance();
            return value / n >= 0 || n < 0;
        }
        catch (DivideByZeroException) { return n == 0; }
    }

    [Prove, ProveFails("returns false")]
    public static bool WrongCatchAfterInvariant(ProtectedBalance balance)
    {
        try
        {
            _ = balance.ResetBalance();
            throw new DivideByZeroException();
        }
        catch (DivideByZeroException) { return false; }
    }
}
