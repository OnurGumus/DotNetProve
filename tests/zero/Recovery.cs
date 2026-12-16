using System;

static class Recovery
{
    static void Reject() => throw new ArgumentNullException();

    [Prove]
    static bool Success() => Catch.Run(static () => { }) == null;

    [Prove]
    static bool Rejects() => Catch.Run(Reject) is ArgumentNullException;

    [Prove]
    static bool Capture(int n)
    {
        var error = Catch.Run(() => { if (n < 0) throw new ArgumentException(); });
        return (error != null) == (n < 0);
    }

    [ProveFails("returns false")]
    static bool Wrong(int n) => Catch.Run(() => { if (n == 19) throw new ArgumentException(); }) == null;

    [Prove]
    static bool Divide(int divisor)
    {
        var error = Catch.Run(() => 100 / divisor, out int result);
        return divisor == 0 ? error is DivideByZeroException && result == 0
                            : error == null && result == 100 / divisor;
    }

    [Prove]
    static bool Change(int n)
    {
        var error = Catch.Run(ref n, static (ref int i) => { i = 42; throw new ArgumentException(); });
        return error is ArgumentException && n == 42;
    }

    [Prove]
    static bool Nested()
    {
        var error = Catch.Run(static () =>
        {
            var inner = Catch.Run(Reject);
            if (inner != null) throw inner;
        });
        return error is ArgumentException;
    }
}

sealed class NoThrowAttribute : Attribute { }

sealed class ThrowsAttribute : Attribute
{
    public ThrowsAttribute(Type type) { }
}
sealed class MustThrowAttribute : Attribute
{
    public MustThrowAttribute(Type type) { }
}

static class RecoveryContracts
{
    [NoThrow]
    static void Safe(int n) => Catch.Run(() => { if (n > 0) throw new ArgumentException(); });

    [NoThrow, ProveFails("throws System.ArgumentNullException")]
    static void PassOn()
    {
        var error = Catch.Run(static () => throw new ArgumentNullException());
        if (error != null) throw error;
    }

    [Throws(typeof(ArgumentException))]
    static void ConditionalRethrow(int n)
    {
        var error = Catch.Run(() => { if (n == 19) throw new ArgumentException(); });
        if (error != null) throw error;
    }

    [MustThrow(typeof(ArgumentNullException))]
    static void AlwaysRethrow()
    {
        var error = Catch.Run(static () => throw new ArgumentNullException());
        if (error != null) throw error;
    }
}
