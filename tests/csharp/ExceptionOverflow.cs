using System;

static class ExceptionOverflow
{
    [Throws(typeof(OverflowException))]
    static int AllowedOverflow(int n) => checked(n + 1);

    [MustThrow(typeof(OverflowException))]
    static int RequiredOverflow(int n)
    {
        Prove.Assume(n == int.MaxValue);
        return checked(n + 1);
    }

    [NoOverflow, Throws(typeof(OverflowException)), ProveFails("overflows (checked arithmetic)")]
    static int AllowedCheckedNext(int n) => checked(n + 1);

    [NoOverflow, MustThrow(typeof(OverflowException)), ProveFails("overflows (checked conversion)")]
    static byte Narrow(int n)
    {
        Prove.Assume(n == 256);
        return checked((byte)n);
    }

    [NoOverflow, ProveFails("overflows (checked arithmetic)")]
    static int Handled(int n)
    {
        try { return checked(n + 1); }
        catch (OverflowException) { return 0; }
    }

    [NoOverflow, Throws(typeof(OverflowException)), ProveFails("divides MinValue by -1")]
    static int DivideMin(int n) => n / -1;

    [NoOverflow, ProveFails("overflows (checked conversion)")]
    static byte HandledConversion(int n)
    {
        Prove.Assume(n == 256);
        try { return checked((byte)n); }
        catch (OverflowException) { return 0; }
    }

    [NoOverflow, MustThrow(typeof(OverflowException))]
    static void ExplicitOverflow() => throw new OverflowException();
}
