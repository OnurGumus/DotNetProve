#nullable enable
using System.Diagnostics.Contracts;

namespace Other;

public sealed record Label(string Text);
public sealed record BrokenLabel(string Text)
{
    public BrokenLabel() : this((string)null!) { }
}

public static class Example
{
    public static int Length(Label label)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return label.Text.Length;
    }

    public static int Length(BrokenLabel label)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return label.Text.Length;
    }

    public static int Get(int n)
    {
        Contract.Ensures(Contract.Result<int>() == n);
        return n;
    }

    public static int Positive(int n)
    {
        Contract.Requires(n > 0);
        return n;
    }

#if !MISSING_LONG
    public static long Get(long n)
    {
        Contract.Ensures(Contract.Result<long>() == n);
        return n;
    }
#endif
}
