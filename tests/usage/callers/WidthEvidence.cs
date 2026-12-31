using System.Diagnostics.Contracts;

static class WidthEvidence
{
    static int Imported(int value)
    {
        Contract.Assume(value >= 0);
        return value;
    }

    // Both widths use a trusted input. Only the narrow proof has a bound.
    [Prove]
    static unsafe bool LimitedAssumption(int length)
    {
        if (sizeof(nint) == 4) Prove.UpTo(length, 4);
        return Imported(length) >= 0;
    }

    // For length 3 this contract fails on both narrow targets. Only the
    // 32-bit proof excludes that input, leaving a bounded result.
    static unsafe int Limited(int length)
    {
        Contract.Requires(length >= 0);
        Contract.Ensures(Contract.Result<int>() == 0);
        if (sizeof(nint) == 4) Prove.UpTo(length, 2);
        return sizeof(nint) == 8 || length <= 2 ? 0 : 1;
    }

    public static int Forward(int length)
    {
        Contract.Requires(length >= 0);
        return Limited(length);
    }

    // The contract cycle decreases only at 64 bits. Both methods pass
    // the initial contract checks before recursive edges are rechecked.
    public static unsafe int Left(int n)
    {
        Prove.Decreases(n);
        Contract.Requires(n >= 0);
        Contract.Ensures(Contract.Result<int>() == 0);
        return n == 0 ? 0 : Right(sizeof(nint) == 8 ? n - 1 : n);
    }

    static unsafe int Right(int n)
    {
        Prove.Decreases(n);
        Contract.Requires(n >= 0);
        Contract.Ensures(Contract.Result<int>() == 0);
        return n == 0 ? 0 : Left(sizeof(nint) == 8 ? n - 1 : n);
    }
}
