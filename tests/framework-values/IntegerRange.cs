using System;
using System.Diagnostics.Contracts;

static class IntegerRange
{
    static int Minimum(int n)
    {
        ArgumentOutOfRangeException.ThrowIfLessThan(n, 3);
        Contract.Ensures(Contract.Result<int>() >= 3);
        return n;
    }

    [ProveFails("ThrowIfLessThan")] static int Violation() => Minimum(1);
}
