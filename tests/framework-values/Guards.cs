#nullable enable
using System;
using System.Diagnostics.Contracts;

static class Guards
{
    static int Positive(int n)
    {
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(n);
        Contract.Ensures(Contract.Result<int>() > 0);
        return n;
    }

    static uint Below(uint n, uint limit)
    {
        ArgumentOutOfRangeException.ThrowIfGreaterThanOrEqual(n, limit);
        Contract.Ensures(Contract.Result<uint>() < limit);
        return n;
    }

    static long Between(long n)
    {
        ArgumentOutOfRangeException.ThrowIfLessThanOrEqual(n, -5L);
        ArgumentOutOfRangeException.ThrowIfGreaterThan(n, 8L);
        Contract.Ensures(Contract.Result<long>() > -5 && Contract.Result<long>() <= 8);
        return n;
    }

    static int Same(int n, int expected)
    {
        ArgumentOutOfRangeException.ThrowIfNotEqual(n, expected);
        ArgumentOutOfRangeException.ThrowIfEqual(n, 5);
        Contract.Ensures(Contract.Result<int>() == expected && expected != 5);
        return n;
    }

    static string NonBlank(string? value)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(value);
        Contract.Ensures(Contract.Result<string>().Length > 0);
        return value;
    }

    static int Direct(int n)
    {
        if (n < 3) throw new ArgumentOutOfRangeException(nameof(n));
        Contract.Ensures(Contract.Result<int>() >= 3);
        return n;
    }

    [ProveFails("ThrowIfNegativeOrZero")] static int BadPositive() => Positive(0);
    [ProveFails("ThrowIfGreaterThanOrEqual")] static uint TooBig() => Below(uint.MaxValue, 1);
    [ProveFails("ThrowIfLessThanOrEqual")] static long Min() => Between(-5);
    [ProveFails("ThrowIfGreaterThan")] static long Max() => Between(9);
    [ProveFails("ThrowIfNotEqual")] static int Different() => Same(1, 2);
    [ProveFails("ThrowIfEqual")] static int Forbidden() => Same(5, 5);
    [ProveFails("ThrowIfNullOrWhiteSpace")] static string Blank() => NonBlank(" \t");
    [ProveFails("throws")] static int BadThrow() => Direct(2);
    [ProveFails("throws in System.ArgumentOutOfRangeException::ThrowIfLessThan")]
    static void Computed(int n) => ArgumentOutOfRangeException.ThrowIfLessThan(n - 1, 3);
    [ProveFails("throws in System.ArgumentOutOfRangeException::ThrowIfLessThan")]
    static int ComputedWithPost(int n)
    {
        ArgumentOutOfRangeException.ThrowIfLessThan(n - 1, 3);
        Contract.Ensures(Contract.Result<int>() == n);
        return n;
    }

    [ProveFails("skipped: a contract block with a throw")]
    static int ComputedThrow(int n)
    {
        if (n - 1 < 3) throw new ArgumentOutOfRangeException(nameof(n));
        Contract.Ensures(Contract.Result<int>() >= 3);
        return n;
    }
}

sealed class CustomValue : IComparable<CustomValue>
{
    public int CompareTo(CustomValue? value) => 0;

    [ProveFails("skipped: a contract block with a statement that calls")]
    static int Custom(CustomValue n, CustomValue other)
    {
        ArgumentOutOfRangeException.ThrowIfLessThan(n, other);
        Contract.Ensures(Contract.Result<int>() == 0);
        return 0;
    }
}
