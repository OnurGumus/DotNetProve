using System;
using System.Diagnostics.Contracts;

public static class Infer
{
    [NoOverflow]
    static int Next(int n) => n + 1;

    [NoOverflow]
    static int Twice(int n) => n * 2;

    static int Divide(int n) => 100 / n;
    static int Quotient(int n, int d) => n / d;
    static int At(int[] a, int i) => a[i];
    static int First(int[] a) => a[0];
    static int Magnitude(int n) => Math.Abs(n);
    static int Bigger(int x, int y) => x < y ? y : x;
    static int Clamp(int n) => n < 0 ? 0 : n > 100 ? 100 : n;
    static int Fixed() => 42;
    static bool IsPositive(int n) => n > 0;
    static int CheckedAdd(int x, int y) => checked(x + y);
    static int AlreadySafe(int n)
    {
        Contract.Requires(n < int.MaxValue);
        return n + 1;
    }
    static int ExistingPromise(int n)
    {
        Contract.Ensures(Contract.Result<int>() > n);
        return n + 1;
    }
    static long Abs64(long n) => Math.Abs(n);
    static int Impossible(int n)
    {
        Contract.Requires(n == 0);
        return 100 / n;
    }
    static int NoInputs(int n)
    {
        Contract.Requires(n < 0);
        Contract.Requires(n > 0);
        return n;
    }
    static int Keyword(int @class) => 100 / @class;
}
