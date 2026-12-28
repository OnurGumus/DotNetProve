using System.Diagnostics.Contracts;

public static class Rules
{
    public static int Cap(int n)
    {
        Contract.Ensures(Contract.Result<int>() <= 100 || Contract.Result<int>() <= n);
        return n > 100 ? 100 : n;
    }

    static bool AtLeast(uint n, uint value) => value >= 10 || value >= n;

    public static uint Floor(uint n)
    {
        Contract.Ensures(AtLeast(n, Contract.Result<uint>()));
        return n < 10 ? 10 : n;
    }

    public static int Both(int n)
    {
        Contract.Ensures(Contract.Result<int>() <= n);
        Contract.Ensures(Contract.Result<int>() >= n);
        return n;
    }
}
