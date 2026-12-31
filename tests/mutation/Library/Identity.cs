using System.Diagnostics.Contracts;

public static class Identity
{
    public static int Value(int n)
    {
        Contract.Ensures(Contract.Result<int>() == n);
        return Inner(n);
    }

    static int Inner(int n)
    {
        Contract.Ensures(Contract.Result<int>() == n);
        return n;
    }
}
