using System.Diagnostics.Contracts;

public static class Identity
{
    public static int Value(int n)
    {
        Contract.Ensures(Contract.Result<int>() == n);
        return n;
    }
}
