using System.Diagnostics.Contracts;

public static class Library
{
    public static int Score(int n) => n & int.MaxValue;

    // The library's own approval must not carry over to its callers.
    [Trusted, AssumeContract("Library::Score")]
    static int ScoreContract(int n)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return 0;
    }
}
