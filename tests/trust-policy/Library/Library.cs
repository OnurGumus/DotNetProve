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

public static class Remote
{
    public static void Set(int[] a)
    {
        Contract.Requires(a != null && a.Length > 0);
        Contract.Ensures(a[0] == 1);
        a[0] = 1;
    }
    public static void Modify(int[] a) => a[0] = 2;
    public static void Observe([Borrowed] int[] a) { }
    public static void Consume([Owned] int[] items) => throw new System.NotImplementedException();
    public static int Length(int[] items) => throw new System.NotImplementedException();
    public static int Read(int key) => 42;
    public static void Log(int value) => throw new System.NotImplementedException();
    public static int Limit(int n)
    {
        Contract.Requires(n > 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return (int)System.Math.Abs(System.Math.Sin(n));
    }
}
