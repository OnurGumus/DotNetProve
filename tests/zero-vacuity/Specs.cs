using System;
using System.Threading.Tasks;
using System.Diagnostics.Contracts;

sealed class ProveAttribute : Attribute { }
static class Prove { public static void Assume(bool condition) { } }
namespace System.Diagnostics.Contracts
{
    public static class Contract { public static void Assert(bool condition) { } }
}

static class AsyncCoverage
{
    [Prove]
    static async Task<bool> Impossible()
    {
        Prove.Assume(false);
        await Task.Yield();
        return false;
    }

    [Prove]
    static async Task<bool> Contradictory(int n)
    {
        Prove.Assume(n > 0);
        Prove.Assume(n <= 0);
        await Task.Yield();
        return false;
    }

    [Prove]
    static async Task<bool> Reachable(int n)
    {
        Prove.Assume(n > 0);
        await Task.Yield();
        Contract.Assert(n != 0);
        if (n < 0) Contract.Assert(false);
        return n > 0;
    }

    [Prove]
    static async Task<bool> Callback(int n)
    {
        var error = await Catch.RunAsync(() =>
        {
            if (n < 0) throw new ArgumentException();
            Prove.Assume(n >= 0);
            if (n < 0) Contract.Assert(false);
            return Task.CompletedTask;
        });
        return (error != null) == (n < 0);
    }
}
