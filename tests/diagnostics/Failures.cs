// Specs that fail in each way the report places at a source line, for
// --report msbuild: an invariant (at the return, and before a call at the
// call), an Ensures, a Requires at a call site, a
// return, a skip.

using System;
using System.Diagnostics.Contracts;

public sealed class Counter
{
    public int Count { get; private set; }

    [ContractInvariantMethod]
    void ObjectInvariant()
    {
        Contract.Invariant(Count >= 0);
    }

    public void Add(int n)
    {
        Contract.Requires(n > 0);
        Count += n;
    }

    public void Sub(int n)
    {
        Contract.Requires(n > 0);
        Count -= n;
    }

    // Breaks the invariant, then calls a method that relies on it: reported
    // at the call.
    public void Restart(int n)
    {
        Contract.Requires(n > 0);
        Count = -1;
        Add(n);
    }
}

public static class D
{
    public static int Half(int x)
    {
        Contract.Requires(x >= 0);
        Contract.Ensures(Contract.Result<int>() * 2 == x);
        return x / 2;
    }

    [Prove]
    static bool CallsBadly(int x) => Half(x - 1) >= 0;

    [Prove]
    static bool Wrong(int a)
    {
        int b = a + 1;
        return b > a;
    }

    [Prove]
    static bool Reflexive(double d) => d == d;

    [Prove]
    static bool Skipped(decimal d) => decimal.GetBits(d)[0] == 0;

    [NoAlloc]
    static int Allocating(int n) => n == 7 ? MakeBuffer().Length : n;

    static int[] MakeBuffer() => new int[1];
}

public sealed class Snapshot
{
    public int Value;

    [Pure]
    public Snapshot(Snapshot source)
    {
        Contract.Requires(source != null);
        Value = ++source.Value;
    }
}

[Pure]
static class BadDefaults
{
    static BadDefaults() => Shared.Value = 23;
}

static class Shared
{
    public static int Value;
}

static class PricingOverflow
{
    [NoOverflow]
    static int Total(int price, int quantity)
    {
        Contract.Requires(price == 46341 && quantity == 46341);
        return price * quantity;
    }
}

readonly struct Incremented
{
    public readonly int Value;

    [NoOverflow]
    public Incremented(int n) => Value = n + 1;
}
