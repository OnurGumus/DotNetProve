using System;
using System.Diagnostics.Contracts;

static class Contracts
{
    static int Weak(int x)
    {
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 10);
        return Math.Clamp(x, 0, 10);
    }

    static int Bounded(int n)
    {
        Contract.Requires(n > 0);
        Contract.Ensures(Contract.Result<int>() > 0);
        return n;
    }

    // The retry sees only a base case. A second contracted method or
    // an uncontracted helper on the other path still closes a cycle.
    static int Even(int n)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return n <= 0 ? 1 : Odd(n - 1);
    }
    static int Odd(int n)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return n <= 0 ? 0 : Even(n - 1);
    }
    static int Indirect(int n)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return n <= 0 ? 1 : Helper(n - 1);
    }
    static int Helper(int n) => Indirect(n);

    [Prove] static bool MutualBase() => Even(0) == 1;
    [Prove] static bool HelperBase() => Indirect(0) == 1;
    [Prove] static bool WeakKeeps(int x) => x < 0 || x > 10 || Weak(x) == x;
    [Prove] static bool Wrong(int x) => Weak(x) == x;
    [Prove] static bool BadCall() => Bounded(0) == 0;
    [Prove] static bool ValidCall(int x) => x <= 0 || Bounded(x) == x;
    [Prove] static bool Dispatch() => new Provider().Read(3) == 3;
}

class Provider
{
    public virtual int Read(int x)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return Math.Max(0, x);
    }
}

static class External
{
    public static int Transform(int x) => x;
}

static class Trust
{
    [AssumeContract("External::Transform")]
    static int Identity(int x)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return 0;
    }

    [Prove] static bool UnknownBody() => External.Transform(3) == 0;
}

sealed class Reservoir
{
    int level;
    [ContractInvariantMethod] void Invariant() => Contract.Invariant(level >= 0);
    static void Accept(Reservoir r) { Contract.Requires(r != null); }

    public void PassBroken()
    {
        level = -1;
        Accept(this);
        level = 0;
    }
}
