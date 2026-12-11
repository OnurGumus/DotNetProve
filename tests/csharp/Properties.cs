// Property getters behind a contract, and calls into the real CoreLib.

using System;
using System.Diagnostics.Contracts;
using System.Numerics;

public sealed class Box
{
    public int V { get; }
    public Box(int v) { V = v; }
}

public static class Properties
{
    public static int Get(Box b)
    {
        Contract.Requires(b != null);
        Contract.Ensures(Contract.Result<int>() == b.V);
        return b.V;
    }

    [Prove] static bool NewBox(int v) => Get(new Box(v)) == v;

    [Prove] static bool InputBox(Box b) { Prove.Assume(b != null); return Get(b) == b.V; }

    [ProveFails("of null")] static bool NullBox(Box b) => b.V == b.V;

    [Prove] static bool ClampInRange(int x) => Math.Clamp(x, 3, 5) is >= 3 and <= 5;

    [Prove] static bool PopCountAtMost32(uint x) => BitOperations.PopCount(x) <= 32;

    [Prove] static bool RotateBack(uint x, int n) => BitOperations.RotateRight(BitOperations.RotateLeft(x, n), n) == x;

    [ProveFails("divides|returns false")] static bool Ratio(int a, int b) => a / b <= a;
}
