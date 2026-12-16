using System.Diagnostics.Contracts;

// The caller proofs can rely on Leaf only at the width where it keeps its
// promise. Inline has no annotation and supplies no independent verdict.
static class CallChain
{
    static unsafe int Leaf(int value)
    {
        Contract.Requires(value >= 0);
        Contract.Ensures(Contract.Result<int>() > 0);
        return value == 0 && sizeof(nint) == 8 ? 1 : value;
    }

    static int Inline(int value) => Leaf(value);

    static int Bridge(int value)
    {
        Contract.Requires(value >= 0);
        Contract.Ensures(Contract.Result<int>() > 0);
        return Inline(value);
    }

    [Prove] public static bool Root(int value) => value < 0 || Bridge(value) > 0;
    [Prove] public static bool BadArgument() => Inline(-1) > 0;
}
