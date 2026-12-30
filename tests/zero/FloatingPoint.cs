using System.Diagnostics.Contracts;

static class ZeroCasts
{
    [Prove]
    static bool Tile(float x)
    {
        if (x >= 1f && x < 12f) return (int)x >= 1 && (int)x <= 11;
        return true;
    }

    [Prove]
    static bool CapturedTile(float x) => !(x >= 1f && x < 12f) ||
        Contract.ForAll(0, 1, i => (int)x >= 1 && (int)x < 12);

    [Prove]
    static bool FirstTile(float[] a) => a == null || a.Length == 0 ||
        !Contract.ForAll(0, a.Length, i => a[i] >= 1f && a[i] < 12f) ||
        (int)a[0] >= 1 && (int)a[0] < 12;

    [ProveFails("skipped: unchecked floating-point conversion outside the integer range is target-dependent")]
    static bool UnboundedPredicate(float x) => Contract.ForAll(0, 1, i => (int)x >= 1);

    // Check representability after truncating toward zero.
    [Prove]
    static bool LowerEdge(double x) =>
        !(x > -2147483649.0 && x <= -2147483648.0) || (int)x == -2147483648;

    [Prove]
    static bool UnsignedFraction(float x) => !(x > -1f && x < 1f) || (uint)x == 0;

    [ProveFails("returns false")]
    static bool WrongTile(float x) => x != 11.5f || (int)x < 11;

    [ProveFails("skipped: unchecked floating-point conversion outside the integer range is target-dependent")]
    static bool UpperEdge(float x) => x != 2147483648f || (int)x == 2147483647;

    // Neither ordered comparison rejects NaN.
    [ProveFails("skipped: unchecked floating-point conversion outside the integer range is target-dependent")]
    static bool MissingNaNGuard(float x) => x < 1f || x >= 12f || (int)x >= 1;
}

namespace System.Diagnostics.Contracts
{
    public static class Contract
    {
        public static bool ForAll(int from, int to, System.Predicate<int> predicate) => false;
    }
}
