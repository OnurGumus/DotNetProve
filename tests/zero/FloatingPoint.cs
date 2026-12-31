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
    static bool MovedTile(float x, float fx, float fy, float ms, int keys)
    {
        if (!(x >= 0f && x <= 13f && fx >= -1f && fx <= 1f &&
              fy >= -1f && fy <= 1f && ms >= 0f && ms <= 50f))
            return true;

        float turn = (((keys >> 2) & 1) - (keys & 1)) * ms * 0.0025f;
        float walk = (((keys >> 1) & 1) - ((keys >> 3) & 1)) * ms * 0.003f;
        float dx = fx - fy * turn, dy = fy + fx * turn;
        float scale = 1.5f - 0.5f * (dx * dx + dy * dy);
        int tile = (int)(x + dx * scale * walk - 0.25f);
        return tile >= -16 && tile <= 16;
    }

    struct Axis
    {
        public float X, Direction;
        public Axis(float x, float direction) { X = x; Direction = direction; }
    }

    // Reload fields in a helper, convert each key before subtraction and
    // join the computed and original coordinates before the cast.
    static float Step(Axis a, float ms, int keys)
    {
        float walk = ((float)(keys & 1) - (float)((keys >> 1) & 1)) * ms * 0.003f;
        float dx = a.Direction;
        return a.X + dx * (1.5f - 0.5f * dx * dx) * walk;
    }

    [Prove]
    static bool ChosenTile(Axis a, float ms, int keys)
    {
        if (!(a.X >= 0f && a.X <= 13f && a.Direction >= -1f && a.Direction <= 1f &&
              ms >= 0f && ms <= 50f)) return true;
        float proposal = Step(a, ms, keys);
        float x = (int)proposal > 0 ? proposal : a.X;
        return (int)(x + 0.25f) >= 0;
    }

    // Independent intervals lose the cancellation. The exact check
    // must still get a chance to prove the cast.
    [Prove]
    static bool CancellingDifference(float x) =>
        !(x >= -1f && x <= 1f) || (int)((x - x) * 3e9f) == 0;

    [ProveFails("returns false")]
    static bool WrongProduct(float x) => x != -2f || (int)(x * 3f) >= -5;

    [ProveFails("skipped: unchecked floating-point conversion outside the integer range is target-dependent")]
    static bool OverflowBeforeZero(float x) => x != 3.4e38f || (int)((x * 2f) * 0f) == 0;

    [ProveFails("skipped: unchecked floating-point conversion outside the integer range is target-dependent")]
    static bool UnorderedOffset(float x) => x < 0f || x > 13f || (int)(x + 0.25f) >= 0;

    // Adding half an ulp rounds up to 2^31, outside Int32.
    [ProveFails("skipped: unchecked floating-point conversion outside the integer range is target-dependent")]
    static bool RoundedUpperEdge(float x) => x != 2147483520f || (int)(x + 64f) > 0;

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
