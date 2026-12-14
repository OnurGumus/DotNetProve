using System.Diagnostics.Contracts;

static class Equivalence
{
    static int Half(int x) => x / 2;
    static long Half(long x) => x; // The overload must match the whole signature.

    [EquivalentTo(nameof(Half))]
    static int Shift(int x) => x >> 1;

    [EquivalentTo(nameof(Half)), NoOverflow]
    static int NonNegative(int x)
    {
        Contract.Requires(x >= 0);
        return x >> 1;
    }

    [EquivalentTo(nameof(Half))]
    static int Rounded(int x) => x < 0 ? (x + 1) >> 1 : x >> 1;

    static bool IsOdd(int x) => x % 2 != 0;
    [EquivalentTo(nameof(IsOdd))]
    static bool LowBit(int x) => (x & 1) != 0;

    static nint Double(nint x) => unchecked(x + x);
    [EquivalentTo(nameof(Double))]
    static nint Twice(nint x) => x << 1;

    static int Restricted(int n)
    {
        Contract.Requires(n != 0);
        Contract.Ensures(Contract.Result<int>() == n);
        return n;
    }

    [EquivalentTo(nameof(Restricted))]
    static int Wider(int n) => n;

    [EquivalentTo(nameof(Restricted))]
    static int Narrower(int n)
    {
        Prove.Assume(n > 0);
        return n;
    }

    static int Assumes(int n) { Prove.Assume(n != 0); return n; }
    [EquivalentTo(nameof(Assumes))]
    static int HiddenInput(int n) => n;

    static int counter;
    static int Writes(int n) { counter = n; return n; }
    [EquivalentTo(nameof(Writes))]
    static int ImpureReference(int n) => n;

    [EquivalentTo(nameof(Half))]
    static int ImpureCandidate(int n) { counter = n; return n / 2; }

    [EquivalentTo(nameof(Half))]
    static int Vacuous(int n) { Prove.Assume(false); return n; }

    [EquivalentTo(nameof(Self))]
    static int Self(int n) => n;
    [EquivalentTo("Missing")]
    static int MissingReference(int n) => n;
    [EquivalentTo(nameof(Half))]
    static uint WrongType(uint n) => n;
    [EquivalentTo(nameof(Half))]
    static double FloatingPoint(double n) => n;

    static int Divide(int n) => 1 / n;
    [EquivalentTo(nameof(Divide))]
    static int Partial(int n) => n == 0 ? 0 : 1 / n;

    static int Weak(int n) { Contract.Requires(true); return n; }
    static int Reference(int n) => Weak(n);

    [EquivalentTo(nameof(Reference))]
    static int SameHelper(int n) => Weak(n);

    [EquivalentTo(nameof(Reference)), ProveFails]
    static int NoConcreteMismatch(int n) => Weak(n);
}
