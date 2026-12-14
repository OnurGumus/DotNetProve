using System.Diagnostics.Contracts;

public static class Stable
{
    public static int Offset;
    static bool enabled;
    public static void Set(bool value) => enabled = value;

    [Deterministic]
    static int AddOffset(int n) => n + Offset;

    [Deterministic]
    static bool Toggle() => enabled;

    // A read can be immaterial. Both reads in one call see the same value.
    static int Read() => Offset;

    [Deterministic]
    static int Cancels(int n) => n + Read() - Read();

    [Deterministic]
    static bool IsNegative(int n) => n < 0;

    [Deterministic]
    static int FixedByContract(int n)
    {
        Contract.Requires(Offset == 1);
        Contract.Ensures(Contract.Result<int>() == n + 1);
        return n + Offset;
    }

    [Deterministic]
    static int FixedByAssumption(int n)
    {
        Prove.Assume(Offset == n);
        return Offset;
    }

    [Deterministic]
    static int OnlyOnZero(int n)
    {
        Contract.Requires(n != 0);
        return n == 0 ? Offset : n;
    }

    [Deterministic]
    static int ChangesState(int n) { Offset = n; return n; }

    [Deterministic]
    static int Vacuous(int n) { Prove.Assume(false); return n; }

    [Deterministic]
    static int LateAssumption(int n)
    {
        Contract.Assert(true);
        Prove.Assume(Offset == 0);
        return n + Offset;
    }

    static int Weak(int n) { Contract.Requires(true); return n; }
    [Deterministic]
    static int ByWeakContract(int n) => Weak(n);

    [Deterministic]
    static double Unsupported(double n) => n;

    [EquivalentTo(nameof(Read)), Deterministic]
    static int Both() => Offset;

    static int Strong(int n)
    {
        Contract.Ensures(Contract.Result<int>() == n);
        return n;
    }

    [Deterministic]
    static int ByStrongContract(int n) => Strong(n);

    [Deterministic]
    static int Branches()
    {
        if (enabled) return 1;
        return 2;
    }
}
