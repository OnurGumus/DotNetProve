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

public static class Independent
{
    [Deterministic, Pure]
    public static int Constant(double value)
    {
        Contract.Ensures(Contract.Result<int>() == 42);
        return 42;
    }

    [Prove]
    public static bool Caller(double value) => Constant(value) == 42;

    [Deterministic, Pure]
    public static int Broken(double value)
    {
        Contract.Ensures(Contract.Result<int>() == 42);
        return 41;
    }

    [Prove]
    public static bool Blocked(double value) => Broken(value) == 42;

    [Deterministic, Pure]
    public static int Transitive(double value)
    {
        Contract.Ensures(Contract.Result<int>() == 42);
        return Broken(value);
    }

    [Prove]
    public static bool StillBlocked(double value) => Transitive(value) == 42;
}

public static class Conditional
{
    [Deterministic]
    public static int Nonnegative(double value, int score)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Assume(score >= 0);
        return score;
    }

    [Prove]
    public static bool ViaAssumption(double value, int score) => Nonnegative(value, score) >= 0;

    static int Weak(int n) { Contract.Requires(true); return n; }

    [Deterministic]
    public static int WeakComparison(int n)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return Weak(n) & 1;
    }

    [Prove]
    public static bool ViaWeakComparison(int n) => WeakComparison(n) >= 0;
}

public static class Unresolved
{
    [Deterministic]
    public static int BothSkipped(int n)
    {
        Contract.Requires(n >= 0);
        return System.Console.Read();
    }
}

public static class Sources
{
    [Deterministic, ProveFails("different results for the same arguments")]
    public static long LocalTicks() => System.DateTime.Now.Ticks;

    [Deterministic]
    public static bool ValidTicks() => System.DateTime.UtcNow.Ticks >= 0;

    [Deterministic, ProveFails("different results for the same arguments")]
    public static long Uptime() => System.Environment.TickCount64;

    [Deterministic]
    public static bool NonnegativeUptime() => System.Environment.TickCount64 >= 0;

    [Deterministic, ProveFails("different results for the same arguments")]
    public static bool SignedTickCount() => System.Environment.TickCount >= 0;

    [Deterministic, ProveFails("advances Random.Shared state|different results for the same arguments")]
    public static int Draw() => System.Random.Shared.Next();

    [Deterministic, ProveFails("advances Random.Shared state")]
    public static int NoChoice() => System.Random.Shared.Next(1) + System.Random.Shared.Next(0);

    [Deterministic, ProveFails("advances Random.Shared state")]
    public static int SameBounds(int n) => System.Random.Shared.Next(n, n);

    [Deterministic, ProveFails("advances Random.Shared state|different results for the same arguments")]
    public static int SignedDraw() => System.Random.Shared.Next(-2, 0);

    [Deterministic, ProveFails("different results for the same arguments")]
    public static System.Guid NewId() => System.Guid.NewGuid();

    [Deterministic, ProveFails("Random.Shared.Next has an invalid range")]
    public static int InvalidBounds() => System.Random.Shared.Next(2, 1);

    [Deterministic]
    public static int CaughtInvalidBounds()
    {
        try { return System.Random.Shared.Next(-1); }
        catch (System.ArgumentOutOfRangeException) { return 0; }
    }

    [Deterministic, ProveFails("Random.Shared.Next has an invalid range")]
    public static int UncaughtInvalidBounds()
    {
        try { return System.Random.Shared.Next(-1); }
        catch (System.InvalidOperationException) { return 0; }
    }

    [Pure, Deterministic]
    public static int DiscardDraw()
    {
        Contract.Ensures(Contract.Result<int>() == 0);
        System.Random.Shared.Next(10);
        return 0;
    }

    [Prove]
    public static bool ReliesOnDraw() => DiscardDraw() == 0;

    [Deterministic, ProveFails("advances Random.Shared state")]
    public static bool WithinBounds(int min, int max)
    {
        if (min >= max) return true;
        var random = System.Random.Shared;
        int n = random.Next(min, max);
        return n >= min && n < max;
    }

    [Deterministic, ProveFails("different results for the same arguments")]
    public static bool SometimesReads() =>
        System.Environment.TickCount == 0 && System.DateTimeOffset.Now.UtcTicks > 0;

    [ProveFails("skipped: time operation System.DateTime::get_UtcNow")]
    public static bool OrdinarySpec() => System.DateTime.UtcNow.Ticks >= 0;
}

public static class Fallback
{
    // An unsupported comparison still needs to establish purity before
    // callers may rely on the contract.
    [Deterministic]
    public static int Writes(int[] data)
    {
        Contract.Requires(data != null && data.Length > 0);
        Contract.Ensures(Contract.Result<int>() == 1);
        data[0] = 1;
        return 1;
    }

    [Prove]
    public static bool ReliesOnWrites()
    {
        int[] data = [0];
        Writes(data);
        return data[0] == 0;
    }
}

#nullable enable
public static class TextQueries
{
    [Deterministic, NoThrow]
    static bool Odd(string text)
    {
        Contract.Requires(text.Length <= 10000);
        return text.Length != 0 && !Odd(text.Substring(1));
    }

    [Prove, NoThrow]
    static void SameParity(string a, string b)
    {
        Prove.Decreases(a.Length);
        Contract.Requires(a.Length == b.Length && a.Length <= 10000);
        Contract.Ensures(Odd(a) == Odd(b));
        if (a.Length > 0) SameParity(a.Substring(1), b.Substring(1));
    }

    [Prove, NoThrow]
    static bool Replace(string a, string b, string c)
    {
        Prove.Assume(a.Length == b.Length && b.Length == c.Length && a.Length <= 10000);
        SameParity(a, b);
        SameParity(b, c);
        return Odd(a) == Odd(c);
    }

    [ProveFails("breaks the Requires"), NoThrow]
    static bool TooLong(string text)
    {
        Prove.Assume(text.Length == 10001);
        return Odd(text);
    }

    [Deterministic, NoThrow]
    static bool Interned(string text)
    {
        Contract.Requires(text.Length > 0);
        return (object)text == (object)"x";
    }

    [NoThrow]
    static bool CopyQuery(string text)
    {
        Contract.Requires(text.Length > 0);
        Contract.Ensures(Contract.Result<bool>() == Interned(text));
        return Interned(text);
    }

    // Only the ordinary contract survives a skipped determinism check.
    [Prove, NoThrow]
    static bool NeedsDeterminism(string text)
    {
        Prove.Assume(text.Length > 0);
        return CopyQuery(text) == CopyQuery(text);
    }
}

public static class Witnesses
{
    [Deterministic, NoThrow]
    static bool Never(string text)
    {
        Contract.Requires(text.Length < 100);
        return text.Length > 0 && Never(text.Substring(1));
    }

    // One unfolding on a nonempty input exposes an unconstrained result.
    // The recursive call cannot actually return true.
    [ProveFails("skipped: deterministic string contract inconclusive")]
    static bool NoInventedWitness() => !Never("abc");

    [ProveFails("returns false")]
    static bool ConcreteFailure() => Never("");
}
