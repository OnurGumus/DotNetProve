// A ForAll the prover must refuse: a contracted call in its lambda has a
// result per index, which one run of the body can't stand for (it was one
// value for all indices: a[0] == a[1] "followed"). Reported as skipped.

using System.Diagnostics.Contracts;

public static class Quantifiers
{
    public static int Id(int x) { Contract.Ensures(Contract.Result<int>() == x); return x; }

    public static void EqualElements(int[] a)
    {
        Contract.Requires(a != null);
        Contract.Requires(Contract.ForAll(0, a.Length, i => Id(a[i]) >= 0));
        Contract.Ensures(a.Length < 2 || a[0] == a[1]);
    }
}

// From the second /code-review of #17: each was "proved".
public static class QuantifierTraps
{
    // Two lambdas picked by a condition: refused (skipped), not merged.
    public static int OneOfTwo(int[] a, bool strict)
    {
        Contract.Requires(a != null && a.Length > 0);
        Contract.Requires(Contract.ForAll(0, a.Length, strict ? (System.Predicate<int>)(i => a[i] > 0) : (i => a[i] >= 0)));
        Contract.Ensures(Contract.Result<int>() > 0);
        return a[0];
    }

    // A range given backwards throws on .NET: reported.
    public static bool Backwards(int[] a)
    {
        Contract.Requires(a != null);
        Contract.Ensures(Contract.Result<bool>() == Contract.ForAll(0, a.Length - 1, i => a[i] <= a[i + 1]));
        return true;
    }

    // A captured local set in an Ensures is read after the body: refused.
    public static void Bump(int[] a)
    {
        Contract.Requires(a != null && a.Length > 0 && a[0] < 1000);
        int before = a[0];
        Contract.Ensures(Contract.ForAll(0, 1, i => a[i] == before));
        a[0]++;
    }
}

// A local function that changes a captured variable, called through its
// contract on the lambda's closure: refused, today already where the call
// is made on the closure (a call on something not an object). Invoke's own
// refusal of closures passed to a contracted call can't be reached yet: a
// delegate can't be an argument.
public static class ClosureWrites
{
    [Prove]
    public static bool StillZero()
    {
        int count = 0;
        void Inc() { Contract.Ensures(true); count++; }
        Inc();
        return Contract.ForAll(0, 1, i => count == 0);
    }
}

// A class whose constructor looks like a delegate's (Object, IntPtr) but
// writes memory: a contracted call making one writes memory too (Make
// itself is skipped: an object argument isn't modelled).
public sealed class Writer
{
    public Writer(object o, System.IntPtr p) { if (o is int[] a && a.Length > 0) a[0] = 1; }
}
public static class Writers
{
    public static void Make(int[] a) { Contract.Requires(a != null); new Writer(a, default); }
    public static void MakeString(string s) { Contract.Requires(s != null); new Writer(s, default); }
    [ProveFails("returns false")]
    static bool Unchanged(int[] a) { Prove.Assume(a != null && a.Length > 0 && a[0] == 0); Make(a); return a[0] == 0; }
}
