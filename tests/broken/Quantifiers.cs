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
