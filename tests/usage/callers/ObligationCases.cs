using System.Diagnostics.Contracts;
using System.Linq;

public static class ObligationCases
{
    static int Weak(int n)
    {
        Contract.Requires(true);
        return n;
    }

    [Deterministic]
    static int WeakComparison(int n) => Weak(n);

    [Deterministic]
    static int MixedComparison(int n) => Weak(n) + 1 / n;

    static int Exact(int n)
    {
        Contract.Ensures(Contract.Result<int>() == n);
        return n;
    }

    [Deterministic]
    static int ExactComparison(int n) => Exact(n);

    // The invariant determines i on exit, but leaves total unconstrained.
    [Deterministic]
    static int WeakLoop(int n)
    {
        Prove.Assume(n >= 0);
        int i = 0, total = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases((long)n - i);
            i++;
            total++;
        }
        return total;
    }

    public static int Offset;

    [Deterministic]
    static int ConcreteComparison(int n) => n + Offset;

    [Prove]
    static bool WeakFold(int[] lines)
    {
        Prove.Assume(lines != null);
        return lines.Aggregate(0, (n, x) => n == 0 && x > 0 ? 1 : -n) >= 0;
    }

    [Prove]
    static bool MixedFold(int[] lines, int divisor)
    {
        Prove.Assume(lines != null);
        Contract.Assert(divisor != 0);
        return lines.Aggregate(0, (n, x) => n == 0 && x > 0 ? 1 : -n) >= 0;
    }
}
