#nullable enable
using static System.Diagnostics.Contracts.Contract;

// Loops without a written invariant: sums of the index and plain fills.
static class SeriesLoops
{
    [Prove] static bool UpTo(int n)
    {
        Requires(n >= 0 && n <= 1000);
        int sum = 0;
        for (int i = 1; i <= n; i++) sum += i;
        return sum == n * (n + 1) / 2;
    }
    [Prove] static bool Below(int n)
    {
        Requires(n >= 0 && n <= 1000);
        int sum = 0;
        for (int i = 0; i < n; i++) sum += i;
        return sum == n * (n - 1) / 2;
    }
    [ProveFails("returns false")] static bool OffByOne(int n)
    {
        Requires(n >= 0 && n <= 1000);
        int sum = 0;
        for (int i = 0; i < n; i++) sum += i;
        return sum == n * (n + 1) / 2;
    }
    [Prove] static bool Wide(int n)
    {
        Requires(n >= 0 && n < int.MaxValue);
        long sum = 0;
        for (int i = 1; i <= n; i++) sum += i;
        return sum == (long)n * ((long)n + 1) / 2;
    }
    [Prove] static bool OddNumbers(int n)
    {
        Requires(n >= 0 && n <= 1000);
        int sum = 0;
        for (int i = 0; i < n; i++) sum += 2 * i + 1;
        return sum == n * n;
    }
    [Prove] static bool NoRounds(int n)
    {
        Requires(n < 1);
        int sum = 7;
        for (int i = 1; i <= n; i++) sum += i;
        return sum == 7;
    }
    // At int.MaxValue this loop never ends.
    [ProveFails("skipped: inferred loop invariant is not preserved")] static bool Endless(int n)
    {
        int sum = 0;
        for (int i = 1; i <= n; i++) sum += i;
        return n > 0 || sum == 0;
    }

    [Prove] static bool Filled(int[] a)
    {
        for (int i = 0; i < a.Length; i++) a[i] = 1;
        return ForAll(0, a.Length, i => a[i] == 1);
    }
    [Prove] static bool FilledWithIndex(int[] a)
    {
        for (int i = 0; i < a.Length; i++) a[i] = i + 3;
        return ForAll(0, a.Length, i => a[i] == i + 3);
    }
    [ProveFails("returns false")] static bool MissesFirst(int[] a)
    {
        for (int i = 1; i < a.Length; i++) a[i] = 1;
        return ForAll(0, a.Length, i => a[i] == 1);
    }
    [ProveFails("returns false")] static bool FillsAlias(int[] a, int[] b)
    {
        Requires(b.Length > 1);
        int old = b[1];
        for (int i = 0; i < a.Length; i++) a[i] = 1;
        return b[1] == old && ForAll(0, a.Length, i => a[i] == 1);
    }
}
