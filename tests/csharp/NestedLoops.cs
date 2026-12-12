using System.Diagnostics.Contracts;

public static class NestedLoops
{
    public static long CountCells(int rows, int cols)
    {
        Contract.Requires(rows >= 0 && cols >= 0);
        Contract.Ensures(Contract.Result<long>() == (long)rows * cols);
        long count = 0;
        for (long i = 0; i != rows; i++)
        {
            Prove.Invariant(0 <= i && i <= rows);
            Prove.Invariant(count == i * cols);
            Prove.Decreases(rows - i);
            for (long j = 0; j != cols; j++)
            {
                Prove.Invariant(0 <= j && j <= cols);
                Prove.Invariant(count == i * cols + j);
                Prove.Decreases(cols - j);
                count++;
            }
        }
        return count;
    }

    public static void ClearPrefixes(int[] a)
    {
        Contract.Requires(a != null);
        Contract.Ensures(Contract.ForAll(0, a.Length, k => a[k] == 0));
        for (int i = 0; i < a.Length; i++)
        {
            Prove.Invariant(0 <= i && i <= a.Length);
            Prove.Invariant(Contract.ForAll(0, i, k => a[k] == 0));
            Prove.Modifies(a, 0, a.Length);
            Prove.Decreases((long)a.Length - i);
            for (int j = 0; j <= i; j++)
            {
                Prove.Invariant(0 <= j && j <= i + 1);
                Prove.Invariant(Contract.ForAll(0, j, k => a[k] == 0));
                Prove.Modifies(a, 0, i + 1);
                Prove.Decreases((long)i + 1 - j);
                a[j] = 0;
            }
        }
    }

    [ProveFails("loop measure does not decrease")]
    static bool InnerStuck(int n)
    {
        Prove.Assume(n == 1);
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases(n - i);
            for (int j = 0; j < n; j++)
            {
                Prove.Invariant(0 <= j && j <= n);
                Prove.Decreases(1);
            }
        }
        return true;
    }
}

public static class NestedChecks
{
    // A sibling can write a different segment after the first loop exits.
    // It must keep the first loop's result.
    [Prove]
    static bool Siblings(int[] a, int n)
    {
        Prove.Assume(a != null && a.Length == 2 && n > 0);
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Invariant(i == 0 || (a[0] == 0 && a[1] == 1));
            Prove.Modifies(a, 0, 2);
            Prove.Decreases(n - i);
            for (int j = 0; j < n; j++)
            {
                Prove.Invariant(0 <= j && j <= n);
                Prove.Invariant(j == 0 || a[0] == 0);
                Prove.Modifies(a, 0, 1);
                Prove.Decreases(n - j);
                a[0] = 0;
            }
            for (int k = 0; k < n; k++)
            {
                Prove.Invariant(0 <= k && k <= n);
                Prove.Invariant(k == 0 || a[1] == 1);
                Prove.Modifies(a, 1, 2);
                Prove.Decreases(n - k);
                a[1] = 1;
            }
            i++;
        }
        return a[0] == 0 && a[1] == 1;
    }

    [Prove]
    static bool ThreeDeep(int n)
    {
        Prove.Assume(n >= 0);
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases(n - i);
            int j = 0;
            while (j < n)
            {
                Prove.Invariant(0 <= j && j <= n);
                Prove.Decreases(n - j);
                int k = 0;
                while (k < n)
                {
                    Prove.Invariant(0 <= k && k <= n);
                    Prove.Decreases(n - k);
                    k++;
                }
                if (k != n) return false;
                j++;
            }
            if (j != n) return false;
            i++;
        }
        return i == n;
    }

    [ProveFails("loop measure does not decrease")]
    static bool OuterStuck(int n)
    {
        Prove.Assume(n == 1);
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases(1);
            for (int j = 0; j < n; j++)
            {
                Prove.Invariant(0 <= j && j <= n);
                Prove.Decreases(n - j);
            }
        }
        return true;
    }

    // Only the child assigns touched. Keeping its entry value at the
    // outer loop's false test would prove a false postcondition.
    [ProveFails("returns false")]
    static bool ForgetInnerWrites(int n)
    {
        Prove.Assume(n == 1);
        bool touched = false;
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases(n - i);
            for (int j = 0; j < n; j++)
            {
                Prove.Invariant(0 <= j && j <= n);
                Prove.Decreases(n - j);
                touched = true;
            }
        }
        return !touched;
    }

    // A parameter uses starg rather than stloc. The outer exit must
    // forget its entry value even when only the inner loop assigns it.
    [ProveFails("returns false")]
    static bool InnerArgumentWrite(int x, int n)
    {
        Prove.Assume(x == 0 && n == 1);
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases(n - i);
            for (int j = 0; j < n; j++)
            {
                Prove.Invariant(0 <= j && j <= n);
                Prove.Decreases(n - j);
                x = 1;
            }
        }
        return x == 0;
    }

    [ProveFails("writes outside loop Prove.Modifies")]
    static bool OuterFrame(int[] a)
    {
        Prove.Assume(a != null && a.Length == 2);
        for (int i = 0; i < 1; i++)
        {
            Prove.Invariant(0 <= i && i <= 1);
            Prove.Modifies(a, 0, 1);
            Prove.Decreases(1 - i);
            for (int j = 0; j < 2; j++)
            {
                Prove.Invariant(0 <= j && j <= 2);
                Prove.Modifies(a, 0, 2);
                Prove.Decreases(2 - j);
                a[j] = 0;
            }
        }
        return true;
    }

    [ProveFails("returns false")]
    static bool InnerReturn(int n)
    {
        Prove.Assume(n == 2);
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases(n - i);
            for (int j = 0; j < n; j++)
            {
                Prove.Invariant(0 <= j && j <= n);
                Prove.Decreases(n - j);
                if (j == 1) return false;
            }
        }
        return true;
    }

    [ProveFails("returns false")]
    static bool InnerBreak(int n)
    {
        Prove.Assume(n == 2);
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases(n - i);
            int j = 0;
            for (; j < n; j++)
            {
                Prove.Invariant(0 <= j && j <= n);
                Prove.Decreases(n - j);
                if (j == 1) break;
            }
            if (j != n) return false;
        }
        return true;
    }
}

public static class NestedEdges
{
    [ProveFails("loop measure does not decrease")]
    static bool InnerContinue(int n)
    {
        Prove.Assume(n == 1);
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases(n - i);
            int j = 0;
            while (j < n)
            {
                Prove.Invariant(0 <= j && j <= n);
                Prove.Decreases(n - j);
                if (j == 0) continue;
                j++;
            }
        }
        return true;
    }

    [ProveFails("skipped: a loop invariant without Prove.Decreases")]
    static bool MissingInnerMeasure(int n)
    {
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(i >= 0);
            Prove.Decreases(n - i);
            for (int j = 0; j < i; j++)
                Prove.Invariant(j >= 0);
        }
        return true;
    }

    // It would be unsound to treat an unrecognized back edge as an exit.
    [ProveFails("skipped: an additional back edge")]
    static bool UnannotatedChild(int n)
    {
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(i >= 0);
            Prove.Decreases(n - i);
            for (int j = 0; j < n; j++)
                if (j == 2) return false;
        }
        return true;
    }
}
