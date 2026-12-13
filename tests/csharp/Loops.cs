using System.Diagnostics.Contracts;

public static class Loops
{
    public static int CountTo(int n)
    {
        Contract.Requires(n >= 0);
        Contract.Ensures(Contract.Result<int>() == n);
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases((long)n - i);
            i++;
        }
        return i;
    }

    public static void ClearLoop(int[] a)
    {
        Contract.Requires(a != null);
        Contract.Ensures(Contract.ForAll(0, a.Length, k => a[k] == 0));
        for (int i = 0; i < a.Length; i++)
        {
            Prove.Invariant(0 <= i && i <= a.Length);
            Prove.Invariant(Contract.ForAll(0, i, k => a[k] == 0));
            Prove.Decreases((long)a.Length - i);
            a[i] = 0;
        }
    }

    [Prove]
    static bool Down(int n)
    {
        Prove.Assume(n >= 0);
        while (n != 0)
        {
            Prove.Invariant(n >= 0);
            Prove.Decreases(n);
            n--;
        }
        return n == 0;
    }
}

public static class LoopChecks
{
    [ProveFails("loop invariant fails on entry")]
    static bool BadInitial(int n)
    {
        Prove.Assume(n == 0);
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(i > 0);
            Prove.Decreases((long)n - i);
            i++;
        }
        return true;
    }

    [ProveFails("loop invariant is not preserved")]
    static bool BadStep(int n)
    {
        Prove.Assume(n == 1);
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(i == 0);
            Prove.Decreases((long)n - i);
            i++;
        }
        return true;
    }

    [ProveFails("loop measure does not decrease")]
    static bool Stuck(int n)
    {
        Prove.Assume(n == 1);
        while (n > 0)
        {
            Prove.Invariant(n >= 0);
            Prove.Decreases(n);
            if (n == 1) continue;
            n--;
        }
        return true;
    }

    [ProveFails("negative loop measure")]
    static bool Negative(int n)
    {
        Prove.Assume(n > 0);
        while (n > 0)
        {
            Prove.Invariant(n >= 0);
            Prove.Decreases((long)n - int.MaxValue - 1);
            n--;
        }
        return true;
    }

    [ProveFails("skipped: a loop invariant without Prove.Decreases")]
    static bool MissingMeasure(int n)
    {
        while (n > 0)
        {
            Prove.Invariant(n >= 0);
            n--;
        }
        return true;
    }
}

public static class LoopExits
{
    [Prove]
    static bool TwoLoops(int n)
    {
        Prove.Assume(n >= 0);
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases((long)n - i);
            i++;
        }
        while (i > 0)
        {
            Prove.Invariant(i >= 0);
            Prove.Decreases(i);
            i--;
        }
        return i == 0;
    }

    [ProveFails("returns false")]
    static bool EarlyExit(int n)
    {
        Prove.Assume(n == 2);
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases((long)n - i);
            if (i == 1) break;
            i++;
        }
        return i == n;
    }

    [ProveFails("returns false")]
    static bool WeakInvariant(int n)
    {
        Prove.Assume(n == 5);
        int i = 0, total = 0;
        while (i < n)
        {
            Prove.Invariant(i >= 0 && i <= n);
            Prove.Decreases((long)n - i);
            total++;
            i++;
        }
        return total == n;
    }

    [ProveFails("loop invariant is not preserved")]
    static bool WrongArray(int[] a)
    {
        Prove.Assume(a != null && a.Length == 1);
        for (int i = 0; i < a.Length; i++)
        {
            Prove.Invariant(0 <= i && i <= a.Length);
            Prove.Invariant(Contract.ForAll(0, i, k => a[k] == 0));
            Prove.Decreases((long)a.Length - i);
            a[i] = 1;
        }
        return true;
    }

    [ProveFails("skipped: loop annotations must come first")]
    static bool WriteInInvariant(int n)
    {
        while (n > 0)
        {
            Prove.Invariant(--n >= 0);
            Prove.Decreases(n);
            n--;
        }
        return true;
    }
}

public static class LoopInduction
{
    // Control case for WeakInvariant. This relation is needed on exit.
    [Prove]
    static bool Lockstep(int n)
    {
        Prove.Assume(n >= 0);
        int i = 0, total = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Invariant(total == i);
            Prove.Decreases((long)n - i);
            total++;
            i++;
        }
        return total == n;
    }

    // The method contract must stop before the loop's measure.
    [Prove]
    static bool CountCaller(int n)
    {
        Prove.Assume(n >= 0);
        return Loops.CountTo(n) == n;
    }

    [ProveFails("returns false")]
    static bool EarlyReturn(int n)
    {
        Prove.Assume(n == 2);
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases((long)n - i);
            if (i == 1) return false;
            i++;
        }
        return true;
    }

    [ProveFails("returns false")]
    static bool ForgetWrites(int[] a)
    {
        Prove.Assume(a != null && a.Length == 1 && a[0] == 0);
        int i = 0;
        while (i < a.Length)
        {
            Prove.Invariant(0 <= i && i <= a.Length);
            Prove.Decreases((long)a.Length - i);
            a[i++] = 1;
        }
        return a[0] == 0;
    }

    [ProveFails("skipped: a branch across loop annotations")]
    static bool ConditionalInvariant(int n, bool check)
    {
        while (n > 0)
        {
            if (check) Prove.Invariant(n == 0);
            Prove.Decreases(n);
            n--;
        }
        return false;
    }
}

public static class LoopBounds
{
    // At int.MaxValue the increment wraps and violates the lower bound.
    [ProveFails("loop invariant is not preserved")]
    static bool InclusiveEnd(int n)
    {
        Prove.Assume(n >= 0);
        int i = 0;
        while (i <= n)
        {
            Prove.Invariant(0 <= i);
            Prove.Decreases((long)n + 1 - i);
            i++;
        }
        return true;
    }
}

public static class LoopGuard
{
    // Evaluating the invariant before i++ would miss the actual read of a[1].
    [ProveFails("skipped: a loop condition must be read-only")]
    static bool GuardWrites(int[] a)
    {
        Prove.Assume(a != null && a.Length == 1 && a[0] == 0);
        int i = 0;
        while (i++ < a.Length)
        {
            Prove.Invariant(i == 0);
            Prove.Invariant(a[i] == 0);
            Prove.Decreases((long)a.Length - i);
            if (i > 0) break;
        }
        return true;
    }
}

public static class LoopState
{
    [Prove]
    static bool BooleanLocal(int n, bool other)
    {
        Prove.Assume(n >= 0);
        bool flag = false;
        while (n > 0)
        {
            Prove.Invariant(n >= 0);
            Prove.Decreases(n);
            flag = !flag;
            n--;
        }
        return (flag ^ other) == (flag != other);
    }

    // Without an invariant for a[1], its value on exit is unknown.
    [ProveFails("returns false")]
    static bool MemoryOnly(int[] a)
    {
        Prove.Assume(a != null && a.Length == 2 && a[0] == 1 && a[1] == 0);
        while (a[0] > 0)
        {
            Prove.Invariant(a[0] >= 0);
            Prove.Decreases(a[0]);
            a[0]--;
        }
        return a[1] == 0;
    }

    static void Decrement(ref int n) => n--;

    [ProveFails("returns false")]
    static bool AddressTaken(int n)
    {
        Prove.Assume(n == 1);
        while (n > 0)
        {
            Prove.Invariant(n >= -1);
            Prove.Decreases(n);
            Decrement(ref n);
        }
        return n == 0;
    }

    [Prove]
    static bool FlipZero(int n)
    {
        Prove.Assume(n >= 0);
        float x = 0;
        while (n > 0)
        {
            Prove.Invariant(n >= 0 && x == 0f);
            Prove.Decreases(n);
            x = -x;
            n--;
        }
        return x == 0f;
    }
}

public static class LoopReferences
{
    // A ref carried across a back edge is not a temporary. Keeping its
    // entry value at the exit would incorrectly prove this method.
    [ProveFails("skipped: an annotated loop changing a non-numeric local or argument")]
    static bool CarriedRef(int[] a, int n)
    {
        Prove.Assume(a != null && a.Length == 2 && a[0] == 0 && a[1] == 1 && n > 0);
        ref int current = ref a[0];
        while (n > 0)
        {
            Prove.Invariant(n >= 0);
            Prove.Decreases(n);
            current = ref a[1];
            n--;
        }
        return current == 0;
    }

    [ProveFails("writes outside loop Prove.Modifies")]
    static bool SwapOutsideFrame(int[] a, int n)
    {
        Prove.Assume(a != null && a.Length == 2 && n == 1);
        while (n > 0)
        {
            Prove.Invariant(n >= 0);
            Prove.Modifies(a, 0, 1);
            Prove.Decreases(n);
            (a[0], a[1]) = (a[1], a[0]);
            n--;
        }
        return true;
    }
}
