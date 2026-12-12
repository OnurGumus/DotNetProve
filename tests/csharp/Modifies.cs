using System.Diagnostics.Contracts;

public static class ArrayFrames
{
    public static void ClearSegment(int[] a, int lo, int hi)
    {
        Contract.Requires(a != null && 0 <= lo && lo <= hi && hi <= a.Length);
        Prove.Modifies(a, lo, hi);
        Contract.Ensures(Contract.ForAll(lo, hi, k => a[k] == 0));
        for (int i = lo; i < hi; i++)
        {
            Prove.Invariant(lo <= i && i <= hi);
            Prove.Invariant(Contract.ForAll(lo, i, k => a[k] == 0));
            Prove.Decreases((long)hi - i);
            a[i] = 0;
        }
    }

    [Prove]
    static bool OutsideUnchanged(int[] a, int lo, int hi, int k)
    {
        Prove.Assume(a != null && 0 <= lo && lo <= hi && hi <= a.Length);
        Prove.Assume(0 <= k && k < a.Length);
        int old = a[k];
        ClearSegment(a, lo, hi);
        return a[k] == (lo <= k && k < hi ? 0 : old);
    }

    [Prove]
    static bool LoopOnly(int[] a)
    {
        Prove.Assume(a != null && a.Length > 0);
        int old = a[0];
        for (int i = 1; i < a.Length; i++)
        {
            Prove.Invariant(1 <= i && i <= a.Length);
            Prove.Modifies(a, 1, a.Length);
            Prove.Decreases((long)a.Length - i);
            a[i] = 0;
        }
        return a[0] == old;
    }

    [ProveFails("writes outside loop Prove.Modifies")]
    static bool WrongLoop(int[] a)
    {
        Prove.Assume(a != null && a.Length == 2);
        for (int i = 1; i < a.Length; i++)
        {
            Prove.Invariant(1 <= i && i <= a.Length);
            Prove.Modifies(a, 1, a.Length);
            Prove.Decreases((long)a.Length - i);
            a[i - 1] = 0;
        }
        return true;
    }

    // A write still counts even if it leaves exactly the original value.
    [ProveFails("writes outside Prove.Modifies")]
    static void Restored(byte[] a)
    {
        Contract.Requires(a != null && a.Length == 2);
        Prove.Modifies(a, 0, 1);
        byte old = a[1];
        a[1] = 0;
        a[1] = old;
    }

    [ProveFails("invalid Prove.Modifies range")]
    static void Backwards(byte[] a)
    {
        Contract.Requires(a != null && a.Length == 1);
        Prove.Modifies(a, 1, 0);
    }

    public static void SetFirst(byte[] a)
    {
        Contract.Requires(a != null && a.Length > 0);
        Prove.Modifies(a, 0, 1);
        a[0] = 1;
    }

    [ProveFails("returns false")]
    static bool InsideMayChange(byte[] a)
    {
        Prove.Assume(a != null && a.Length == 1 && a[0] == 0);
        SetFirst(a);
        return a[0] == 0;
    }

    public static void Nested(byte[] a)
    {
        Contract.Requires(a != null && a.Length >= 2);
        Prove.Modifies(a, 0, 2);
        SetFirst(a);
    }

    [ProveFails("writes outside Prove.Modifies")]
    static void WiderCall(byte[] a)
    {
        Contract.Requires(a != null && a.Length == 2);
        Prove.Modifies(a, 0, 1);
        Nested(a);
    }

    static void WriteAt(byte[] a, int i) => a[i] = 1;

    [ProveFails("writes outside Prove.Modifies")]
    static void InlineWrite(byte[] a)
    {
        Contract.Requires(a != null && a.Length == 2);
        Prove.Modifies(a, 0, 1);
        WriteAt(a, 1);
    }

    public static void Ends(byte[] a)
    {
        Contract.Requires(a != null && a.Length >= 3);
        Prove.Modifies(a, 0, 1);
        Prove.Modifies(a, a.Length - 1, a.Length);
        a[0] = a[a.Length - 1] = 1;
    }

    [Prove]
    static bool GapKept(byte[] a)
    {
        Prove.Assume(a != null && a.Length >= 3);
        byte old = a[1];
        Ends(a);
        return old == a[1];
    }
}

public static class FrameChecks
{
    // The same underlying array may have two names.
    [ProveFails("returns false")]
    static bool Alias(byte[] a, byte[] b)
    {
        Prove.Assume(a != null && a.Length == 1 && b != null && b.Length == 1 && b[0] == 0);
        ArrayFrames.SetFirst(a);
        return b[0] == 0;
    }

    [Prove, SeparateInputs]
    static bool Separate(byte[] a, byte[] b)
    {
        Prove.Assume(a != null && a.Length > 0 && b != null && b.Length > 0);
        byte old = b[0];
        ArrayFrames.SetFirst(a);
        return b[0] == old;
    }

    [ProveFails("writes outside Prove.Modifies")]
    static void ThroughRef(int[] a)
    {
        Contract.Requires(a != null && a.Length == 2);
        Prove.Modifies(a, 0, 1);
        ref int slot = ref a[1];
        slot = 42;
    }

    [ProveFails("writes outside Prove.Modifies")]
    static void EmptyFrame(int[] a)
    {
        Contract.Requires(a != null && a.Length == 1);
        Prove.Modifies(a, 0, 0);
        a[0] = 0;
    }

    [ProveFails("writes outside loop Prove.Modifies")]
    static bool MovingBounds(byte[] a)
    {
        Prove.Assume(a != null && a.Length == 2);
        for (int i = 0; i < a.Length; i++)
        {
            Prove.Invariant(0 <= i && i <= a.Length);
            Prove.Modifies(a, i, i + 1);
            Prove.Decreases((long)a.Length - i);
            a[i] = 0;
        }
        return true;
    }

    [ProveFails("writes outside Prove.Modifies")]
    static void OuterFrame(byte[] a)
    {
        Contract.Requires(a != null && a.Length == 2);
        Prove.Modifies(a, 0, 1);
        for (int i = 0; i < a.Length; i++)
        {
            Prove.Invariant(0 <= i && i <= a.Length);
            Prove.Modifies(a, 0, a.Length);
            Prove.Decreases((long)a.Length - i);
            a[i] = 0;
        }
    }

    [ProveFails("invalid Prove.Modifies range")]
    static void PastLength(byte[] a)
    {
        Contract.Requires(a != null && a.Length == 1);
        Prove.Modifies(a, 0, 2);
    }

    [ProveFails("invalid Prove.Modifies range")]
    static void NullFrame(byte[] a)
    {
        Contract.Requires(a == null);
        Prove.Modifies(a, 0, 0);
    }

    [Prove]
    static bool EmptyCall(int[] a, int i)
    {
        Prove.Assume(a != null && 0 <= i && i < a.Length);
        int old = a[i];
        ArrayFrames.ClearSegment(a, i, i);
        return a[i] == old;
    }

    // The method frame alone preserves the prefix through induction.
    static void MethodLoop(byte[] a)
    {
        Contract.Requires(a != null && a.Length > 0);
        Prove.Modifies(a, 1, a.Length);
        Contract.Ensures(a[0] == Contract.OldValue(a[0]));
        for (int i = 1; i < a.Length; i++)
        {
            Prove.Invariant(1 <= i && i <= a.Length);
            Prove.Decreases((long)a.Length - i);
            a[i] = 0;
        }
    }
}

public static class FrameCalls
{
    public static void Unframed(byte[] a)
    {
        Contract.Requires(a != null && a.Length > 0);
        a[0] = 0;
    }

    [ProveFails("skipped: a writing call")]
    static void MissingFrame(byte[] a)
    {
        Contract.Requires(a != null && a.Length > 0);
        Prove.Modifies(a, 0, 1);
        Unframed(a);
    }

    [ProveFails("writes outside loop Prove.Modifies")]
    static bool CallInLoop(byte[] a)
    {
        Prove.Assume(a != null && a.Length == 2);
        for (int i = 1; i < a.Length; i++)
        {
            Prove.Invariant(1 <= i && i <= a.Length);
            Prove.Modifies(a, 1, a.Length);
            Prove.Decreases((long)a.Length - i);
            ArrayFrames.SetFirst(a);
        }
        return true;
    }

    [ProveFails("writes outside Prove.Modifies")]
    static void OtherArray(byte[] a, byte[] b)
    {
        Contract.Requires(a != null && a.Length == 1 && b != null && b.Length == 1);
        Prove.Modifies(a, 0, 1);
        b[0] = 1;
    }

    // One frame may cover multiple arrays, even if they coincide.
    static void Both(byte[] a, byte[] b)
    {
        Contract.Requires(a != null && a.Length > 0 && b != null && b.Length > 0);
        Prove.Modifies(a, 0, 1);
        Prove.Modifies(b, 0, 1);
        a[0] = b[0] = 1;
    }
}

public static class FramePermutations
{
    // Allocate and write local memory so that callers must use the frame.
    static void Scratch(byte[] a)
    {
        Contract.Requires(a != null);
        Prove.Modifies(a, 0, 0);
        var scratch = new byte[1];
        scratch[0] = 42;
    }

    static void EmptyPermutation(byte[] a)
    {
        Contract.Requires(a != null);
        Prove.EnsuresPermutation(a);
        Scratch(a);
    }

    static void Mixed(byte[] a)
    {
        Contract.Requires(a != null && a.Length > 0);
        Prove.Modifies(a, 0, 0);
        Prove.Modifies(a, 0, 1);
        a[0] = 1;
    }

    [ProveFails("breaks Prove.EnsuresPermutation")]
    static void NonemptyPermutation(byte[] a)
    {
        Contract.Requires(a != null && a.Length == 1 && a[0] == 0);
        Prove.EnsuresPermutation(a);
        Mixed(a);
    }
}
