using System;
using System.Runtime.CompilerServices;
using System.Collections.Concurrent;
using System.Threading;
sealed class ProveAttribute : Attribute { }
sealed class ProveFailsAttribute : Attribute
{
    public ProveFailsAttribute(string reason) { }
}

static class RegionChecks
{
    public static int Main() => Recovery() && NestedRecovery() && PromotionWrites(42) &&
        BoundedRecovery() && BoundsHandler(42) && !WrongHandler(42) &&
        !WrongScratch() && !WrongDepth() && !WrongCount() &&
        !WrongHelper() && !WrongTemporaryLock() && !WrongScratchLock() &&
        (Arena.PageProtection != PageProtection.None || !WrongNestedScratch()) ? 0 : 1;
    static nint ScratchStart()
    {
        nint start = 0;
        Arena.Scratch(ref start, static (scoped ScratchScope s, ref nint address) =>
        {
            Span<byte> block = s.AllocSpan<byte>(1);
            unsafe { address = (nint)Unsafe.AsPointer(ref block[0]); } // SAFETY: compare addresses only.
        });
        return start;
    }

    [Prove]
    static bool BoundsHandler(int index)
    {
        try { return (new int[1])[index] == 0 && index == 0; }
        catch (IndexOutOfRangeException) { return index != 0; }
    }

    [Prove]
    static bool Recovery()
    {
        // First recovery point in the process, before any public Catch.Run.
        Exception saved;
        try { Temporary.Run(static () => (new int[1])[2]); return false; }
        catch (IndexOutOfRangeException e) { saved = e; }
        // Promotion into the parent arena can exhaust it.
        catch (OutOfMemoryException e) { saved = e; }
        if (!Arena.DebugChecks && Arena.PageProtection == PageProtection.None &&
            Temporary.AsyncHandler.RetainedCapacity == 0) return false;
        Temporary.Run(static () => new int[256].Length);
        if (saved.Message == null) return false;

        nint before = ScratchStart();
        try { Arena.Scratch(static s => { s.AllocSpan<byte>(1000); throw new ArgumentNullException("x"); }); }
        catch (ArgumentException) { }
        try { Arena.ScratchOnStack(4096, static s => { s.AllocSpan<byte>(1000); throw new ArgumentNullException("x"); }); }
        catch (ArgumentException) { }
        if (ScratchStart() != before && Arena.PageProtection == PageProtection.None) return false;

        var gate = new Lock();
        var dictionary = new ConcurrentDictionary<int, int>();
        gate.Enter();
        try
        {
            gate.Enter();
            lock (new object()) { _ = dictionary[1]; }
            return false;
        }
        catch (System.Collections.Generic.KeyNotFoundException)
        {
            if (!gate.IsHeldByCurrentThread) return false;
        }
        gate.Exit();
        if (gate.IsHeldByCurrentThread) return false;
        int count = -1;
        Fiber.Spawn(0, _ => count = dictionary.Count);
        Fiber.Run();
        return count == 0;
    }

    // Run the same callback with normal storage, a destination too small
    // for the exception copy, and normal storage again after cleanup.
    static int PromotionKind()
    {
        int kind;
        Exception saved;
        try { _ = Temporary.Run(static () => (new int[1])[2]); return 0; }
        catch (IndexOutOfRangeException e) { saved = e; kind = 1; }
        catch (OutOfMemoryException e) { saved = e; kind = 2; }
        if (Temporary.Run(static () => new int[7].Length) != 7 || saved.Message == null) return 0;
        return kind;
    }

    static bool BoundedRecovery()
    {
        if (PromotionKind() != 1) return false;
        var parent = Arena.Create(throwOnOutOfMemory: true, maxCapacity: 1);
        int kind;
        bool recovered;
        unsafe
        {
            // Only the scalar result leaves the parent scope.
            var scope = parent.AllocateObjectsHere();
            kind = PromotionKind();
            recovered = NestedRecovery() && PromotionWrites(42);
            scope.Dispose();
            parent.Destroy();
        }
        return kind == 2 && recovered && PromotionKind() == 1;
    }

    [Prove]
    static bool OriginalOnly()
    {
        try { _ = Temporary.Run(static () => (new int[1])[2]); return false; }
        catch (IndexOutOfRangeException) { return true; }
    }

    [Throws(typeof(OutOfMemoryException))]
    static void PermitReplacement()
    {
        try { _ = Temporary.Run(static () => (new int[1])[2]); }
        catch (IndexOutOfRangeException) { }
    }

    [Prove]
    static bool NestedRecovery()
    {
        try
        {
            try { _ = Temporary.Run(static () => (new int[1])[2]); return false; }
            catch (IndexOutOfRangeException) { return true; }
        }
        catch (OutOfMemoryException) { return true; }
    }

    [Prove]
    static bool PromotionWrites(int input)
    {
        int saved = 0;
        try
        {
            saved = input;
            _ = Temporary.Run(static () => (new int[1])[2]);
            return false;
        }
        catch (IndexOutOfRangeException) { return saved == input; }
        catch (OutOfMemoryException) { return saved == input; }
    }

    // Only the replacement path expects the stale initial value.
    [Prove]
    static bool WrongReplacementWrite(int input)
    {
        int saved = 0;
        try
        {
            saved = input;
            _ = Temporary.Run(static () => (new int[1])[2]);
            return false;
        }
        catch (IndexOutOfRangeException) { return saved == input; }
        catch (OutOfMemoryException) { return saved == 0; }
    }

    [ProveFails("returns false")]
    static bool AlwaysOutOfMemory() => PromotionKind() == 2;

    [ProveFails("returns false")]
    static bool WrongHandler(int index)
    {
        try { return Temporary.Run(static () => (new int[1])[2]) == 0; }
        catch (IndexOutOfRangeException) { return index != 42; }
        catch (OutOfMemoryException) { return index != 42; }
    }

    [ProveFails("returns false")]
    static bool WrongScratch()
    {
        nint start = ScratchStart();
        try { Arena.Scratch(static s => { s.AllocSpan<byte>(32); throw new ArgumentNullException("x"); }); }
        catch (ArgumentException) { }
        return ScratchStart() != start;
    }

    [ProveFails("returns false")]
    static bool WrongDepth()
    {
        var gate = new Lock();
        gate.Enter();
        try { gate.Enter(); throw new ArgumentNullException("x"); }
        catch (ArgumentException) { }
        gate.Exit();
        return gate.IsHeldByCurrentThread;
    }

    [ProveFails("returns false")]
    static bool WrongCount()
    {
        var dictionary = new ConcurrentDictionary<int, int>();
        try { _ = dictionary[1]; }
        catch (System.Collections.Generic.KeyNotFoundException) { }
        int count = -1;
        Fiber.Spawn(0, _ => count = dictionary.Count);
        Fiber.Run();
        return count == 1;
    }

    static bool Held(Lock gate)
    {
        try { return gate.IsHeldByCurrentThread; }
        catch (ArgumentException) { return false; }
    }

    [ProveFails("skipped: cross-frame Zero resource")]
    static bool WrongHelper()
    {
        var gate = new Lock();
        try { gate.Enter(); }
        catch (ArgumentException) { return false; }
        bool wrong = !Held(gate);
        gate.Exit();
        return wrong;
    }

    // Capture.fsx substitutes Temporary.Run<int> only in the proof input.
    static int Invoke(Func<int> callback) => callback();

    static bool WrongTemporaryLock()
    {
        var gate = new Lock();
        try
        {
            Invoke(() =>
            {
                try { gate.Enter(); return 1; }
                catch (ArgumentException) { return 0; }
            });
        }
        catch (ArgumentException) { return false; }
        if (!gate.IsHeldByCurrentThread) return true;
        gate.Exit();
        return false;
    }

    static void Enter(Lock gate)
    {
        try { gate.Enter(); }
        catch (ArgumentException) { }
    }

    [ProveFails("skipped: cross-frame Zero resource")]
    static bool WrongScratchLock()
    {
        var gate = new Lock();
        try
        {
            Arena.Scratch(s => Enter(gate));
        }
        catch (ArgumentException) { return false; }
        if (!gate.IsHeldByCurrentThread) return true;
        gate.Exit();
        return false;
    }

    [ProveFails("skipped: nested Zero scratch address probe")]
    static bool WrongNestedScratch()
    {
        Temporary.Run(static () => 0);
        if (Arena.PageProtection != PageProtection.None) return true;
        nint start = ScratchStart();
        try
        {
            Arena.Scratch(s =>
            {
                s.AllocSpan<byte>(32);
                if (ScratchStart() != start) throw new ArgumentException();
            });
        }
        catch (ArgumentException) { return false; }
        return true;
    }
}
