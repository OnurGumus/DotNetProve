using System;
using System.Runtime.CompilerServices;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Threading;
sealed class ProveAttribute : Attribute { }
sealed class ProveFailsAttribute : Attribute
{
    public ProveFailsAttribute(string reason) { }
}

static class RegionChecks
{
    public static int Main() => Recovery() && NestedRecovery() && PromotionWrites(42) &&
        LockRecovery(3) && LockTransfer(true) && LockTransfer(false) && !WrongLockDepth() &&
        NestedLog(true, false, false) && NestedLog(false, true, true) && !WrongTransfer() &&
        DictionaryLookup(42, 0) && DictionaryLookup(1, 2) && !WrongDictionaryLookup(42) &&
        FiberRecovery(1) && FiberWrite(4, true) && FiberWrite(2, false) && !WrongFiberCount() &&
        ArenaHistories() && LocalMessage() && SavedMessage() && !WrongMessage() && IdleAfterThrow() && IdleAfterReturn() &&
        ScratchRecovery() && ScratchState(-2) && !WrongScratchState(7) && TemporaryIndex(0) && TemporaryIndex(-1) &&
        TemporaryRecovery(42) && !WrongTemporaryCatch() && !WrongTemporaryResult() &&
        SavedGraph() && GraphCopies.Check() && LockHistories.Check() &&
        BoundedRecovery() && BoundsHandler(42) && !WrongHandler(42) &&
        !WrongScratch() && !WrongDepth() && !WrongCount() &&
        !WrongHelper() && !WrongTemporaryLock() && !WrongScratchLock() &&
        (Arena.PageProtection != PageProtection.None || !WrongNestedScratch()) ? 0 : 1;
    // Exercise the graph copier directly. The SDK rejects these constructors
    // inside Temporary.Run and cannot rewrite a using around a raw arena.
    static bool SavedGraph()
    {
        Exception saved;
        bool distinct;
        unsafe
        {
            // Only the copy and the distinctness result leave the source arena.
            Arena source = Arena.Create();
            var scope = source.AllocateObjectsHere();
            string message = new string('Z', 97);
            var original = new Exception(message, new IndexOutOfRangeException(message));
            scope.Dispose();
            saved = source.CopyOut(original);
            distinct = !object.ReferenceEquals(original, saved) &&
                !object.ReferenceEquals(original.Message, saved.Message) &&
                !object.ReferenceEquals(original.InnerException, saved.InnerException);
            source.Destroy();
        }
        if (!distinct || saved.InnerException is not IndexOutOfRangeException inner ||
            !object.ReferenceEquals(saved.Message, inner.Message) || saved.Message.Length != 97) return false;
        for (int i = 0; i < saved.Message.Length; ++i)
            if (saved.Message[i] != 'Z') return false;
        return true;
    }

    static void Reject() => throw new ArgumentNullException();

    [Prove]
    static bool LockRecovery(int key)
    {
        var gate = new Lock();
        var monitor = new object();
        var dictionary = new ConcurrentDictionary<int, int>();
        gate.Enter();
        try
        {
            gate.Enter();
            lock (monitor) { _ = dictionary[key]; }
            return false;
        }
        catch (KeyNotFoundException)
        {
            if (!gate.IsHeldByCurrentThread || Monitor.IsEntered(monitor)) return false;
        }
        gate.Exit();
        return !gate.IsHeldByCurrentThread && dictionary.Count == 0;
    }

    [Prove]
    static bool LockTransfer(bool release)
    {
        var gate = new Lock();
        gate.Enter();
        try
        {
            if (release) gate.Exit();
            else gate.Enter();
            Reject();
        }
        catch (ArgumentException) { return gate.IsHeldByCurrentThread != release; }
        return false;
    }

    // The initial acquisition survives unless it was explicitly released.
    // The new gate and monitor acquisitions survive both returns or neither.
    [Prove]
    static bool NestedLog(bool releaseParent, bool innerThrows, bool outerThrows)
    {
        var gate = new Lock();
        var monitor = new object();
        gate.Enter();
        try
        {
            Monitor.Enter(monitor);
            try
            {
                if (releaseParent) gate.Exit();
                gate.Enter();
                gate.Enter();
                Monitor.Enter(monitor);
                gate.Exit();
                if (innerThrows) Reject();
            }
            catch (ArgumentException) { }
            if (!Monitor.IsEntered(monitor)) return false;
            if (outerThrows) Reject();
        }
        catch (ArgumentException) { }
        if (!outerThrows) Monitor.Exit(monitor);
        if (!releaseParent) gate.Exit();
        bool kept = !innerThrows && !outerThrows;
        if (gate.IsHeldByCurrentThread != kept || Monitor.IsEntered(monitor) != kept) return false;
        if (kept)
        {
            Monitor.Exit(monitor);
            gate.Exit();
        }
        return !gate.IsHeldByCurrentThread && !Monitor.IsEntered(monitor);
    }

    [ProveFails("returns false")]
    static bool WrongTransfer()
    {
        var gate = new Lock();
        try
        {
            try { gate.Enter(); }
            catch (ArgumentException) { return false; }
            Reject();
        }
        catch (ArgumentException) { return gate.IsHeldByCurrentThread; }
        return false;
    }

    [ProveFails("returns false")]
    static bool WrongLockDepth()
    {
        var gate = new Lock();
        gate.Enter();
        try { gate.Enter(); Reject(); }
        catch (ArgumentException) { gate.Exit(); }
        return gate.IsHeldByCurrentThread;
    }

    [ProveFails("exits an unheld Zero lock")]
    static bool ExtraExit()
    {
        var gate = new Lock();
        try { gate.Enter(); Reject(); }
        catch (ArgumentException) { gate.Exit(); }
        return true;
    }

    [Prove]
    static bool DictionaryLookup(int key, int value)
    {
        var table = new ConcurrentDictionary<int, int>();
        table[42] = value;
        try { return table[key] == value && key == 42; }
        catch (KeyNotFoundException) { return key != 42 && table.Count == 1; }
    }

    [ProveFails("returns false")]
    static bool WrongDictionaryLookup(int key)
    {
        var table = new ConcurrentDictionary<int, int>();
        table[42] = 0;
        try { _ = table[key]; return false; }
        catch (KeyNotFoundException) { return true; }
    }

    [Prove]
    static bool FiberRecovery(int key)
    {
        var gate = new Lock();
        var table = new ConcurrentDictionary<int, int>();
        gate.Enter();
        try
        {
            gate.Enter();
            lock (new object()) { _ = table[key]; }
            return false;
        }
        catch (KeyNotFoundException)
        {
            if (!gate.IsHeldByCurrentThread) return false;
        }
        gate.Exit();
        if (gate.IsHeldByCurrentThread) return false;
        int count = -1;
        Fiber.Spawn(0, _ => count = table.Count);
        Fiber.Run();
        return count == 0;
    }

    [Prove]
    static bool FiberWrite(int input, bool run)
    {
        int result = -1;
        if (run)
        {
            Fiber.Spawn(input, n => { if (n >= 0) result = n; });
            Fiber.Run();
        }
        return result == (run && input >= 0 ? input : -1);
    }

    [ProveFails("returns false")]
    static bool WrongFiberCount()
    {
        var table = new ConcurrentDictionary<int, int>();
        table[1] = 5;
        int count = 0;
        Fiber.Spawn(0, _ => count = table.Count);
        Fiber.Run();
        return count == 0;
    }

    [ProveFails("skipped: requires a single Zero fiber")]
    static bool MultipleFibers()
    {
        int result = -1;
        Fiber.Spawn(1, n => result = n);
        Fiber.Spawn(2, n => result = n);
        Fiber.Run();
        return result == 2;
    }

    static int TemporaryLength() => new int[7].Length;

    static nint ScratchAddress()
    {
        nint address = 0;
        Arena.Scratch(ref address, static (scoped ScratchScope s, ref nint result) =>
        {
            var block = s.AllocSpan<byte>(1);
            // Only compare the numeric addresses after the callbacks.
            unsafe { result = (nint)Unsafe.AsPointer(ref block[0]); }
        });
        return address;
    }

    [Prove]
    static bool ScratchRecovery()
    {
        nint before = ScratchAddress();
        try
        {
            Arena.Scratch(static s => { s.AllocSpan<byte>(1000); throw new ArgumentNullException("x"); });
            return false;
        }
        catch (ArgumentException) { }
        try
        {
            Arena.ScratchOnStack(4096, static s => { s.AllocSpan<byte>(1000); throw new ArgumentNullException("x"); });
            return false;
        }
        catch (ArgumentException) { }
        return ScratchAddress() == before || Arena.PageProtection != PageProtection.None;
    }

    [ProveFails("returns false")]
    static bool WrongScratchAddress() => ScratchAddress() != ScratchAddress();

    static int FreshByte()
    {
        int value = -1;
        Arena.Scratch(ref value, static (scoped ScratchScope s, ref int result) =>
        {
            result = s.AllocSpan<byte>(1)[0];
        });
        return value;
    }

    static int BoundsFailure() => (new int[1])[2];

    static void ThreadFailure()
    {
        Arena.Scratch(static s =>
        {
            s.AllocSpan<byte>(1)[0] = 42;
            _ = Temporary.Run(BoundsFailure);
        });
    }

    static void StackFailure()
    {
        Arena.ScratchOnStack(4096, static s =>
        {
            s.AllocSpan<byte>(1)[0] = 42;
            _ = Temporary.Run(BoundsFailure);
        });
    }

    [Prove]
    static bool ColdScratch()
    {
        try
        {
            Arena.Scratch(static s =>
            {
                s.AllocSpan<byte>(1)[0] = 42;
                throw new ArgumentNullException("x");
            });
            return false;
        }
        catch (ArgumentException) { return FreshByte() == 0; }
    }

    [Prove]
    static bool MixedRecovery(bool onStack)
    {
        nint before = ScratchAddress();
        IndexOutOfRangeException saved;
        try
        {
            if (onStack) StackFailure();
            else ThreadFailure();
            return false;
        }
        catch (IndexOutOfRangeException e) { saved = e; }
        if (!Arena.DebugChecks && Arena.PageProtection == PageProtection.None &&
            Temporary.AsyncHandler.RetainedCapacity == 0) return false;
        return Temporary.Run(TemporaryLength) == 7 && saved.Message != null && FreshByte() == 0 &&
            (ScratchAddress() == before || Arena.PageProtection != PageProtection.None);
    }

    static bool ArenaHistories()
    {
        if (!ColdScratch()) return false;
        for (int i = 0; i < 32; ++i)
            if (!MixedRecovery((i & 1) == 0) || !ScratchState(i)) return false;
        return true;
    }

    [Prove]
    static bool ScratchState(int value)
    {
        int result = value;
        Arena.ScratchOnStack(4096, ref result, static (scoped ScratchScope s, ref int n) =>
        {
            Span<byte> bytes = s.AllocSpan<byte>(2);
            bytes[0] = (byte)n;
            n = bytes[0] + bytes[1];
        });
        return result == (value & 255);
    }

    [ProveFails("returns false")]
    static bool WrongScratchState(int value)
    {
        int result = value;
        Arena.Scratch(ref result, static (scoped ScratchScope s, ref int n) => { n = s.AllocSpan<byte>(1)[0]; });
        return result == value;
    }

    [ProveFails("skipped: scratch requires one positive byte allocation")]
    static bool TooLargeForScratch()
    {
        Arena.ScratchOnStack(4096, static s => { s.AllocSpan<byte>(5000); });
        return true;
    }

    [Prove]
    static bool LocalMessage()
    {
        try { _ = BoundsFailure(); return false; }
        catch (IndexOutOfRangeException e) { return e.Message != null; }
    }

    [Prove]
    static bool SavedMessage()
    {
        IndexOutOfRangeException saved;
        try { _ = Temporary.Run(static () => (new int[1])[2]); return false; }
        catch (IndexOutOfRangeException e) { saved = e; }
        _ = Temporary.Run(TemporaryLength);
        return saved.Message != null;
    }

    [ProveFails("returns false")]
    static bool WrongMessage()
    {
        try { _ = Temporary.Run(static () => (new int[1])[2]); return true; }
        catch (IndexOutOfRangeException e) { return e.Message == null; }
    }

    [Prove]
    static bool IdleAfterThrow()
    {
        try { _ = Temporary.Run(static () => (new int[1])[2]); return false; }
        catch (IndexOutOfRangeException) { }
        return PoolReady();
    }

    static bool PoolReady() => Arena.DebugChecks || Arena.PageProtection != PageProtection.None ||
        Temporary.AsyncHandler.RetainedCapacity > 0;

    [Prove]
    static bool IdleAfterReturn()
    {
        _ = Temporary.Run(TemporaryLength);
        return PoolReady();
    }

    [ProveFails("returns false")]
    static bool WrongScratchPool()
    {
        _ = FreshByte();
        return Arena.DebugChecks || Arena.PageProtection != PageProtection.None ||
            Temporary.AsyncHandler.RetainedCapacity > 0;
    }

    [ProveFails("returns false")]
    static bool WrongIdleBranch(bool run)
    {
        if (run) _ = Temporary.Run(TemporaryLength);
        return Arena.DebugChecks || Arena.PageProtection != PageProtection.None ||
            Temporary.AsyncHandler.RetainedCapacity > 0;
    }

    [ProveFails("returns false")]
    static bool WrongGuardedPool()
    {
        _ = Temporary.Run(TemporaryLength);
        return Temporary.AsyncHandler.RetainedCapacity > 0;
    }

    [Prove]
    static bool TemporaryIndex(int index)
    {
        try { return Temporary.Run(() => (new int[1])[index]) == 0 && index == 0; }
        catch (IndexOutOfRangeException) { return index != 0; }
    }

    [Prove]
    static bool TemporaryRecovery(int input)
    {
        int saved = 0;
        try
        {
            saved = input;
            _ = Temporary.Run(static () => (new int[1])[2]);
            return false;
        }
        catch (ArgumentException) { return false; }
        catch (IndexOutOfRangeException)
        {
            return saved == input && Temporary.Run(TemporaryLength) == 7;
        }
    }

    [ProveFails("returns false")]
    static bool WrongTemporaryCatch()
    {
        try { return Temporary.Run(static () => (new int[1])[2]) == 0; }
        catch (IndexOutOfRangeException) { return false; }
    }

    [ProveFails("returns false")]
    static bool WrongTemporaryResult()
    {
        try { return Temporary.Run(static () => new int[7].Length) == 0; }
        catch (Exception) { return true; }
    }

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

// The root array queues all nodes before the first node is visited. Its
// second half repeats the keys after any resizes. Every node has a cycle
// and a shared edge, so a missed visit leaves a reference into the source.
static class GraphCopies
{
    sealed class Node
    {
        public int Id;
        public Node Next;
        public Node Shared;
    }

    static bool Check(int count)
    {
        unsafe
        {
            Arena source = Arena.Create(), destination = Arena.Create();
            var build = source.AllocateObjectsHere();
            var nodes = new Node[2 * count];
            for (int i = 0; i < count; ++i)
                nodes[i] = nodes[i + count] = new Node { Id = i };
            for (int i = 0; i < count; ++i)
            {
                nodes[i].Next = nodes[(i + 1) % count];
                nodes[i].Shared = nodes[0];
            }
            build.Dispose();

            var target = destination.AllocateObjectsHere();
            var copy = source.CopyOut(nodes);
            target.Dispose();
            // The source consists solely of the reachable array and nodes.
            // Equal byte counts also detect extra, unreachable allocations.
            bool ok = source.Used == destination.Used && copy != nodes && copy.Length == nodes.Length;
            for (int i = 0; ok && i < count; ++i)
                ok = copy[i] != null && copy[i] != nodes[i] && copy[i].Id == i &&
                    copy[i] == copy[i + count] && copy[i].Next == copy[(i + 1) % count] &&
                    copy[i].Shared == copy[0];
            source.Destroy();
            destination.Destroy();
            return ok;
        }
    }

    public static bool Check()
    {
        if (!Check(0) || !Check(1)) return false;
        // The root counts as a map entry. Pending grows on node 65.
        for (int boundary = 32; boundary <= 512; boundary *= 2)
            for (int count = boundary - 2; count <= boundary + 1; ++count)
                if (!Check(count)) return false;
        return true;
    }
}

// Native differential check. Model each lock by its depth and the smallest
// depth reached since each try began. An exception restores that minimum,
// including any explicit exits across marks. No acquisition log is used.
static class LockHistories
{
    sealed class Depth
    {
        public int Current, Outer, Inner;
        public void Exit()
        {
            Current--;
            if (Outer > Current) Outer = Current;
            if (Inner > Current) Inner = Current;
        }
    }

    static bool History(int commands, int count, int outcomes)
    {
        var gate = new Lock();
        var monitor = new object();
        var a = new Depth();
        var b = new Depth();
        gate.Enter();
        a.Current = a.Outer = 1;
        try
        {
            Monitor.Enter(monitor);
            b.Current = 1;
            a.Inner = b.Inner = 1;
            try
            {
                for (int i = 0; i < count; i++, commands >>= 2)
                {
                    switch (commands & 3)
                    {
                        case 0: gate.Enter(); a.Current++; break;
                        case 1: Monitor.Enter(monitor); b.Current++; break;
                        case 2: if (a.Current > 0) { gate.Exit(); a.Exit(); } break;
                        case 3: if (b.Current > 0) { Monitor.Exit(monitor); b.Exit(); } break;
                    }
                }
                if ((outcomes & 1) != 0) throw new ArgumentException();
            }
            catch (ArgumentException) { a.Current = a.Inner; b.Current = b.Inner; }
            if (gate.IsHeldByCurrentThread != (a.Current > 0) || Monitor.IsEntered(monitor) != (b.Current > 0))
                return false;
            if ((outcomes & 2) != 0) throw new ArgumentException();
        }
        catch (ArgumentException) { a.Current = a.Outer; b.Current = b.Outer; }
        // Drain exactly the predicted depth. A Boolean ownership check alone
        // could miss a leaked recursive acquisition.
        while (a.Current-- > 0)
        {
            if (!gate.IsHeldByCurrentThread) return false;
            gate.Exit();
        }
        while (b.Current-- > 0)
        {
            if (!Monitor.IsEntered(monitor)) return false;
            Monitor.Exit(monitor);
        }
        return !gate.IsHeldByCurrentThread && !Monitor.IsEntered(monitor);
    }

    public static bool Check()
    {
        for (int outcomes = 0; outcomes < 4; outcomes++)
        {
            for (int commands = 0; commands < 1024; commands++)
                if (!History(commands, 5, outcomes)) return false;
            // Four inline slots, eight more, then a second growth. Remove
            // a non-tail entry after growing and transfer into a nonempty log.
            if (!History(0x20000001, 15, outcomes) || !History(0x30000001, 15, outcomes))
                return false;
        }
        return true;
    }
}
