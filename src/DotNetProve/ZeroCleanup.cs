using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed record ZeroResources(bool Returned = false)
{
    public Closure? Worker { get; init; }
    public ImmutableDictionary<(Closure, string), Val> Writes { get; init; } = ImmutableDictionary<(Closure, string), Val>.Empty;
    public ImmutableList<(int Id, ZeroCall? Owner)> Locks { get; init; } = [];
}

sealed partial class Proof
{
    const string TemporaryValueRun = "Temporary::Run(System.Func`1<!!0>)!!0`1";
    const string ScratchRun = "Arena::Scratch(ScratchAction)Void";
    const string StackRun = "Arena::ScratchOnStack(Int32,ScratchAction)Void";
    const string ScratchRef = "Arena::Scratch(!!0&,ScratchAction`1<!!0>)Void`1";

    bool CleanupCallback(Callee c) =>
        (c.Key == TemporaryValueRun && c.MethodArgs is ["Int32"] ||
         c.Key is ScratchRun or StackRun || c.Key == ScratchRef && c.MethodArgs is ["IntPtr"])
        && !c.HasThis && ZeroLibrary(c);

    bool ZeroLibrary(Callee c) => ZeroLoanMember(c, "BflatLib") &&
        c.Def!.M == world.Types.GetValueOrDefault("Catch")?.M;

    // Native memory and scheduling are outside the IL model. Keep these
    // premises visible to text and JSON callers and --require-unconditional.
    void NativeContract(Frame f, State st, string clause, string message)
    {
        if (_quiet != 0 || _constructing != 0 || _indices.Count != 0 || _concurrent != null ||
            _loopMethods.Contains(f.Method) || f.NoAlloc || _purity != null || _deterministic)
            throw new Unsupported("native resource contracts require a sequential check");
        RequireCleanupHooks();
        var site = new TrustedAssume(f.Method, st.Pc, message, Clause: clause) { Native = true };
        var path = _s.Or(_assumes.GetValueOrDefault(site, (Cond.False, Cond.False)).Item1, st.Path);
        _assumes[site] = (path, path);
    }

    List<Instruction> CleanupBody(MethodRef method)
    {
        int rva = method.M.R.GetMethodDefinition(method.H).RelativeVirtualAddress;
        if (rva != 0 && Instructions(new Frame { Method = method, Il = method.M.Pe.GetMethodBody(rva).GetILReader() },
                annotated: false) is { } code) return code;
        throw new Unsupported("unrecognized resource helper " + method.Key);
    }

    static bool DisposesOnReturn(MethodRef method, Instruction first, Instruction handler, Instruction done)
    {
        var m = method.M;
        var body = m.Pe.GetMethodBody(m.R.GetMethodDefinition(method.H).RelativeVirtualAddress);
        return body.ExceptionRegions is [{ Kind: ExceptionRegionKind.Finally } region] &&
            region.TryOffset == first.Pc && region.TryOffset + region.TryLength == handler.Pc &&
            region.HandlerOffset == handler.Pc && region.HandlerOffset + region.HandlerLength == done.Pc;
    }

    string TargetOf(MethodRef method, Instruction x) =>
        world.Resolve(method.M, MetadataTokens.EntityHandle(x.Operand)).Key;

    int _temporaryDepth;

    void RunCleanup(Callee c, Frame f, State st, int next, Action<State> add)
    {
        if (st.Stack[^1].Del is not { } d || d.Fn.M != world.Specs)
            throw new Unsupported("unknown native cleanup callback");
        st.Stack.RemoveAt(st.Stack.Count - 1);
        if (c.Key != TemporaryValueRun)
        {
            RunScratch(c, d, f, st, next, add);
            return;
        }
        var method = c.Def!;
        var code = CleanupBody(method);
        if (st.Zero == null || code is not [
            { Code: Ldarg_0 }, { Code: Ldstr }, { Code: Call } check, { Code: Call } open, { Code: Stloc_0 },
            { Code: Ldarg_0 }, { Code: Callvirt } invoke, { Code: Stloc_1 }, { Code: Leave_s } leave,
            { Code: Ldloca_s, Operand: 0 }, { Code: Call } dispose, { Code: Endfinally }, { Code: Ldloc_1 } result, { Code: Ret }]
            || !DisposesOnReturn(method, code[5], code[9], result) || leave.Target != result.Pc || Short(TargetOf(method, check)) != "System.ArgumentNullException::ThrowIfNull"
            || TargetOf(method, open) != "Temporary::Open()Temporary/Scope"
            || Short(TargetOf(method, invoke)) != "System.Func`1::Invoke"
            || TargetOf(method, dispose) != "Temporary/Scope::Dispose()Void"
            || !d.Fn.Key.EndsWith("()Int32", StringComparison.Ordinal))
            throw new Unsupported("unrecognized Temporary.Run callback or wrapper");
        NativeContract(f, st, "Zero temporary cleanup contract",
            world.ZeroPromotionOom
                ? "Pool allocation and cleanup succeed. Guard settings stay fixed. An unguarded round retains capacity without competing borrowers."
                : "Ordinary execution with successful allocation and stable guard settings. A throw promotes the exception before pool return. An unguarded round leaves nonzero idle capacity without competing borrowers.");
        CheckTemporaryCleanup(method.M);
        var frame = st.Zero with { Resources = (st.Zero.Resources ?? new()) with { Returned = true } };
        if (_catchSite?.Region is { } active && ReferenceEquals(active.Current, st.Zero)) active.Current = frame;
        _temporaryDepth++;
        try
        {
            foreach (var ret in Run(d.Fn, DelegateArgs(d), [], st.Path, st.Mem, checks: f.ChecksAt(st.Pc), inline: true))
            {
                CheckCallbackResources(ret.Zero);
                var resume = st.Fork(next, ret.Path);
                resume.Mem = ret.Mem;
                resume.Zero = frame;
                resume.Stack.Add(ret.RequireValue());
                add(resume);
            }
        }
        finally { _temporaryDepth--; }
    }

    static readonly Val ScratchToken = new("scratch scope", 0, null);
    readonly Dictionary<int, Val> _scratchBases = [];
    int _scratchSamples;
    int _scratchDepth;

    // The SDK loads the scope and optional state from the same arguments
    // that it received. The finally must close the thread and mark (or
    // previous buffer) just opened, including the exact leave target.
    bool ScratchWrapper(MethodRef method, bool buffer, bool state)
    {
        var m = method.M;
        var body = m.Pe.GetMethodBody(m.R.GetMethodDefinition(method.H).RelativeVirtualAddress);
        if (body.ExceptionRegions is not [{ Kind: ExceptionRegionKind.Finally } region] ||
            Instructions(new Frame { Method = method, Il = body.GetILReader() }, true) is not { } code)
            return false;
        int start = code.FindIndex(x => x.Pc == region.TryOffset);
        if (start < 0) return false;
        if (buffer)
        {
            if (code[..start] is not [
                { Code: Ldarg_0 }, { Code: Call, Call: "Arena::StackBytes(Int32)Int32" }, { Code: Stloc_0 },
                { Code: Ldloc_0 }, { Code: Conv_u }, { Code: Localloc }, { Code: Ldloc_0 },
                { Code: Newobj, Call: "System.Span`1::.ctor(Void*,Int32)Void" },
                { Code: Ldloca_s, Operand: 2 }, { Code: Call, Call: "Arena::EnterBuffer(System.Span`1<Byte>,Void*&)ScratchThread*" },
                { Code: Stloc_1 }]) return false;
        }
        else if (code[..start] is not [{ Code: Ldloca_s, Operand: 1 },
            { Code: Call, Call: "Arena::EnterScratch(Arena/Mark&)ScratchThread*" }, { Code: Stloc_0 }]) return false;
        int thread = buffer ? 1 : 0;
        int invoke = start + (state ? 4 : 3);
        if (code.Count <= invoke || code[start].Argument != thread + (state ? 1 : 0) ||
            !code[start + 1].LoadsLocal || code[start + 1].Local != thread ||
            code[start + 2] is not { Code: Newobj, Call: "ScratchScope::.ctor(ScratchThread*)Void" } ||
            state && code[start + 3].Argument != thread ||
            code[invoke..] is not [
                { Code: Callvirt } action, { Code: Leave_s or Leave } leave,
                { LoadsLocal: true } released, { LoadsLocal: true } mark,
                { Code: Call } close, { Code: Endfinally }, { Code: Ret } ret]) return false;
        var target = world.Resolve(m, MetadataTokens.EntityHandle(action.Operand));
        return target.HasThis && target.Def?.M == m &&
            (state ? action.Call == "ScratchAction`1::Invoke(ScratchScope,!0&)Void" && target.TypeArgs is ["!!0"]
                   : action.Call == "ScratchAction::Invoke(ScratchScope)Void") &&
            released.Local == thread && mark.Local == thread + 1 &&
            close.Call == (buffer ? "Arena::LeaveBuffer(ScratchThread*,Void*)Void" : "Arena::LeaveScratch(ScratchThread*,Arena/Mark)Void") &&
            region.TryOffset == code[start].Pc && region.TryLength == released.Pc - region.TryOffset &&
            region.HandlerOffset == released.Pc && region.HandlerLength == ret.Pc - released.Pc && leave.Target == ret.Pc;
    }

    void RunScratch(Callee c, DelegateV d, Frame f, State st, int next, Action<State> add)
    {
        var method = c.Def!;
        bool buffer = c.Key == StackRun, probe = c.Key == ScratchRef;
        if (!ScratchWrapper(method, buffer, probe) ||
            !d.Fn.Key.EndsWith(probe ? "(ScratchScope,IntPtr&)Void" : "(ScratchScope)Void", StringComparison.Ordinal))
            throw new Unsupported("unrecognized Zero scratch wrapper " + method.Key);
        if (buffer)
        {
            if (st.Stack[^1].K is not (> 0 and <= int.MaxValue)) throw new Unsupported("unknown scratch buffer size");
            st.Stack.RemoveAt(st.Stack.Count - 1);
        }
        NativeContract(f, st, "Zero scratch contract",
            "Sufficient space, one thread, no interference. Scratch restores cursor, depth and buffer. Equal unguarded rounds reuse the same first allocation.");
        CheckScratchCleanup(method.M);
        if (probe)
        {
            // A nested call starts at the live cursor, possibly in a stack
            // buffer. Only outermost probes can use the round's base.
            if (_scratchDepth != 0)
                throw new Unsupported("nested Zero scratch address probe");
            // Observe only the first byte allocation and a constant in-range offset.
            // The base is symbolic and need not repeat when guard pages are on.
            if (st.Stack[^1].Ref is not { } address || CleanupBody(d.Fn) is not [
                { Code: Ldarga_s } scope, var size, { Code: Call } alloc, { Code: Stloc_0 },
                var dest, { Code: Ldloca_s, Operand: 0 }, var offset, { Code: Call } item,
                { Code: Call } pointer, { Code: Stind_i }, { Code: Ret }] ||
                scope.Operand != (d.Target == null ? 0 : 1) || dest.Argument != scope.Operand + 1 ||
                IntLiteral(size) is not > 0 || IntLiteral(offset) is not int index || index < 0 || index >= IntLiteral(size) ||
                !ByteAllocation(d.Fn, alloc) || Short(TargetOf(d.Fn, item)) != "System.Span`1::get_Item" ||
                Short(TargetOf(d.Fn, pointer)) != "System.Runtime.CompilerServices.Unsafe::AsPointer")
                throw new Unsupported("unsupported scratch address observation");
            st.Stack.RemoveAt(st.Stack.Count - 1);
            _zeroPages ??= _s.Fresh("zeroPages", 32);
            int length = IntLiteral(size)!.Value;
            if (!_scratchBases.TryGetValue(length, out var start))
                _scratchBases.Add(length, start = _s.Fresh("zeroScratch" + length, nativeWidth));
            var origin = _s.Ite(_s.NonZero(_zeroPages), _s.Fresh("zeroGuarded" + _scratchSamples++, nativeWidth), start);
            Store(st, address, _s.Binary("bvadd", origin, Smt.Const((ulong)index, nativeWidth)), nativeWidth / 8, f, st.Pc);
            st.Pc = next;
            add(st);
            return;
        }
        // Run explores the synchronous callback and its helpers before
        // returning. Restore the depth on throws and unsupported paths too.
        _scratchDepth++;
        try
        {
            foreach (var ret in Run(d.Fn, DelegateArgs(d, ScratchToken), [], st.Path, st.Mem, checks: f.ChecksAt(st.Pc), inline: true))
            {
                CheckCallbackResources(ret.Zero);
                var resume = st.Fork(next, ret.Path);
                resume.Mem = ret.Mem;
                add(resume);
            }
        }
        finally { _scratchDepth--; }
    }

    static void CheckCallbackResources(ZeroFrame? frame)
    {
        // Restoring caller locals must never discard effects of a private
        // callback frame. A callback without a frame has no such effects.
        if (frame?.Resources is { } resources &&
            (resources.Locks.Count != 0 || resources.Writes.Count != 0 || resources.Returned))
            throw new Unsupported("Zero cleanup callback changed native resources");
    }

    bool ByteAllocation(MethodRef method, Instruction x)
    {
        var call = world.Resolve(method.M, MetadataTokens.EntityHandle(x.Operand));
        return Short(call.Key) == "ScratchScope::AllocSpan" && call.MethodArgs is ["Byte"] && ZeroLibrary(call);
    }

    // Consume exactly one ignored byte span. Its address cannot escape.
    int ScratchDiscard(MethodRef method, int pc)
    {
        var code = CleanupBody(method);
        int i = code.FindIndex(x => x.Pc == pc);
        if (i < 0 || i + 3 >= code.Count || IntLiteral(code[i + 1]) is not >= 0 ||
            code[i + 2].Code != Call || !ByteAllocation(method, code[i + 2]) || code[i + 3].Code != Pop)
            throw new Unsupported("a scratch allocation used beyond its callback");
        return code[i + 3].End;
    }

    Val? _zeroDebug, _zeroPages;
    int _capacityReads;
    bool CleanupInstruction(Callee c, Frame f, State st, ILOpCode code, ref BlobReader il)
    {
        var stack = st.Stack;
        var frame = st.Zero!;
        if (NativeLockInstruction(c, f, st, code)) return true;
        if (frame.Resources is { Returned: true } && ZeroLibrary(c))
        {
            if (c.Key is DebugGetter or ProtectionGetter or CapacityGetter && !PoolGetter(c.RequireDefinition()))
                throw new Unsupported("unrecognized Zero pool implementation");
            if (c.Key == DebugGetter)
                stack.Add(_zeroDebug ??= _s.FromCond(_s.NonZero(_s.Fresh("zeroDebug", 1))));
            else if (c.Key == ProtectionGetter)
                stack.Add(_zeroPages ??= _s.Fresh("zeroPages", 32));
            else if (c.Key == CapacityGetter)
            {
                var capacity = _s.Fresh("zeroCapacity" + _capacityReads++, nativeWidth);
                _zeroDebug ??= _s.FromCond(_s.NonZero(_s.Fresh("zeroDebug", 1)));
                _zeroPages ??= _s.Fresh("zeroPages", 32);
                var guards = _s.Or(_s.NonZero(_zeroDebug), _s.NonZero(_zeroPages));
                st.Path = _s.And(st.Path, _s.Or(guards, _s.NonZero(capacity)));
                stack.Add(capacity);
            }
            else return false;
            return true;
        }
        if (frame.Resources is { Returned: true } && c.Key == "System.Exception::get_Message()String" &&
            c.Def is { } getter && getter.M == world.Types["System.Object"]?.M &&
            (stack[^1].CaughtType == "System.IndexOutOfRangeException" ||
             world.ZeroPromotionOom && stack[^1].CaughtType == "System.OutOfMemoryException") &&
            il.RemainingBytes > 0 && (ILOpCode)il.ReadByte() is Brtrue or Brtrue_s or Brfalse or Brfalse_s)
        {
            // Only the immediate null test is modeled. The core getter loads
            // the saved string or falls back to a non-null string literal.
            if (CleanupBody(getter) is not [{ Code: Ldarg_0 }, { Code: Ldfld } message, { Code: Dup },
                { Code: Brtrue_s } present, { Code: Pop }, { Code: Ldstr }, { Code: Ret } done] ||
                present.Target != done.Pc || FieldName(getter.M, message.Operand) != "System.Exception::_message")
                throw new Unsupported("unrecognized Zero exception message getter");
            il.Offset--;
            stack[^1] = Smt.Const(1, 32);
            return true;
        }
        return false;
    }

    List<Instruction> ZeroWrapper(Callee call) =>
        ZeroBody(call.RequireDefinition().M, call.Key) ?? throw new Unsupported("unrecognized Zero wrapper " + call.Key);

    // A sequential method without a generated exception frame can also
    // create a dictionary or drain a worker. Give its resources a local owner.
    static void StartResources(Frame f, State st) =>
        st.Zero ??= new(f, "", ImmutableDictionary<int, Val>.Empty, new());

    const string SpawnOne = "Fiber::Spawn(!!0,System.Action`1<!!0>,Int32)Int32`1";

    // Only a single worker immediately drained by Run. No yields, other
    // workers, shared mutable inputs, or schedule exploration.
    void DrainWorker(Callee call, Frame f, State st, BlobReader il, Action<State> add)
    {
        var stack = st.Stack;
        if (ZeroWasm() || call.HasThis || call.MethodArgs is not ["Int32"] || stack.Count < 3 || stack[^1].K != 0 ||
            stack[^2].Del is not { Target.Clo: { } capture } d || d.Fn.M != world.Specs ||
            !d.Fn.Key.EndsWith("(Int32)Void", StringComparison.Ordinal) ||
            il.RemainingBytes < 6 || il.ReadByte() != (byte)Pop || il.ReadByte() != (byte)Call ||
            world.Resolve(f.Method.M, MetadataTokens.EntityHandle(il.ReadInt32())) is not { Key: "Fiber::Run()Void", HasThis: false } drain ||
            !ZeroLibrary(drain) || _catchSite != null || st.Zero == null)
            throw new Unsupported("requires a single Zero fiber immediately followed by Fiber.Run");
        var m = call.RequireDefinition().M;
        if (ZeroWrapper(call) is not [
                { Code: Ldarg_0 }, { Code: Ldarg_1 }, { Code: Ldarg_2 }, { Code: Ldc_i4_1 },
                { Code: Call, Call: "Fiber::StartFiber(!!0,System.Action`1<!!0>,Int32,Boolean)Int32`1" } start, { Code: Ret }] ||
            world.Resolve(m, MetadataTokens.EntityHandle(start.Operand)) is not { HasThis: false, MethodArgs: ["!!0"], Def: { } fn } ||
            fn.M != m || drain.Def?.M != m || ZeroWrapper(drain) is not [
                { Code: Ldnull }, { Code: Call, Call: "Fiber::RunUntil(System.Threading.Tasks.Task)Void" } until, { Code: Ret }] ||
            world.Resolve(m, MetadataTokens.EntityHandle(until.Operand)).Def?.M != m)
            throw new Unsupported("unrecognized Zero fiber wrapper");

        foreach (var x in CleanupBody(d.Fn))
        {
            if (x.Code is Ldarg_0 or Ldarg_1 or Ret or Ldfld or Stfld or Add or Sub or
                >= Br_s and <= Blt_un or >= Ceq and <= Clt_un || IntLiteral(x) != null)
            {
                if (x.Code is >= Br_s and <= Blt_un && x.Target <= x.Pc)
                    throw new Unsupported("loop inside a Zero fiber");
                continue;
            }
            if (x.Code == Callvirt && TargetOf(d.Fn, x) == ZeroCount) continue;
            throw new Unsupported("unsupported operation inside a Zero fiber");
        }
        NativeContract(f, st, "single Zero fiber contract",
            "The scheduler starts empty, can allocate one worker, and drains that worker once to completion.");
        Val input = stack[^3];
        stack.RemoveRange(stack.Count - 3, 3);
        var worker = st.Zero with { Resources = (st.Zero.Resources ?? new()) with { Worker = capture } };
        foreach (var ret in Run(d.Fn, DelegateArgs(d, input), [], st.Path, st.Mem,
            checks: f.ChecksAt(st.Pc), inline: true, regionCall: new(worker)))
        {
            var resume = st.Fork(il.Offset, ret.Path);
            resume.Mem = ret.Mem;
            resume.Zero = st.Zero with { Resources = ret.Zero!.Resources! with { Worker = null } };
            add(resume);
        }
    }

    // The worker may replace scalar fields of its own display class.
    // Never mutate the shared Closure when only one path executes the worker.
    bool WorkerField(Module m, State st, ILOpCode op, ref BlobReader il)
    {
        if (st.Zero?.Resources is not { } state || op is not (Stfld or Ldfld or Ldflda)) return false;
        var stack = st.Stack;
        int count = op == Stfld ? 2 : 1;
        if (stack.Count < count || stack[^count].Clo is not { } capture) return false;
        var peek = il;
        int token = peek.ReadInt32();
        string name = FieldName(m, token);
        var key = (capture, name);
        if (state.Worker == null && !state.Writes.ContainsKey(key)) return false;
        if (op == Ldflda || !name.StartsWith(capture.Type + "::", StringComparison.Ordinal))
            throw new Unsupported("aliased fiber capture");
        if (op == Stfld)
        {
            if (capture != state.Worker || stack[^1].Width != 32 ||
                MetadataTokens.EntityHandle(token) is not { Kind: HandleKind.FieldDefinition } h ||
                m.R.GetFieldDefinition((FieldDefinitionHandle)h).DecodeSignature(new TypeText(m), null) != "Int32")
                throw new Unsupported("non-scalar fiber capture write");
            st.Zero = st.Zero with { Resources = state with { Writes = state.Writes.SetItem(key, stack[^1]) } };
            stack.RemoveRange(stack.Count - 2, 2);
        }
        else if (state.Writes.TryGetValue(key, out var result)) stack[^1] = result;
        else return false;
        il = peek;
        return true;
    }

    readonly Dictionary<int, (string Type, Frame Owner)> _zeroObjects = [];

    Val NativeObject(string type, State st)
    {
        int id = _regions.Count;
        _regions.Add(new(type, Smt.Const(0, 64), IsObject: true, Logical: true,
            Fields: new(type, 0, false, []), Exact: true));
        st.Mem = st.Mem.SetItem(id, ZeroMem());
        _zeroObjects.Add(id, (type, st.Zero!.Owner));
        return new("object", 0, null, Ref: new(id, Smt.Const(0, 64)));
    }

    int ResourceId(State st, Val value, string type)
    {
        if (value.Ref is not { Offset.K: 0 } r || !_zeroObjects.TryGetValue(r.Mem, out var resource) || resource.Type != type)
            throw new Unsupported("unknown Zero resource " + type);
        // Ordinary helpers and cleanup callbacks can receive a reference
        // without receiving its lock history. Missing history cannot show
        // that a lock is free. Reject reads and writes across that boundary.
        if (resource.Owner != st.Zero!.Owner)
            throw new Unsupported("cross-frame Zero resource " + type);
        return r.Mem;
    }

    // Each entry belongs to the recovery point that acquired it, including
    // a recursive entry on an object that was already held by the caller.
    void ChangeLock(State st, int id, bool enter)
    {
        var frame = st.Zero!;
        var state = frame.Resources ?? new();
        var locks = state.Locks;
        var owner = _catchSite?.Region;
        if (enter) locks = locks.Add((id, owner));
        else
        {
            int i = locks.FindLastIndex(l => l.Id == id);
            if (i < 0) throw new Unsupported("leaving an unheld native lock");
            locks = locks.RemoveAt(i);
        }
        st.Zero = frame with { Resources = state with { Locks = locks } };
        if (owner != null && ReferenceEquals(owner.Current, frame)) owner.Current = st.Zero;
    }

    static ZeroFrame UnwindLocks(ZeroFrame frame, ZeroCall owner, ZeroCall? parent, bool failed)
    {
        if (frame.Resources is not { Locks.Count: > 0 } state) return frame;
        var locks = state.Locks;
        for (int i = locks.Count - 1; i >= 0; i--)
            if (locks[i].Owner == owner)
                locks = failed ? locks.RemoveAt(i) : locks.SetItem(i, (locks[i].Id, parent));
        return frame with { Resources = state with { Locks = locks } };
    }

    bool NativeLockInstruction(Callee c, Frame f, State st, ILOpCode code)
    {
        var stack = st.Stack;
        if (code == Newobj && !f.NoAlloc && c.Key == "System.Object::.ctor()Void" && ZeroLoanMember(c, "System.Private.CoreLib"))
        {
            stack.Add(NativeObject("System.Object", st));
            return true;
        }
        if (!ZeroLibrary(c)) return false;
        if (code == Newobj && c.Key == ZeroLockType + "::.ctor()Void")
        {
            if (!FreshLockCtor(c.RequireDefinition().M)) throw new Unsupported("unrecognized Zero lock constructor");
            NativeContract(f, st, "Zero lock contract",
                "Fresh uncontended locks. Each recovery point unwinds its own abandoned entries.");
            stack.Add(NativeObject(ZeroLockType, st));
            return true;
        }
        if (c.Key is TakeLock or LeaveLock or HoldsLock or EnterLock or ExitLock or IsEntered)
        {
            if (!LockWrapper(c)) throw new Unsupported("unrecognized Zero lock wrapper " + c.Key);
            int id = ResourceId(st, stack[^1], c.HasThis ? ZeroLockType : "System.Object");
            stack.RemoveAt(stack.Count - 1);
            if (!c.HasThis)
                NativeContract(f, st, "Zero monitor contract", "An uncontended monitor tracks entries for the current thread.");
            bool held = st.Zero!.Resources?.Locks.Any(l => l.Id == id) == true;
            if (c.Key is HoldsLock or IsEntered)
                stack.Add(Smt.Const(held ? 1UL : 0UL, 32));
            else if (!held && c.Key is LeaveLock or ExitLock)
            {
                Oblige(st, Cond.False, "exits an unheld Zero lock", f.Method, st.Pc);
                st.Path = Cond.False;
            }
            else ChangeLock(st, id, c.Key is TakeLock or EnterLock);
            return true;
        }
        return code != Newobj && ZeroDictionaryMember(c, st, f);
    }

    // Consume the compiler's ref flag only as the adjacent Monitor.Enter
    // argument. It cannot escape as a general pointer to the frame.
    bool EnterNativeMonitor(Module m, Frame f, State st, int token, ref BlobReader il)
    {
        var peek = il;
        if (peek.RemainingBytes < 5 || peek.ReadByte() != (byte)Call || st.Stack.Count < 2) return false;
        var call = world.Resolve(m, MetadataTokens.EntityHandle(peek.ReadInt32()));
        if (call.Key != EnterTaken || !ZeroLibrary(call)) return false;
        if (!LockWrapper(call)) throw new Unsupported("unrecognized Zero monitor wrapper");
        if (st.Zero!.Fields.GetValueOrDefault(token)?.K != 0)
            throw new Unsupported("Monitor.Enter requires a clear flag");
        NativeContract(f, st, "Zero monitor contract", "An uncontended monitor sets the flag and records the acquisition.");
        ChangeLock(st, ResourceId(st, st.Stack[^2], "System.Object"), true);
        st.Zero = st.Zero with { Fields = st.Zero.Fields.SetItem(token, Smt.Const(1, 32)) };
        st.Stack.RemoveRange(st.Stack.Count - 2, 2);
        il = peek;
        return true;
    }
}
