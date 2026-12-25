using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed record ZeroResources
{
    public Closure? Worker { get; init; }
    public ImmutableDictionary<(Closure, string), Val> Writes { get; init; } = ImmutableDictionary<(Closure, string), Val>.Empty;
    public ImmutableList<(int Id, ZeroCall? Owner)> Locks { get; init; } = [];
}

sealed partial class Proof
{
    bool CleanupCallback(Callee c) => (ZeroTemporaryRun(c) || ZeroScratch(c)) && ZeroLibrary(c);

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

    string TargetOf(MethodRef method, Instruction x) =>
        world.Resolve(method.M, MetadataTokens.EntityHandle(x.Operand)).Key;

    void RunCleanup(Callee call, Frame f, State st, int next, Action<State> add)
    {
        if (ZeroScratch(call))
        {
            if (_scratch != null && call.Key == ScratchRef && call.MethodArgs is ["IntPtr"])
                throw new Unsupported("nested Zero scratch address probe");
            var scratch = ScratchTarget(call, st, f);
            _scratch = scratch;
            try { Execute(scratch.Body, scratch.Args, false); }
            finally { _scratch = null; }
            return;
        }

        var callback = st.Stack[^1];
        st.Stack.RemoveAt(st.Stack.Count - 1);
        if (TemporaryTarget(call, callback, f) is not { } target)
        {
            ExceptionCheck(st, Cond.False, "System.ArgumentNullException", "passes null to Temporary.Run", f, st.Pc);
            return;
        }
        if (world.Types.GetValueOrDefault("Arena/TemporaryPool")?.M == call.RequireDefinition().M)
        {
            NativeContract(f, st, "Zero temporary cleanup contract",
                world.ZeroPromotionOom
                    ? "Pool allocation and cleanup succeed. Guard settings stay fixed. An unguarded round retains capacity without competing borrowers."
                    : "Ordinary execution with successful allocation and stable guard settings. A throw promotes the exception before pool return. An unguarded round leaves nonzero idle capacity without competing borrowers.");
            BeginArena(st, temporary: true);
        }
        _temporaryDepth++;
        try { Execute(target.Body.RequireDefinition(), target.Args, true); }
        finally { _temporaryDepth--; }

        void Execute(MethodRef body, Val[] args, bool returnsValue)
        {
            foreach (var ret in Run(body, args, [], st.Path, st.Mem, checks: f.ChecksAt(st.Pc), inline: true))
            {
                CheckCallbackResources(ret.Zero);
                var resume = st.Fork(next, ret.Path);
                resume.Mem = ret.Mem;
                if (returnsValue)
                {
                    var slot = SlotOf(call.MethodArgs[0]);
                    var result = StoreTo(ret.RequireValue(), slot);
                    resume.Stack.Add(f.NoOverflow ? TypedInteger(result, slot) : result);
                }
                add(resume);
            }
        }
    }

    static void CheckCallbackResources(ZeroFrame? frame)
    {
        // Restoring caller locals must never discard effects of a private
        // callback frame. A callback without a frame has no such effects.
        if (frame?.Resources is { } resources &&
            (resources.Locks.Count != 0 || resources.Writes.Count != 0))
            throw new Unsupported("Zero cleanup callback changed native resources");
    }

    // ZeroCore supplies a literal when _message is null. Follow just a
    // null test, never synthesize message text or identity. An override
    // or a different getter implementation needs a separate model.
    bool ZeroMessageTest(Callee call, string source, ref BlobReader il, out Val result)
    {
        result = Smt.Const(1, 32);
        if (!call.HasThis ||
            !ZeroLoanMember(call, "System.Private.CoreLib") || call.Def is not { } getter ||
            world.Types.GetValueOrDefault(source)?.M != getter.M || Override(call, source).Def != getter)
            return false;
        var core = getter.M;
        var body = core.Pe.GetMethodBody(core.R.GetMethodDefinition(getter.H).RelativeVirtualAddress);
        if (!body.ExceptionRegions.IsEmpty ||
            Instructions(new Frame { Method = getter, Il = body.GetILReader() }, false) is not
            [
                { Code: ILOpCode.Ldarg_0 }, { Code: ILOpCode.Ldfld } field, { Code: ILOpCode.Dup },
                { Code: ILOpCode.Brtrue_s or ILOpCode.Brtrue } branch, { Code: ILOpCode.Pop },
                { Code: ILOpCode.Ldstr }, { Code: ILOpCode.Ret } ret
            ] || branch.Target != ret.Pc || FieldName(core, field.Operand) != "System.Exception::_message")
            return false;
        var test = il;
        if (test.RemainingBytes == 0) return false;
        var next = (ILOpCode)test.ReadByte();
        if (next is ILOpCode.Brtrue_s or ILOpCode.Brtrue or ILOpCode.Brfalse_s or ILOpCode.Brfalse) return true;
        if (next != ILOpCode.Ldnull || test.RemainingBytes < 2 || test.ReadByte() != 0xfe) return false;
        var comparison = (ILOpCode)(0xfe00 | test.ReadByte());
        if (comparison is not (ILOpCode.Ceq or ILOpCode.Cgt_un)) return false;
        result = Smt.Const(comparison == ILOpCode.Ceq ? 0UL : 1UL, 32);
        il = test;
        return true;
    }

    bool CleanupInstruction(Callee c, Frame f, State st, ILOpCode code, ref BlobReader il)
    {
        if (NativeLockInstruction(c, f, st, code)) return true;
        if (code != Callvirt || c.Key != "System.Exception::get_Message()String" ||
            st.Stack[^1].CaughtType is not { Length: > 0 } thrown) return false;
        if (!ZeroMessageTest(c, thrown, ref il, out var value))
            throw new Unsupported("unrecognized Zero exception message test");
        NativeContract(f, st, "live Zero exception contract",
            "Native recovery preserves the caught object and its message across cleanup.");
        st.Stack[^1] = value;
        return true;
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
