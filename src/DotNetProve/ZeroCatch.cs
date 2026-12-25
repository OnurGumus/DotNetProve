using System.Collections.Immutable;
using System.Reflection.Metadata;

sealed partial class Proof
{
    const string CatchAsync = "Catch::RunAsync(System.Func`1<System.Threading.Tasks.Task>)System.Threading.Tasks.Task`1<System.Exception>";
    const string CatchAction = "Catch::Run(System.Action)System.Exception";
    const string CatchFunc = "Catch::Run(System.Func`1<!!0>,!!0&)System.Exception`1";
    const string CatchState = "Catch::Run(!!0&,CatchAction`1<!!0>)System.Exception`1";

    // The SDK references BflatLib on ZeroCore. On .NET, it either references
    // ZeroLib or compiles the SDK source directly into the C# application.
    bool ZeroRun(Callee call, bool region = false)
    {
        if (call.HasThis || (region ? call.Key != ProtectRegion : call.Key is not (CatchAction or CatchFunc or CatchState or CatchAsync))
            || call.Def is not { } method) return false;
        Module m = method.M;
        if (call.ReferencedAssembly is { } assembly)
        {
            if (assembly != m.R.GetString(m.R.GetAssemblyDefinition().Name)
                || (UsesZeroCore() ? assembly != "BflatLib" : assembly is not ("ZeroLib" or "ZeroLib.Net")))
                return false;
        }
        else if (UsesZeroCore() || m != world.Specs || world.ZeroDotnetDirectory is not { Length: > 0 } dir
            || !Path.EndsInDirectorySeparator(dir) || call.Key != CatchAsync && !m.IsZeroLibraryMethod(method.H, dir))
            return false;

        // Require the SDK's trampoline implementation, not just the public name.
        if (region)
            return UsesZeroCore() && RegionForwarder(method, resume: false);
        var md = m.R.GetMethodDefinition(method.H);
        if (md.RelativeVirtualAddress == 0) return false;
        var calls = Calls(m, m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader());
        if (call.Key == CatchAsync)
            return m.HasAttribute(method.H, "AsyncStateMachineAttribute") && calls.Any(c =>
                c.Target is { MethodArgs: [var type] } start && Short(start.Key) == Builder + "`1::Start"
                && world.ByKey(type + "::MoveNext()Void") is { } move && move.M == m
                && (call.ReferencedAssembly != null || m.IsZeroLibraryMethod(move.H, world.ZeroDotnetDirectory!))
                && m.R.GetMethodDefinition(move.H).RelativeVirtualAddress is > 0 and var body
                && Calls(m, m.Pe.GetMethodBody(body).GetILReader()).Any(inner =>
                    inner.Target is { } target && Short(target.Key) is "Catch::Run" or "Catch/BclScope::RunAsync"));
        return calls.Any(c => c.Target?.Def is { } invoke && invoke.M == m && Short(invoke.Key) == "Catch::Invoke"
            && CallsRuntime(invoke, "System.Runtime.CatchFrames::Run", throughRecover: true));
    }

    bool CallsRuntime(MethodRef method, string target, bool throughRecover = false)
    {
        var m = method.M;
        int rva = m.R.GetMethodDefinition(method.H).RelativeVirtualAddress;
        return rva != 0 && Calls(m, m.Pe.GetMethodBody(rva).GetILReader()).Any(c =>
            c.Target != null && (Short(c.Target.Key) == target || throughRecover && c.Target.Def is { } recover
                && recover.M == m && Short(recover.Key) == "Catch::Recover"
                && (UsesZeroCore() ? ForwardsRecovery(recover) : CallsRuntime(recover, target))));
    }

    // WASI and several native targets all use 32-bit words. Read the
    // constant from the selected core library, never the host's runtime.
    bool? ZeroPlatformConstant(string method, string owner = "System.OperatingSystem")
    {
        if (world.ByKey(owner + "::" + method + "()Boolean") is not { } fn
            || fn.M != world.Types.GetValueOrDefault("System.Object")?.M) return null;
        int rva = fn.M.R.GetMethodDefinition(fn.H).RelativeVirtualAddress;
        if (rva == 0) return null;
        return fn.M.Pe.GetMethodBody(rva).GetILBytes() switch
        {
            [(byte)ILOpCode.Ldc_i4_0, (byte)ILOpCode.Ret] => false,
            [(byte)ILOpCode.Ldc_i4_1, (byte)ILOpCode.Ret] => true,
            _ => null
        };
    }

    // Older SDKs test WASI at runtime. In that case the editor supplies
    // the target name. A missing target leaves the proof open.
    bool ZeroWasm() => UsesZeroCore() && (world.ZeroTargets == "wasm" || (ZeroPlatformConstant("IsWasi")
        ?? throw new Unsupported("cannot establish this ZeroCore target's Catch.Run behavior")));

    void RunCatch(Callee call, string[] types, Frame f, State st, int pc, int next, Action<State> add,
        bool awaiting = false, ZeroCall? region = null)
    {
        bool async = call.Key == CatchAsync;
        string name = async ? "Catch.RunAsync" : "Catch.Run";
        if (async && !awaiting) next = ReadTaskResult(f, next);
        bool native = UsesZeroCore();
        // The native WebAssembly trampoline changed after SDK 0.25.0.
        // Its managed Run signature stayed the same. A matching core
        // advertises recovery separately from the ability to suspend.
        bool wasmWithoutRecovery = ZeroWasm()
            && ZeroPlatformConstant("SupportsWasmExceptions", "System.Runtime.CatchFrames") != true;
        // Windows and UEFI share one core library. UEFI cannot install a
        // processor fault handler. Without a target, keep that case open.
        bool firmware = native && nativeWidth == 64 && ZeroPlatformConstant("IsLinux") == false
            && !(world.ZeroTargets?.Split(',').All(t => t is "win-x64" or "win-arm64") == true);
        if (_quiet != 0 || _constructing != 0 || _indices.Count != 0 || _concurrent != null
            || _loopMethods.Contains(f.Method) || f.NoAlloc || _purity != null)
            throw new Unsupported("Catch.Run in a speculative, concurrent, loop, purity or allocation check");

        bool result = call.Key == CatchFunc, state = call.Key == CatchState;
        if (types.Length != (state || result ? 1 : 0)) throw new Unsupported("Catch.Run type arguments");
        int start = st.Stack.Count - call.Sig.ParameterTypes.Length;
        bool cleanup = region != null && st.Stack[^1].K == 1;
        var parent = _catchSite?.Region;
        Val body = st.Stack[start + (state ? 1 : 0)];
        Val? address = state ? st.Stack[start] : result ? st.Stack[start + 1] : null;
        st.Stack.RemoveRange(start, call.Sig.ParameterTypes.Length);
        if (body.IsNullLiteral)
        {
            if (async) throw new Unsupported("a null Catch.RunAsync delegate faults the outer task");
            ExceptionCheck(st, Cond.False, "System.ArgumentNullException", "passes a null callback to Catch.Run", f, pc);
            return;
        }
        if (body.Del is not { } d) throw new Unsupported("Catch.Run needs a known callback");
        var signature = d.Fn.M.R.GetMethodDefinition(d.Fn.H).DecodeSignature(new TypeText(d.Fn.M), null);
        if (signature.Header.IsInstance != (d.Target != null) || signature.GenericParameterCount != 0
            || (async ? TaskResult(signature.ReturnType) == null : signature.ReturnType != (result ? types[0] : "Void"))
            || (state ? signature.ParameterTypes is not [var arg] || arg != types[0] + "&"
                      : region != null ? signature.ParameterTypes is not ["Void*"] : signature.ParameterTypes.Length != 0))
            throw new Unsupported("Catch.Run callback signature");
        var contract = Contracts(d.Fn);
        if (contract.Has && (contract.GuardEnd == 0 || contract.GuardEnd != contract.BlockEnd || PreservedInvariant(d.Fn) != null))
            throw new Unsupported("a summarized Catch.Run callback");
        Slot? slot = address == null ? null : SlotOf(types[0]);
        if (slot != null && (slot.Kind != 's' || slot.Type != null || address!.Ref == null))
            throw new Unsupported("Catch.Run needs a scalar state or result address");

        // The error, the out value and the memory version must travel together.
        // The state overload keeps writes even on the exceptional path.
        f.CatchResults = true;
        int entryDepth = _temporaryDepth;
        void Complete(Cond path, ImmutableDictionary<int, string> memory, Val? value, string? error, ZeroFrame? frame = null)
        {
            if (path.K == false) return;
            var resume = st.Fork(next, path);
            resume.Mem = memory;
            if (region != null)
                resume.Zero = UnwindLocks(frame ?? throw new Unsupported("missing Zero frame"), region, parent,
                    error != null && !cleanup);
            if (result)
                Store(resume, address!.Ref!, value ?? ZeroScalar(slot!), slot!.Bits / 8, f, pc, slot);
            // PromoteTemporary returns the nested recovery error on failure.
            // Both outcomes retain the same writes and completed cleanup.
            const string oom = "System.OutOfMemoryException";
            bool promoted = error != null && _temporaryDepth > entryDepth && native &&
                world.Types.GetValueOrDefault("Arena/TemporaryPool")?.M == call.RequireDefinition().M;
            if (promoted) CheckPromotion(call.RequireDefinition().M, resume, f);
            if (promoted && world.ZeroPromotionOom && error != oom)
            {
                var failed = _s.FreshBool($"promotionOom{_results++}");
                var replacement = resume.Fork(next, _s.And(resume.Path, failed));
                SeparatePendingCaptures(replacement, f);
                Return(replacement, oom);
                resume.Path = _s.And(resume.Path, _s.Not(failed));
            }
            Return(resume, error);

            void Return(State target, string? exception)
            {
                var outcome = exception == null ? NullLiteral with { CaughtType = "" }
                    : new Val("caught", 0, null, Bool: Cond.True) { CaughtType = exception };
                target.Stack.Add(awaiting ? CompletedTask(outcome) : outcome);
                add(target);
            }
        }

        void Recover(State failed, Cond path, string error)
        {
            if (path.K == false) return;
            if (wasmWithoutRecovery)
            {
                Oblige(failed.Fork(pc, path), Cond.False, name + " cannot recover " + error + " on WebAssembly", f.Method, pc);
                return;
            }
            if (firmware && error is "System.NullReferenceException" or "System.DivideByZeroException" or "System.OverflowException"
                && Feasible(path))
                throw new Unsupported("Catch.Run cannot assume processor fault recovery on UEFI");
            Complete(path, failed.Mem, null, error, region?.Current);
        }

        var previous = _catchSite;
        _catchSite = new([], st, add, previous, Recover, region);
        try
        {
            Val[] args = region != null ? [FrameAddress] : state ? DelegateArgs(d, address!) : DelegateArgs(d);
            if (async)
            {
                foreach (var ret in RunZeroTask(d.Fn, args, st.Path, st.Mem, f.ChecksAt(pc)))
                {
                    if (ret.Value?.IsNullLiteral == true)
                    {
                        // Older SDKs awaited a null task without a guard.
                        // Only the newer TaskStart implementation translates it.
                        if (world.Types.GetValueOrDefault("Catch/TaskStart")?.M != call.Def!.M)
                            throw new Unsupported("a null task from this version of Catch.RunAsync");
                        var failed = st.Fork(pc, ret.Path);
                        failed.Mem = ret.Mem;
                        Recover(failed, ret.Path, "System.InvalidOperationException");
                    }
                    else Complete(ret.Path, ret.Mem, null, ReferenceEquals(ret.Value, CanceledTask) ? TaskCanceled : null);
                }
                return;
            }
            foreach (var ret in Run(d.Fn, args, [], st.Path, st.Mem, checks: f.ChecksAt(pc), inline: true, regionCall: region))
                Complete(ret.Path, ret.Mem, result ? ret.RequireValue() : null, null, ret.Zero);
        }
        finally { _catchSite = previous; }
    }
}
