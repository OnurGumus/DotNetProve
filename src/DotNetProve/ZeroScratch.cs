using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string ScratchAction = "Arena::Scratch(ScratchAction)Void";
    const string ScratchRef = "Arena::Scratch(!!0&,ScratchAction`1<!!0>)Void`1";
    const string StackAction = "Arena::ScratchOnStack(Int32,ScratchAction)Void";
    const string StackRef = "Arena::ScratchOnStack(Int32,!!0&,ScratchAction`1<!!0>)Void`1";
    const string ScratchAlloc = "ScratchScope::AllocSpan(Int32)System.Span`1<!!0>`1";
    static readonly Val ScratchToken = new("scratch scope", 0, null);

    bool ZeroScratch(Callee call) => call.Key is ScratchAction or ScratchRef or StackAction or StackRef &&
        !call.HasThis && ZeroLoanMember(call, "BflatLib");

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

    sealed class ScratchCall(Callee target, Val[] args, ulong? bytes)
    {
        public MethodRef Body => target.RequireDefinition();
        public Val[] Args => args;
        public ulong? StackBytes => bytes;
        public int Region = -1;
        public Val? FreshBase;
    }

    ScratchCall? _scratch;
    Val? _scratchBase;

    ScratchCall ScratchTarget(Callee call, State st, Frame f)
    {
        bool state = call.Key is ScratchRef or StackRef, buffer = call.Key is StackAction or StackRef;
        if (_scratch != null || _concurrent != null || _loopMethods.Count != 0 || _indices.Count != 0 ||
            _constructing != 0 || _quiet != 0 || f.NoAlloc || _purity != null || _deterministic ||
            _equivalentTo != null || nativeWidth is not (32 or 64))
            throw new Unsupported("scratch callbacks require a sequential, non-nested scope");
        if (!ScratchWrapper(call.RequireDefinition(), buffer, state))
            throw new Unsupported("unrecognized Zero scratch wrapper " + Short(call.Key));
        CheckScratchCleanup(call.RequireDefinition().M);
        var stack = st.Stack;
        if (stack[^1].Del is not { } d || d.Fn.M != world.Specs)
            throw new Unsupported("scratch needs a known callback");
        var target = world.Resolve(d.Fn.M, d.Fn.H);
        var sig = target.Sig;
        if (target.HasThis != (d.Target != null) || sig.GenericParameterCount != 0 || sig.ReturnType != "Void" ||
            sig.ParameterTypes.Length != (state ? 2 : 1) || sig.ParameterTypes[0] != "ScratchScope" ||
            state && (call.MethodArgs is not [var type] || !PrimitiveRules.Integral(type) ||
                sig.ParameterTypes[1] != type + "&" || stack[^2].Ref == null) ||
            Contracts(d.Fn).Has)
            throw new Unsupported("scratch callback signature or contract");
        int first = stack.Count - call.Sig.ParameterTypes.Length;
        ulong? bytes = null;
        if (buffer)
        {
            bytes = stack[first].K;
            if (bytes is not (> 0 and <= int.MaxValue))
                throw new Unsupported("ScratchOnStack requires a known positive buffer size");
        }
        var args = state ? DelegateArgs(d, ScratchToken, stack[^2]) : DelegateArgs(d, ScratchToken);
        stack.RemoveRange(first, call.Sig.ParameterTypes.Length);
        NativeContract(f, st, "Zero scratch contract",
            "The scope and zeroed allocation fit. Thread-local keys and arena operations work without interference. The same thread retains its backing block and entry offset for unguarded thread scratch. Guard mode matches Arena.PageProtection.");
        BeginArena(st, temporary: false);
        return new(target, args, bytes);
    }

    bool ScratchAllocation(Callee call)
    {
        if (!ZeroLoanMember(call, "BflatLib")) return false;
        var method = call.RequireDefinition();
        var m = method.M;
        var body = m.Pe.GetMethodBody(m.R.GetMethodDefinition(method.H).RelativeVirtualAddress);
        return body.ExceptionRegions.IsEmpty &&
            Instructions(new Frame { Method = method, Il = body.GetILReader() }, true) is
            [
                { Code: Ldarg_0 }, { Code: Call, Call: "ScratchScope::Allocator()Arena" }, { Code: Stloc_0 },
                { Code: Ldloca_s, Operand: 0 }, { Code: Ldarg_1 }, { Code: Ldc_i4_s, Operand: 16 }, { Code: Conv_i },
                { Code: Call, Call: "Arena::AllocSpan(Int32,UIntPtr)System.Span`1<!!0>`1" } alloc, { Code: Ret }
            ] && world.Resolve(m, MetadataTokens.EntityHandle(alloc.Operand)) is
                { HasThis: true, MethodArgs: ["!!0"], Def: { } target } && target.M == m;
    }

    // Logical memory is fresh even when its numeric address is reused.
    // Only the first allocation has a known offset from the saved mark.
    bool ScratchMember(Callee call, State st, Frame f)
    {
        var scope = _scratch!;
        if (scope.Body != f.Method) return false;
        var stack = st.Stack;
        if (call.Key == ScratchAlloc && call.HasThis && ReferenceEquals(stack[^2], ScratchToken))
        {
            if (call.MethodArgs is not ["Byte"] || !ScratchAllocation(call))
                throw new Unsupported("unrecognized scratch byte allocation");
            if (scope.Region >= 0 || stack[^1].K is not (> 0 and <= int.MaxValue and var length) ||
                scope.StackBytes <= length)
                throw new Unsupported("scratch requires one positive byte allocation that fits its backing storage");
            scope.Region = _regions.Count;
            _regions.Add(new("scratch bytes", Smt.Const(length, 64)));
            st.Mem = st.Mem.SetItem(scope.Region, ZeroMem());
            stack.RemoveAt(stack.Count - 1);
            stack[^1] = new("span", 0, null, Span: new(scope.Region, Smt.Const(0, 64), Smt.Const(length, 32), 1));
            return true;
        }
        if (call.Key != "System.Runtime.CompilerServices.Unsafe::AsPointer(!!0&)Void*`1" ||
            call.MethodArgs is not ["Byte"] || call.HasThis || stack[^1].Ref is not { } at || at.Mem != scope.Region)
            return false;
        if (!ZeroLoanMember(call, "System.Private.CoreLib"))
            throw new Unsupported("unrecognized scratch address conversion");
        Val address = scope.FreshBase ??= _s.Fresh($"scratchAddress{_results++}", nativeWidth);
        if (scope.StackBytes == null)
        {
            Val pages = IdlePages();
            _scratchBase ??= _s.Fresh("scratchBase", nativeWidth);
            address = _s.Ite(_s.NonZero(pages), address, _scratchBase);
        }
        stack[^1] = _s.Binary("bvadd", address, _s.Resize(at.Offset, nativeWidth, false));
        return true;
    }
}
