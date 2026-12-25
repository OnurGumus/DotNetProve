using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    bool ZeroTemporaryRun(Callee call) =>
        call.Key == "Temporary::Run(System.Func`1<!!0>)!!0`1" && !call.HasThis &&
        call.MethodArgs is [var type] && TemporaryScalar(type) && ZeroLoanMember(call, "BflatLib");

    // Only the scalar wrapper forwards the callback's result unchanged.
    // Check both the call sequence and the extent of the using. Reference
    // overloads copy out of the arena and have different failure modes.
    bool ForwardsTemporary(MethodRef method)
    {
        var m = method.M;
        var body = m.Pe.GetMethodBody(m.R.GetMethodDefinition(method.H).RelativeVirtualAddress);
        if (body.ExceptionRegions is not [{ Kind: ExceptionRegionKind.Finally } region] ||
            Instructions(new Frame { Method = method, Il = body.GetILReader() }, annotated: true) is not
            [
                { Code: Ldarg_0 }, { Code: Ldstr }, { Code: Call, Call: NullGuard } guard,
                { Code: Call, Call: OpenTemporary } open, { Code: Stloc_0 },
                { Code: Ldarg_0 } start, { Code: Callvirt, Call: "System.Func`1::Invoke()!0" } invoke,
                { Code: Stloc_1 }, { Code: Leave_s or Leave } leave,
                { Code: Ldloca_s, Operand: 0 } receiver, { Code: Call } dispose, { Code: Endfinally } end,
                { Code: Ldloc_1 } result, { Code: Ret }
            ]) return false;
        var target = world.Resolve(m, MetadataTokens.EntityHandle(invoke.Operand));
        return region.TryOffset == start.Pc && region.TryLength == receiver.Pc - start.Pc &&
            region.HandlerOffset == receiver.Pc && region.HandlerLength == result.Pc - receiver.Pc &&
            leave.Target == result.Pc && ScopeCleanup(m, open, [receiver, dispose, end]) &&
            ModelledArgumentGuard(world.Resolve(m, MetadataTokens.EntityHandle(guard.Operand))) &&
            target.HasThis && target.TypeArgs is ["!!0"] && target.ReferencedAssembly == "System.Private.CoreLib" &&
            target.Def?.M == world.Types["System.Object"]?.M;
    }

    // Run the real callback with the caller's exception continuation. This
    // models its scalar result and throws, not native allocator state.
    (Callee Body, Val[] Args)? TemporaryTarget(Callee call, Val callback, Frame f)
    {
        if (!ForwardsTemporary(call.RequireDefinition()))
            throw new Unsupported("unrecognized Temporary.Run wrapper");
        if (_quiet != 0 || _constructing != 0 || _indices.Count != 0 || _concurrent != null ||
            _loopMethods.Contains(f.Method) || f.NoAlloc || _purity != null)
            throw new Unsupported("Temporary.Run in a speculative, concurrent, loop, purity or allocation check");
        if (callback.IsNullLiteral) return null;
        if (world.Types.GetValueOrDefault("Arena/TemporaryPool")?.M == call.RequireDefinition().M)
            RequireCleanupHooks();
        CheckTemporaryCleanup(call.RequireDefinition().M);
        if (callback.Del is not { } d || d.Fn.M != world.Specs)
            throw new Unsupported("unknown native cleanup callback");
        var target = world.Resolve(d.Fn.M, d.Fn.H);
        if (target.HasThis != (d.Target != null) || target.Sig.GenericParameterCount != 0 ||
            target.Sig.ParameterTypes.Length != 0 || target.Sig.ReturnType != call.MethodArgs[0])
            throw new Unsupported("Temporary.Run callback signature");
        return (target, DelegateArgs(d));
    }
}
