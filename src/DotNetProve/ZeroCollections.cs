using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // Zerocore is unsigned. Only trust a reference to the selected runtime
    // that resolves there, never a lookalike from a program or a facade.
    bool ZeroCoreMember(Callee call) =>
        call.Def is { } def && def.M == world.Types.GetValueOrDefault("System.Object")?.M &&
        (call.LocalOwner == def.M || call.ReferencedAssembly == def.M.AssemblyName) &&
        UsesZeroCore();

    // In Zero the array extensions live in BflatLib, while the constructor
    // they forward to lives in the selected core. Require both assemblies.
    bool ZeroArraySpan(Callee call)
    {
        if (call.Key is not (ArrayAsSpan or ArrayAsSpanTail or ArrayAsSpanFull) ||
            call.HasThis || call.Def is not { } def || def.M.AssemblyName != "BflatLib" ||
            (call.ReferencedAssembly != "BflatLib" && call.LocalOwner != def.M) ||
            ReferenceAssembly(def.M) || !UsesZeroCore()) return false;
        var md = def.M.R.GetMethodDefinition(def.H);
        if (md.RelativeVirtualAddress == 0) return false;
        var body = def.M.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0 ||
            Instructions(new Frame { Method = def, Il = body.GetILReader() }, annotated: true)
                is not [.., { Code: ILOpCode.Newobj } ctor, { Code: ILOpCode.Ret }] code ||
            !ZeroCoreMember(world.Resolve(def.M, MetadataTokens.EntityHandle(ctor.Operand)))) return false;

        // The range analysis uses the caller's exact offsets. Do not accept
        // a wrapper that adjusts the start or writes through another alias.
        return call.Key switch
        {
            ArrayAsSpanFull => code is [{ Argument: 0 }, { Call: FullSpanCtor }, _],
            ArrayAsSpan => code is [{ Argument: 0 }, { Argument: 1 }, { Argument: 2 }, { Call: ArraySpanCtor }, _],
            // new Span<T>(array, start, (array?.Length ?? 0) - start)
            ArrayAsSpanTail => code is [{ Argument: 0 }, { Argument: 1 }, { Argument: 0 },
                { Code: ILOpCode.Brtrue_s } test, { Code: ILOpCode.Ldc_i4_0 }, { Code: ILOpCode.Br_s } jump,
                { Argument: 0 } array, { Code: ILOpCode.Ldlen }, { Code: ILOpCode.Conv_i4 },
                { Argument: 1 } start, { Code: ILOpCode.Sub }, { Call: ArraySpanCtor }, _]
                && test.Target == array.Pc && jump.Target == start.Pc,
            _ => false
        };
    }

    // List, Queue and Stack in Zero allocate replacement arrays under their
    // original CollectionHome. This says nothing about the elements stored.
    bool HasCollectionHome(Module m, Instruction op)
    {
        var call = world.Resolve(m, MetadataTokens.EntityHandle(op.Operand));
        if (!ZeroCoreMember(call)) return false;
        var def = call.RequireDefinition();
        var r = def.M.R;
        var type = r.GetTypeDefinition(r.GetMethodDefinition(def.H).GetDeclaringType());
        return type.GetInterfaceImplementations().Any(h =>
            def.M.TypeName(r.GetInterfaceImplementation(h).Interface) == "System.Collections.Generic.IHasCollectionHome");
    }
}
