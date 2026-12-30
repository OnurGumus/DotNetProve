using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // These summaries describe the executable Zero libraries supplied by
    // the caller. Resolve the declared assembly as well as the method key.
    bool ZeroLoanMember(Callee callee, string assembly)
    {
        if (!UsesZeroCore() || callee.Def is not { } definition) return false;
        var owner = definition.M;
        if (owner.AssemblyName != assembly || ReferenceAssembly(owner) ||
            !(callee.LocalOwner == owner || callee.ReferencedAssembly == assembly)) return false;
        var method = owner.R.GetMethodDefinition(definition.H);
        var type = owner.TypeName(method.GetDeclaringType());
        return method.RelativeVirtualAddress != 0 && !world.AmbiguousStorage.Contains(type) &&
            world.Types.GetValueOrDefault(type)?.M == owner &&
            (assembly != "System.Private.CoreLib" || world.Types["System.Object"]?.M == owner);
    }

    // Limit summaries to the primitive operations implemented by the selected
    // Zero runtime. In particular a user-defined Equals can have side effects.
    const string ZeroByteIndex = "System.MemoryExtensions::IndexOf(System.ReadOnlySpan`1<Byte>,Byte)Int32";
    bool ZeroSpanQuery(Callee c) => !c.HasThis && c.Key switch
    {
        // BflatLib forwards Span to ReadOnlySpan. Its Same<T> loop
        // compares each element with IEquatable<T>.Equals and returns
        // the first matching index, or -1. Restrict this to built-in equality.
        "System.MemoryExtensions::IndexOf(System.Span`1<!!0>,!!0)Int32`1" or
        "System.MemoryExtensions::IndexOf(System.ReadOnlySpan`1<!!0>,!!0)Int32`1" =>
            c.MethodArgs is ["Byte" or "Char"] && ZeroLoanMember(c, "BflatLib"),
        ZeroByteIndex => c.MethodArgs.Length == 0 && ZeroLoanMember(c, "BflatLib"),
        SpanCount or ReadOnlySpanCount => c.MethodArgs is ["Int32" or "Char"] && ZeroLoanMember(c, "BflatLib"),
        ReadOnlySpanCountAny => c.MethodArgs is ["Char"] && ZeroLoanMember(c, "BflatLib"),
        StringAsSpan or "System.MemoryExtensions::AsSpan(String,Int32)System.ReadOnlySpan`1<Char>"
            or "System.MemoryExtensions::AsSpan(String,Int32,Int32)System.ReadOnlySpan`1<Char>" =>
            ZeroLoanMember(c, "BflatLib"),
        _ => false
    };

    // Resolve LINQ through the selected core library on Zero. A method with
    // the same name in an application or an unrelated library is not enough.
    bool EnumerableMember(Callee c) => UsesZeroCore() ? ZeroEnumerable(c) :
        !c.HasThis && c.ReferencedAssembly == "System.Linq" && DefinedBy(c, "System.Linq");

    bool ZeroEnumerable(Callee c) => !c.HasThis && c.ReferencedAssembly == "System.Private.CoreLib"
        && c.Key.StartsWith(Linq, StringComparison.Ordinal) && ZeroLoanMember(c, "System.Private.CoreLib");

    bool ZeroCharacterOperation(Callee c) => ZeroLoanMember(c, "System.Private.CoreLib") &&
        (c.HasThis ? c.Key is "System.String::ToCharArray()Char[]" or "System.String::Contains(Char)Boolean" or
            "System.String::Remove(Int32,Int32)String" :
            c.Key is "System.Char::IsAsciiDigit(Char)Boolean" or "System.Char::ToString(Char)String");

    bool ZeroCharConstructor(Callee c) => UsesZeroCore() && c.HasThis &&
        c.ReferencedAssembly == "System.Private.CoreLib" && c.Def is { } def &&
        def.M == world.Types["System.Object"]?.M && !world.AmbiguousStorage.Contains("System.String") &&
        def.M.R.GetMethodDefinition(def.H).ImplAttributes.HasFlag(System.Reflection.MethodImplAttributes.InternalCall);

    // A string copied through a transient span uses the current allocator.
    // The span itself cannot be observed between these adjacent instructions.
    const string StringAsSpan = "System.MemoryExtensions::AsSpan(String)System.ReadOnlySpan`1<Char>";
    bool ZeroStringCopy(Module m, Instruction span, Instruction ctor)
    {
        if (ctor is not { Code: ILOpCode.Newobj, Call: "System.String::.ctor(System.ReadOnlySpan`1<Char>)Void" })
            return false;
        var extension = world.Resolve(m, MetadataTokens.EntityHandle(span.Operand));
        var copy = world.Resolve(m, MetadataTokens.EntityHandle(ctor.Operand));
        // The selected zerocore implements this constructor as an intrinsic.
        return !extension.HasThis && ZeroLoanMember(extension, "BflatLib") &&
            copy.HasThis && copy.Def is { } def && def.M == world.Types["System.Object"]?.M &&
            !world.AmbiguousStorage.Contains("System.String") &&
            (copy.LocalOwner == def.M || copy.ReferencedAssembly == "System.Private.CoreLib");
    }

    // BflatLib supplies the array extensions. The span constructor
    // must resolve to the selected core, with the original offsets.
    bool ZeroArraySpan(Callee call)
    {
        if (call.Key is not (ArrayAsSpan or ArrayAsSpanTail or ArrayAsSpanFull) ||
            call.HasThis || !ZeroLoanMember(call, "BflatLib")) return false;
        var def = call.RequireDefinition();
        var md = def.M.R.GetMethodDefinition(def.H);
        var body = def.M.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0 ||
            Instructions(new Frame { Method = def, Il = body.GetILReader() }, annotated: true)
                is not [.., { Code: ILOpCode.Newobj } ctor, { Code: ILOpCode.Ret }] code ||
            !ZeroLoanMember(world.Resolve(def.M, MetadataTokens.EntityHandle(ctor.Operand)), "System.Private.CoreLib"))
            return false;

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

    // Growth allocates through the collection's saved home. This says
    // nothing about the lifetime of an element supplied by the caller.
    bool UsesCollectionHome(Module m, Instruction operation)
    {
        var callee = world.Resolve(m, MetadataTokens.EntityHandle(operation.Operand));
        if (!ZeroLoanMember(callee, "System.Private.CoreLib")) return false;
        var def = callee.RequireDefinition();
        var owner = def.M;
        var type = owner.R.GetMethodDefinition(def.H).GetDeclaringType();
        foreach (var h in owner.R.GetTypeDefinition(type).GetFields())
        {
            var field = owner.R.GetFieldDefinition(h);
            if (owner.R.StringComparer.Equals(field.Name, "_home") &&
                field.DecodeSignature(new TypeText(owner), null) == "System.Collections.Generic.CollectionHome")
                return true;
        }
        return false;
    }

    const string ArenaListType = "ArenaList`1";
    const string ArenaCreate = ArenaListType + "::Create(Arena,Int32)ArenaList`1<!0>";
    const string ArenaStorage = ArenaListType + "::AsSpan()System.Span`1<!0>";
    const string ArenaAdd = ArenaListType + "::Add(!0)Boolean";
    const string ArenaRemove = ArenaListType + "::RemoveAt(Int32)Boolean";
    const string ArenaClear = ArenaListType + "::Clear()Void";
    const string ArenaSet = ArenaListType + "::Set(Int32,!0)Void";
    const string ArenaGet = ArenaListType + "::Get(Int32)!0";

    bool ArenaHandle(string type) =>
        type.StartsWith(ArenaListType + "<", StringComparison.Ordinal) && type.EndsWith('>') &&
        PrimitiveRules.Scalar(type[(ArenaListType.Length + 1)..^1]) && UsesZeroCore() &&
        !world.AmbiguousStorage.Contains(ArenaListType) &&
        world.Types.GetValueOrDefault(ArenaListType)?.M.AssemblyName == "BflatLib";

    bool PrimitiveArenaMember(Module m, Instruction op)
    {
        var callee = world.Resolve(m, MetadataTokens.EntityHandle(op.Operand));
        if (callee.HasThis != (op.Call != ArenaCreate) || callee.TypeArgs is not [var element] ||
            !ZeroLoanMember(callee, "BflatLib")) return false;
        CheckElementName(element);
        return PrimitiveRules.Scalar(element);
    }

    // Keep the receiver address confined to this one direct call.
    static Instruction? ArenaOperation(Dictionary<int, Instruction> code, int pc)
    {
        var op = code[pc];
        if (op is { Code: ILOpCode.Call, Call: ArenaStorage or ArenaClear or
            "ArenaList`1::get_Count()Int32" or "ArenaList`1::get_Capacity()Int32" or
            "ArenaList`1::get_IsCreated()Boolean" }) return op;
        if (!SimpleLoad(op)) return null;
        op = code[op.End];
        if (op is { Code: ILOpCode.Call, Call: ArenaAdd or ArenaGet or ArenaRemove }) return op;
        if (!SimpleLoad(op)) return null;
        op = code[op.End];
        return op is { Code: ILOpCode.Call, Call: ArenaSet } ? op : null;
    }
}
