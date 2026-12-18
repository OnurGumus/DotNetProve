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
