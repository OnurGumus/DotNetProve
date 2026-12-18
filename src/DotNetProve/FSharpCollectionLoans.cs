using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // Persistent edits may share nodes and mutable payloads with every
    // input. Even removing the first item leaves the original list intact.
    enum PersistentEffect { Empty, Scalar, Read, Build }

    const string AppendLists = "Microsoft.FSharp.Core.Operators::op_Append";
    static bool PersistentSite(string? key) => key != null &&
        (key.StartsWith(ListType + "::", StringComparison.Ordinal) ||
         key.StartsWith(ListModule + "::", StringComparison.Ordinal) ||
         key.StartsWith(MapType + "::", StringComparison.Ordinal) ||
         key.StartsWith(MapModule + "::", StringComparison.Ordinal) ||
         key.StartsWith(SetType + "::", StringComparison.Ordinal) ||
         key.StartsWith(SetModule + "::", StringComparison.Ordinal) ||
         key.StartsWith(AppendLists + "(", StringComparison.Ordinal));

    bool PersistentElements(string owner, string[] types)
    {
        if ((owner is MapType or MapModule ? 2 : 1) != types.Length) return false;
        foreach (var type in types) CheckElementName(type);
        // Structural comparison of user-defined keys can invoke user code.
        if (owner is MapType or MapModule or SetType or SetModule &&
            !PrimitiveRules.Scalar(types[0]) && types[0] != "String") return false;
        return PrimitiveRules.Scalar(types[^1]) || BoxPreservesReference(types[^1]);
    }

    // Element is the operand that adds a mutable reference, or -1.
    (PersistentEffect Effect, int Arity, int Element) PersistentOperation(Module m, Instruction op)
    {
        var callee = world.Resolve(m, MetadataTokens.EntityHandle(op.Operand));
        string key = Short(callee.Key);
        int split = key.IndexOf("::", StringComparison.Ordinal);
        string owner = key[..split];
        var types = owner is ListType or MapType or SetType ? callee.TypeArgs : callee.MethodArgs;
        if (!FSharpMember(callee) || !PersistentElements(owner, types))
            throw new Unsupported("unsupported F# collection type or implementation");
        int count = callee.Sig.ParameterTypes.Length + (callee.HasThis ? 1 : 0);
        var read = PrimitiveRules.Scalar(types[^1]) ? PersistentEffect.Scalar : PersistentEffect.Read;
        var effect = (owner, key[(split + 2)..], count) switch
        {
            (ListType, "get_Empty", 0) or (ListModule or MapModule or SetModule, "Empty", 0) => PersistentEffect.Empty,
            (ListType, "get_Head" or "get_HeadOrDefault", 1) or (ListModule, "Head", 1) => read,
            (ListType, "get_Tail" or "get_TailOrNull", 1) or (ListModule, "Tail", 1) => PersistentEffect.Read,
            (ListType or MapType, "get_Item", 2) or (ListModule, "Item", 2) or (MapModule, "Find", 2) => read,
            (ListType, "Cons", 2) or (ListModule, "Reverse", 1) or (ListModule, "Append", 2) => PersistentEffect.Build,
            (_, _, 2) when key == AppendLists => PersistentEffect.Build,
            (ListType, "get_Length", 1) or (ListModule, "Length", 1) or
                (ListType or SetType or MapType, "get_IsEmpty", 1) or
                (ListModule or SetModule or MapModule, "IsEmpty", 1) or
                (SetType or MapType, "get_Count", 1) or (SetModule or MapModule, "Count", 1) => PersistentEffect.Scalar,
            (MapModule or MapType, "ContainsKey", 2) or (SetModule or SetType, "Contains", 2) => PersistentEffect.Scalar,
            (MapModule or MapType, "Add", 3) or (SetModule or SetType, "Add", 2) or
                (SetModule or SetType or MapModule or MapType, "Remove", 2) => PersistentEffect.Build,
            (SetType, "op_Addition" or "op_Subtraction", 2) or
                (SetModule, "Singleton", 1) or (SetModule, "Union" or "Intersect" or "Difference", 2) => PersistentEffect.Build,
            (SetType, "IsSubsetOf" or "IsSupersetOf" or "IsProperSubsetOf" or "IsProperSupersetOf", 2) or
                (SetModule, "IsSubset" or "IsSuperset" or "IsProperSubset" or "IsProperSuperset", 2) => PersistentEffect.Scalar,
            _ => throw new Unsupported("unmodelled F# collection operation " + key)
        };
        int element = PrimitiveRules.Scalar(types[^1]) || types[^1] == "String" ? -1 : (owner, key[(split + 2)..], count) switch
        {
            (ListType, "Cons", 2) => 0,
            (MapModule, "Add", 3) => 1,
            (MapType, "Add", 3) => 2,
            _ => -1
        };
        return (effect, count, element);
    }
}
