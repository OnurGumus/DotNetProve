using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    const string DictionaryMethods = DictionaryType + "::";
    const string TryGetDictionaryValue = DictionaryMethods + "TryGetValue(!0,!1&)Boolean";
    const string RemoveDictionaryValue = DictionaryMethods + "Remove(!0,!1&)Boolean";
    const string HashSetMethods = HashSetType + "::";
    const string TryGetSetValue = HashSetMethods + "TryGetValue(!0,!0&)Boolean";
    const string HashSetEnumerator = HashSetType + "/Enumerator";
    const string GetSetEnumerator = HashSetMethods + "GetEnumerator()" + HashSetEnumerator + "<!0>";
    const string SetNext = HashSetEnumerator + "::MoveNext()Boolean";
    const string SetCurrent = HashSetEnumerator + "::get_Current()!0";
    const string SetDispose = HashSetEnumerator + "::Dispose()Void";

    // Default equality alone cannot exclude a subclass that reimplements
    // IEnumerable<T>. Only an exact set is safe as an enumerable source.
    [Flags]
    enum TableFacts { Unknown = 0, Default = 1, ExactSet = 2, LocalRow = 4 }
    enum TableEffect
    {
        Construct, Count, Read, Lookup, Search, Store, Remove, Clear, Resize,
        Enumerate, Copy, Compare, Filter, Combine
    }

    readonly record struct TableOperation(TableEffect Effect, int Arity, bool ReportsResult,
        bool Set, bool TextKey, bool ScalarValue, bool TextValue);

    static bool TableSite(string? key) => key != null &&
        (key.StartsWith(DictionaryMethods, StringComparison.Ordinal) || key.StartsWith(HashSetMethods, StringComparison.Ordinal));

    bool DictionaryElements(string key, string value)
    {
        CheckElementName(key);
        CheckElementName(value);
        return (PrimitiveRules.Scalar(key) || key == "String") &&
            (PrimitiveRules.Scalar(value) || BoxPreservesReference(value));
    }

    // EqualityComparer<T>.Default can dispatch to IEquatable<T>, Equals
    // or GetHashCode. A plain sealed class has only object identity here.
    bool SetElement(string element)
    {
        CheckElementName(element);
        if (PrimitiveRules.Scalar(element) || element == "String") return true;
        if (!BoxPreservesReference(element)) return false;
        if (element.EndsWith("[]", StringComparison.Ordinal)) return true;
        if (!world.Types.TryGetValue(element, out var definition) || definition is not var (m, h) ||
            ReferenceAssembly(m)) return false;
        var type = m.R.GetTypeDefinition(h);
        if ((type.Attributes & TypeAttributes.Sealed) == 0 || type.BaseType.IsNil ||
            !FrameworkType(m, type.BaseType, "System.Object") ||
            type.GetInterfaceImplementations().Count != 0 || type.GetMethodImplementations().Count != 0)
            return false;
        foreach (var method in type.GetMethods())
        {
            var md = m.R.GetMethodDefinition(method);
            if ((md.Attributes & MethodAttributes.Virtual) != 0 &&
                m.R.GetString(md.Name) is "Equals" or "GetHashCode") return false;
        }
        return true;
    }

    TableOperation TableOwnershipOperation(Module m, Instruction op)
    {
        var callee = world.Resolve(m, MetadataTokens.EntityHandle(op.Operand));
        RequireFrameworkMember(callee);
        if (!callee.HasThis || callee.MethodArgs.Length != 0)
            throw new Unsupported("unsupported collection call");
        bool set = callee.Key.StartsWith(HashSetMethods, StringComparison.Ordinal);
        if (set && (callee.TypeArgs is not [var element] || !SetElement(element)))
            throw new Unsupported("HashSet ownership requires a supported element with callback-free equality");
        if (!set && (callee.TypeArgs is not [var key, var payload] || !DictionaryElements(key, payload)))
            throw new Unsupported("unsupported ownership dictionary key or value");
        var value = callee.TypeArgs[^1];
        string member = callee.Key[(set ? HashSetMethods.Length : DictionaryMethods.Length)..];
        const string source = "(System.Collections.Generic.IEnumerable`1<!0>)";
        var effect = member switch
        {
            ".ctor()Void" or ".ctor(Int32)Void" when op.Code == ILOpCode.Newobj => TableEffect.Construct,
            "get_Count()Int32" or "get_Capacity()Int32" => TableEffect.Count,
            "get_Item(!0)!1" when !set => TableEffect.Read,
            _ when callee.Key is TryGetDictionaryValue or TryGetSetValue => TableEffect.Lookup,
            "ContainsKey(!0)Boolean" when !set => TableEffect.Search,
            "Add(!0,!1)Void" or "set_Item(!0,!1)Void" or "TryAdd(!0,!1)Boolean" when !set => TableEffect.Store,
            "Remove(!0)Boolean" => TableEffect.Remove,
            "Remove(!0,!1&)Boolean" when !set => TableEffect.Remove,
            "Clear()Void" => TableEffect.Clear,
            "EnsureCapacity(Int32)Int32" or "TrimExcess()Void" or "TrimExcess(Int32)Void" => TableEffect.Resize,
            "Add(!0)Boolean" when set => TableEffect.Store,
            "Contains(!0)Boolean" when set => TableEffect.Search,
            _ when callee.Key == GetSetEnumerator => TableEffect.Enumerate,
            ".ctor" + source + "Void" when set && op.Code == ILOpCode.Newobj => TableEffect.Copy,
            "UnionWith" + source + "Void" or "SymmetricExceptWith" + source + "Void" when set => TableEffect.Combine,
            "IntersectWith" + source + "Void" or "ExceptWith" + source + "Void" when set => TableEffect.Filter,
            "IsSubsetOf" + source + "Boolean" or "IsProperSubsetOf" + source + "Boolean" or
                "IsSupersetOf" + source + "Boolean" or "IsProperSupersetOf" + source + "Boolean" or
                "Overlaps" + source + "Boolean" or "SetEquals" + source + "Boolean" when set => TableEffect.Compare,
            _ => throw new Unsupported("unmodelled collection operation " + Short(callee.Key))
        };
        return new(effect, callee.Sig.ParameterTypes.Length, callee.Sig.ReturnType != "Void",
            set, !set && callee.TypeArgs[0] == "String", PrimitiveRules.Scalar(value), value == "String");
    }
}
