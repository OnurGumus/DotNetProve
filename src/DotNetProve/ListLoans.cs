using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    const string ListMethods = "System.Collections.Generic.List`1::";
    const string ListEnumerator = "System.Collections.Generic.List`1/Enumerator";
    const string GetListEnumerator = ListMethods + "GetEnumerator()" + ListEnumerator + "<!0>";
    const string ListNext = ListEnumerator + "::MoveNext()Boolean";
    const string ListCurrent = ListEnumerator + "::get_Current()!0";
    const string ListDispose = ListEnumerator + "::Dispose()Void";
    const string ListStorage = "System.Runtime.InteropServices.CollectionsMarshal::AsSpan(System.Collections.Generic.List`1<!!0>)System.Span`1<!!0>`1";

    enum ListEffect
    {
        Construct, Metadata, Read, Replace, Append, Insert, Rearrange, Resize,
        Search, CopyList, CopyArray, Wrap, Enumerate, Unsupported
    }

    readonly record struct ListOperation(ListEffect Effect, int Arity, bool ReturnsValue,
        bool Scalar, bool Text, bool Indirect);

    static bool ListOperationSite(string? key) => key != null &&
        (key.StartsWith(ListMethods, StringComparison.Ordinal) ||
         key is ReadOnlyList + "::get_Item(Int32)!0" or ReadOnlyCount + "::get_Count()Int32"
             or ReadOnlyWrapper + "::get_Item(Int32)!0" or ReadOnlyWrapper + "::get_Count()Int32");

    ListOperation ListOwnershipOperation(Module m, Instruction op)
    {
        var callee = world.Resolve(m, MetadataTokens.EntityHandle(op.Operand));
        RequireFrameworkMember(callee);
        if (!callee.HasThis || callee.TypeArgs is not [var element] || callee.MethodArgs.Length != 0)
            throw new Unsupported("unrecognized list call");
        CheckElementName(element);
        bool scalar = PrimitiveRules.Scalar(element);
        if (!scalar && !BoxPreservesReference(element))
            throw new Unsupported("unsupported list element type " + element);

        // A comparer, predicate or foreign enumerable can run arbitrary
        // code. Only use the callback-free overloads below.
        bool indirect = !callee.Key.StartsWith(ListMethods, StringComparison.Ordinal);
        string member = callee.Key[(callee.Key.IndexOf("::", StringComparison.Ordinal) + 2)..];
        var effect = member switch
        {
            ".ctor()Void" or ".ctor(Int32)Void" when op.Code == ILOpCode.Newobj => ListEffect.Construct,
            _ when callee.Key == GetListEnumerator => ListEffect.Enumerate,
            "get_Count()Int32" or "get_Capacity()Int32" => ListEffect.Metadata,
            "get_Item(Int32)!0" => ListEffect.Read,
            "set_Item(Int32,!0)Void" => ListEffect.Replace,
            "Add(!0)Void" => ListEffect.Append,
            "Insert(Int32,!0)Void" => ListEffect.Insert,
            "RemoveAt(Int32)Void" or "RemoveRange(Int32,Int32)Void" or "Clear()Void" or
                "Reverse()Void" or "Reverse(Int32,Int32)Void" => ListEffect.Rearrange,
            "Remove(!0)Boolean" or "Sort()Void" when scalar => ListEffect.Rearrange,
            "EnsureCapacity(Int32)Int32" or "set_Capacity(Int32)Void" or "TrimExcess()Void" => ListEffect.Resize,
            "Contains(!0)Boolean" or "IndexOf(!0)Int32" or "LastIndexOf(!0)Int32"
                or "BinarySearch(!0)Int32" when scalar => ListEffect.Search,
            "ToArray()!0[]" when scalar => ListEffect.CopyArray,
            "GetRange(Int32,Int32)System.Collections.Generic.List`1<!0>" or
                "Slice(Int32,Int32)System.Collections.Generic.List`1<!0>" when scalar => ListEffect.CopyList,
            "AsReadOnly()System.Collections.ObjectModel.ReadOnlyCollection`1<!0>" => ListEffect.Wrap,
            _ => ListEffect.Unsupported
        };
        return new(effect, callee.Sig.ParameterTypes.Length, callee.Sig.ReturnType != "Void",
            scalar, element == "String", indirect);
    }

    // Only the framework value-type enumerator has a no-op Dispose.
    // Never discard a user finally or an arbitrary IDisposable call.
    bool CollectionFinally(Module m, List<Instruction> code, int start, Instruction[] handler)
    {
        if (start < 2 || code[start - 2] is not { Code: ILOpCode.Call or ILOpCode.Callvirt, Call: GetListEnumerator or GetSetEnumerator or GetQueueEnumerator or GetStackEnumerator } get ||
            !code[start - 1].StoresLocal ||
            handler is not [{ Code: ILOpCode.Ldloca or ILOpCode.Ldloca_s } address,
                { Code: ILOpCode.Constrained } constraint,
                { Code: ILOpCode.Callvirt, Call: "System.IDisposable::Dispose()Void" } dispose,
                { Code: ILOpCode.Endfinally }] || address.Local != code[start - 1].Local)
            return false;
        var creator = world.Resolve(m, MetadataTokens.EntityHandle(get.Operand));
        RequireFrameworkMember(creator);
        RequireFrameworkMember(world.Resolve(m, MetadataTokens.EntityHandle(dispose.Operand)));
        var enumerator = get.Call switch
        {
            GetSetEnumerator => HashSetEnumerator,
            GetQueueEnumerator => QueueEnumerator,
            GetStackEnumerator => StackEnumerator,
            _ => ListEnumerator
        };
        var type = MetadataTokens.EntityHandle(constraint.Operand);
        if (type.Kind != HandleKind.TypeSpecification || creator.TypeArgs is not [var element] ||
            m.TypeName(type) != enumerator + "<" + element + ">") return false;
        var blob = m.R.GetBlobReader(m.R.GetTypeSpecification((TypeSpecificationHandle)type).Signature);
        return blob.ReadSignatureTypeCode() == SignatureTypeCode.GenericTypeInstance &&
            blob.ReadSignatureTypeCode() == SignatureTypeCode.TypeHandle &&
            FrameworkTypeReference(m, blob.ReadTypeHandle(), "System.Collections");
    }

    bool PrimitiveListStorage(Module m, Instruction op)
    {
        var token = MetadataTokens.EntityHandle(op.Operand);
        var callee = world.Resolve(m, token);
        if ((!FrameworkStaticMember(m, token, "System.Runtime.InteropServices.CollectionsMarshal",
                "AsSpan", "System.Runtime.InteropServices") &&
            !ZeroLoanMember(callee, "System.Private.CoreLib")) ||
            !DefinedBy(callee, "System.Private.CoreLib") || callee.HasThis ||
            callee.MethodArgs is not [var element]) return false;
        CheckElementName(element);
        return PrimitiveRules.Scalar(element);
    }
}
