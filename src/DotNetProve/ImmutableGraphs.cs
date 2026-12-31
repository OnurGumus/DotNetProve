using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // A C# auto-init setter is a real write, including when called from IL.
    // Treat it as initialization only in frames that exclude the setter.
    // Constructor replay must still see it in StoredOutsideCtors.
    public static bool AutoInitStore(Module m, MethodDefinitionHandle h, MethodDefinition md, string field)
    {
        string name = m.R.GetString(md.Name);
        if (!name.StartsWith("set_", StringComparison.Ordinal) ||
            field != m.TypeName(md.GetDeclaringType()) + "::<" + name[4..] + ">k__BackingField" ||
            !m.HasAttribute(h, "CompilerGeneratedAttribute")) return false;
        var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
        if (il.RemainingBytes != 8 || (ILOpCode)il.ReadByte() != ILOpCode.Ldarg_0
            || (ILOpCode)il.ReadByte() != ILOpCode.Ldarg_1 || (ILOpCode)il.ReadByte() != ILOpCode.Stfld)
            return false;
        var token = MetadataTokens.EntityHandle(il.ReadInt32());
        return token.Kind == HandleKind.FieldDefinition && (ILOpCode)il.ReadByte() == ILOpCode.Ret
            && (m.R.GetFieldDefinition((FieldDefinitionHandle)token).Attributes & FieldAttributes.InitOnly) != 0;
    }

    bool ImmutableLeaf(string type) =>
        FrameworkTime(type) || world.Enums.ContainsKey(type) || PrimitiveRules.Scalar(Primitive(type)) || Primitive(type) == "String";

    // A cycle is safe only after every outgoing edge has been checked.
    // A failed walk says nothing about the other nodes it visited.
    readonly Dictionary<string, bool> _immutableGraphs = new();
    bool ImmutableGraph(string root)
    {
        if (_immutableGraphs.TryGetValue(root, out bool known)) return known;
        var pending = new Stack<string>();
        var seen = new HashSet<string>();
        pending.Push(root);
        while (pending.TryPop(out string? type))
        {
            if (!seen.Add(type)) continue;
            CheckElementName(type);
            if (ImmutableLeaf(type)) continue;
            if (!_immutableGraphs.TryGetValue(type, out known)) known = CheckNode(type);
            if (!known) return _immutableGraphs[root] = false;
        }
        foreach (string type in seen) _immutableGraphs[type] = true;
        return true;

        bool CheckNode(string type)
        {
            string open = OpenName(type);
            if (open is OptionType or ValueOptionType or ResultType or ListType or MapType)
            {
                if (type == open || !type.EndsWith('>') ||
                    world.Types.TryGetValue(open, out var wrapper) && wrapper?.M.Name != "FSharp.Core")
                    return false;
                var payloads = FunctionalTypes(type);
                if (payloads.Length != (open is ResultType or MapType ? 2 : 1)) return false;
                foreach (string payload in payloads) pending.Push(payload);
                return true;
            }
            // Follow every case of a closed F# union, including base fields.
            // A class with unknown subclasses could hide additional storage.
            string definition = ClosedFSharpClass(type) ? open : type;
            string[]? arguments = definition == type ? null : FunctionalTypes(type);
            string? union = FSharpUnion(definition);
            if (union == type)
            {
                if (ConcreteTypes(union) is not { Count: > 0 } cases) return false;
                foreach (string item in cases)
                {
                    if (FSharpUnion(item) != union) return false;
                    pending.Push(item);
                }
            }
            else if (union != null && union != definition) pending.Push(union);
            else if (!IsSealed(definition)) return false;
            if (world.Types.GetValueOrDefault(definition) is not { } def) return false;
            var (m, h) = def;
            var td = m.R.GetTypeDefinition(h);
            if (td.BaseType.IsNil || m.TypeName(td.BaseType) != (union != null && union != definition ? union : "System.Object")
                || td.GetGenericParameters().Count != (arguments?.Length ?? 0) || ReferenceAssembly(m) || MayReinterpret(type))
                return false;
            var getters = RecordState(definition) ? ReadOnlyProperties(m, td) : null;
            foreach (var fh in td.GetFields())
            {
                var field = m.R.GetFieldDefinition(fh);
                if ((field.Attributes & FieldAttributes.Static) != 0) continue;
                string name = m.R.GetString(field.Name);
                string key = definition + "::" + name;
                if (arguments != null && world.StoredOutsideCtors.Contains(type + "::" + name)) return false;
                if (world.StoredOutsideCtors.Contains(key) && !world.AutoInitFields.Contains(key)) return false;
                // F# backing fields need not be initonly. Exclude writable
                // properties, exposed storage and address-taken fields.
                if (getters != null && (!name.EndsWith('@') || !getters.Contains(name[..^1]))) return false;
                if ((field.Attributes & FieldAttributes.InitOnly) == 0 &&
                    (getters == null && union == null || SettableOutside(m, field))) return false;
                string child = field.DecodeSignature(new TypeText(m), arguments);
                // Keep generic expansion finite even for R<'t> holding R<'t list>.
                if (arguments != null && !ImmutableLeaf(child) && WrapperPayload(OpenName(child)) == null) return false;
                pending.Push(child);
            }
            return true;
        }
    }

    static bool ReadsFunctionalValue(Callee call) => FSharpMember(call) &&
        (call.HasThis && call.Sig.ParameterTypes.Length == 0 && Short(call.Key) is
        (OptionType + "::get_Value" or ValueOptionType + "::get_Value" or ValueOptionType + "::get_IsValueSome"
        or ResultType + "::get_Tag" or ResultType + "::get_ResultValue" or ResultType + "::get_ErrorValue"
        or ListType + "::get_Length" or ListType + "::get_IsEmpty"
        or ListType + "::get_Head" or ListType + "::get_HeadOrDefault"
        or ListType + "::get_Tail" or ListType + "::get_TailOrNull")
        || call.HasThis && call.Sig.ParameterTypes is ["Int32"] && Short(call.Key) == ListType + "::get_Item"
        || !call.HasThis && call.Sig.ParameterTypes.Length == 1 && Short(call.Key) is
        (ListModule + "::Length" or ListModule + "::IsEmpty" or ListModule + "::Head"
        or ListModule + "::TryHead" or ListModule + "::Tail")
        || !call.HasThis && call.Sig.ParameterTypes is ["Int32", _] && Short(call.Key) == ListModule + "::Item");
}
