using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // F# emits the case as a nested type inheriting Union<!0,...>.
    // Only use closed instantiations for IL created by the generated factories.
    // In particular an unsealed root cannot stand in for all its cases.
    string? GenericUnionRoot(string open)
    {
        // Lists and other FSharp.Core values have dedicated logical models.
        // Copying the runtime assembly beside a spec must not change those.
        if (!world.Types.TryGetValue(open, out var def) || def is not var (m, h) ||
            !m.IsFSharp || m.Name == "FSharp.Core") return null;
        var td = m.R.GetTypeDefinition(h);
        int arity = td.GetGenericParameters().Count;
        if (arity == 0) return null;
        if (!IsSumType(m, td))
        {
            var outer = td.GetDeclaringType();
            if (outer.IsNil || td.BaseType.IsNil ||
                m.TypeName(td.BaseType) != m.TypeName(outer) + "<" + string.Join(",", Enumerable.Range(0, arity).Select(i => "!" + i)) + ">")
                return null;
            td = m.R.GetTypeDefinition(outer);
            if (!IsSumType(m, td) || td.GetGenericParameters().Count != arity) return null;
            open = m.TypeName(outer);
        }
        return !td.BaseType.IsNil && m.TypeName(td.BaseType) == "System.Object" &&
            !m.Has(td.GetCustomAttributes(), "CompilationRepresentationAttribute") && InvariantOf(open) == null ? open : null;
    }

    string? ClosedUnionRoot(string type)
    {
        if (!type.EndsWith('>') || type.Contains('!')) return null;
        string open = OpenName(type);
        return GenericUnionRoot(open) is string root ? root + type[open.Length..] : null;
    }

    string[] OwnerArguments(Frame frame, string[] arguments)
    {
        if (frame.TypeArgs.Length > 0 && arguments.Any(t => t.Contains('!')) &&
            GenericUnionRoot(DeclaringType(frame.Method)) != null)
        {
            if (!arguments.SequenceEqual(Enumerable.Range(0, frame.TypeArgs.Length).Select(i => "!" + i)))
                throw new Unsupported("unresolved F# union type arguments");
            return frame.TypeArgs;
        }
        return arguments;
    }

    // Generated singleton initialization is harmless for payload factories.
    // Verify the entire initializer and tag constructor, without inventing
    // shared static values across instantiations. Static reads still fail.
    bool OnlyUnionTags(Module m, TypeDefinitionHandle owner)
    {
        var td = m.R.GetTypeDefinition(owner);
        if (!m.IsFSharp || m.Name == "FSharp.Core" || !IsSumType(m, td) || td.GetGenericParameters().Count != 1 ||
            CctorOf(m, owner) is not { } init) return false;
        string self = m.TypeName(owner) + "<!0>";
        var body = m.Pe.GetMethodBody(m.R.GetMethodDefinition(init.H).RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0 ||
            Instructions(new Frame { Method = init, Il = body.GetILReader() }, annotated: false) is not { } code ||
            code.Count < 4 || code.Count % 3 != 1 || code[^1].Code != ILOpCode.Ret) return false;
        for (int i = 0; i < code.Count - 1; i += 3)
        {
            if (code[i].Code is < ILOpCode.Ldc_i4_m1 or > ILOpCode.Ldc_i4 ||
                code[i + 1].Code != ILOpCode.Newobj || code[i + 2].Code != ILOpCode.Stsfld ||
                !FieldName(m, code[i + 2].Operand).StartsWith(self + "::_unique_", StringComparison.Ordinal)) return false;
            var call = world.Resolve(m, MetadataTokens.EntityHandle(code[i + 1].Operand));
            if (call.Def is not { } ctor || ctor.M != m || !IsCtor(ctor) || call.TypeArgs is not ["!0"] ||
                call.Sig.ParameterTypes is not ["Int32"] || DeclaringType(ctor) != m.TypeName(owner) || !IsGenerated(ctor))
                return false;
            var b = m.Pe.GetMethodBody(m.R.GetMethodDefinition(ctor.H).RelativeVirtualAddress);
            if (b.ExceptionRegions.Length != 0 ||
                Instructions(new Frame { Method = ctor, Il = b.GetILReader() }, annotated: false) is not
                [{ Code: ILOpCode.Ldarg_0 }, { Code: ILOpCode.Call } parent, { Code: ILOpCode.Ldarg_0 },
                 { Code: ILOpCode.Ldarg_1 }, { Code: ILOpCode.Stfld } store, { Code: ILOpCode.Ret }] ||
                !ObjectCtor(world.Resolve(m, MetadataTokens.EntityHandle(parent.Operand))) ||
                FieldName(m, store.Operand) != self + "::_tag") return false;
        }
        return true;
    }
}
