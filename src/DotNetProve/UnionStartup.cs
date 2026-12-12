using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // An F# union triggers its file's startup code by touching the same
    // init@ field twice at the very end of its static constructor.
    readonly Dictionary<(Module, TypeDefinitionHandle), MethodRef> _unionFiles = new();

    MethodRef UnionFile(Module m, TypeDefinitionHandle union)
    {
        if (!m.IsFSharp) return null;
        if (_unionFiles.TryGetValue((m, union), out var known)) return known;
        _unionFiles[(m, union)] = null;
        if (!IsSumType(m, m.R.GetTypeDefinition(union)) || CctorOf(m.TypeName(union)) is not { } ctor)
            return null;
        var body = m.Pe.GetMethodBody(m.R.GetMethodDefinition(ctor.H).RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0) return null;
        var ins = Instructions(new Frame { Method = ctor, Il = body.GetILReader() }, annotated: false);
        if (ins is not [.., { Code: ILOpCode.Ldc_i4_0 }, { Code: ILOpCode.Stsfld } store,
            { Code: ILOpCode.Ldsfld } load, { Code: ILOpCode.Pop }, { Code: ILOpCode.Ret }]
            || store.Operand != load.Operand || MetadataTokens.EntityHandle(store.Operand).Kind != HandleKind.FieldDefinition)
            return null;
        var flag = m.R.GetFieldDefinition((FieldDefinitionHandle)MetadataTokens.EntityHandle(store.Operand));
        string file = m.TypeName(flag.GetDeclaringType());
        if (m.R.GetString(flag.Name) != "init@" || !file.StartsWith("<StartupCode$", StringComparison.Ordinal)
            || CctorOf(file) is not { } startup || startup.M != m)
            return null;
        return _unionFiles[(m, union)] = startup;
    }

    // Only inline the generated NewCase factory when its entire body is
    // the argument loads, newobj and ret. The normal static interpreter
    // runs the constructor and verifies its invariant.
    EntityHandle CaseConstructor(Module m, TypeDefinitionHandle union, EntityHandle token)
    {
        var call = world.Resolve(m, token);
        if (call.Def is not { } factory || factory.M != m || call.HasThis
            || call.Sig.ReturnType != m.TypeName(union))
            throw new Unsupported("a call in F# startup code");
        var md = m.R.GetMethodDefinition(factory.H);
        if (md.GetDeclaringType() != union || md.RelativeVirtualAddress == 0
            || !m.Has(md.GetCustomAttributes(), "CompilationMappingAttribute"))
            throw new Unsupported("a non-case factory in F# startup code");
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        var ins = Instructions(new Frame { Method = factory, Il = body.GetILReader() }, annotated: false);
        if (body.ExceptionRegions.Length != 0 || ins is not [.., { Code: ILOpCode.Newobj } make, { Code: ILOpCode.Ret }]
            || ins.Count != call.Sig.ParameterTypes.Length + 2
            || ins.Take(ins.Count - 2).Where((x, i) => x.Argument != i).Any())
            throw new Unsupported("a complex union factory in F# startup code");
        var ctor = MetadataTokens.EntityHandle(make.Operand);
        var target = world.Resolve(m, ctor);
        if (target.Def is not { } def || def.M != m || FSharpUnion(DeclaringType(def)) != m.TypeName(union)
            || !target.Sig.ParameterTypes.SequenceEqual(call.Sig.ParameterTypes))
            throw new Unsupported("a mismatched union factory in F# startup code");
        return ctor;
    }
}
