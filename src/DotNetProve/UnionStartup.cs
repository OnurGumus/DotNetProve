using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // An F# union triggers its file's startup code by touching the same
    // init@ field twice at the very end of its static constructor.
    sealed record UnionTrigger(MethodRef File, int Store, int Load, int Return);
    readonly Dictionary<(Module, TypeDefinitionHandle), UnionTrigger?> _unionFiles = new();
    readonly Dictionary<(Module, TypeDefinitionHandle), string> _startupErrors = new();

    Unsupported StaticInitializationError(Module m, TypeDefinitionHandle type)
    {
        string reason = "the static constructor of " + m.TypeName(type);
        if (_startupErrors.TryGetValue((m, type), out string? detail)) reason += " (" + detail + ")";
        return new Unsupported(reason);
    }

    UnionTrigger? UnionFile(Module m, TypeDefinitionHandle union)
    {
        if (!m.IsFSharp) return null;
        if (_unionFiles.TryGetValue((m, union), out var known)) return known;
        _unionFiles[(m, union)] = null;
        if (!IsSumType(m, m.R.GetTypeDefinition(union))) return null;
        return _unionFiles[(m, union)] = FileTrigger(m, union, moduleOnly: false);
    }

    UnionTrigger? FileTrigger(Module m, TypeDefinitionHandle owner, bool moduleOnly)
    {
        if (CctorOf(m.TypeName(owner)) is not { } ctor || ctor.M != m) return null;
        var body = m.Pe.GetMethodBody(m.R.GetMethodDefinition(ctor.H).RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0) return null;
        var ins = Instructions(new Frame { Method = ctor, Il = body.GetILReader() }, annotated: false)?
            .Where(i => i.Code != ILOpCode.Nop).ToArray();
        if (ins is not [.., { Code: ILOpCode.Ldc_i4_0 }, { Code: ILOpCode.Stsfld } store,
            { Code: ILOpCode.Ldsfld } load, { Code: ILOpCode.Pop }, { Code: ILOpCode.Ret } ret]
            || moduleOnly && ins.Length != 5
            || store.Operand != load.Operand || MetadataTokens.EntityHandle(store.Operand).Kind != HandleKind.FieldDefinition)
            return null;
        var flag = m.R.GetFieldDefinition((FieldDefinitionHandle)MetadataTokens.EntityHandle(store.Operand));
        string file = m.TypeName(flag.GetDeclaringType());
        if (m.R.GetString(flag.Name) != "init@" || !file.StartsWith("<StartupCode$", StringComparison.Ordinal)
            || CctorOf(file) is not { } startup || startup.M != m)
            return null;
        return new UnionTrigger(startup, store.Pc, load.Pc, ret.Pc);
    }

    // Only inline the generated NewCase factory when its entire body is
    // the argument loads, newobj and ret. The normal static interpreter
    // runs the constructor and verifies its invariant.
    EntityHandle CaseConstructor(Module m, TypeDefinitionHandle union, EntityHandle token)
    {
        var call = world.Resolve(m, token);
        Unsupported Refuse(string kind) => new($"{kind} {call.Key} in F# startup code");
        if (call.Def is not { } factory || factory.M != m || call.HasThis
            || call.Sig.ReturnType != m.TypeName(union))
            throw Refuse("a call");
        var md = m.R.GetMethodDefinition(factory.H);
        if (md.GetDeclaringType() != union || md.RelativeVirtualAddress == 0
            || !m.Has(md.GetCustomAttributes(), "CompilationMappingAttribute"))
            throw Refuse("a non-case factory");
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        var ins = Instructions(new Frame { Method = factory, Il = body.GetILReader() }, annotated: false);
        if (body.ExceptionRegions.Length != 0 || ins is not [.., { Code: ILOpCode.Newobj } make, { Code: ILOpCode.Ret }]
            || ins.Count != call.Sig.ParameterTypes.Length + 2
            || ins.Take(ins.Count - 2).Where((x, i) => x.Argument != i).Any())
            throw Refuse("a complex union factory");
        var ctor = MetadataTokens.EntityHandle(make.Operand);
        var target = world.Resolve(m, ctor);
        if (target.Def is not { } def || def.M != m || FSharpUnion(DeclaringType(def)) != m.TypeName(union)
            || !target.Sig.ParameterTypes.SequenceEqual(call.Sig.ParameterTypes))
            throw Refuse("a mismatched union factory");
        return ctor;
    }
}
