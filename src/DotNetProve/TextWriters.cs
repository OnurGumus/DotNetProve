using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    const string TextWriterType = "System.IO.TextWriter";

    // An open TextWriter can be the singleton or an unknown subclass.
    // Keep the latter distinct only when both alternatives are modelled.
    readonly HashSet<int> _otherWriters = [];
    readonly Dictionary<string, Val> _writerInputs = [];
    readonly HashSet<(int Region, string Type)> _writerAlternatives = [];

    (Module M, TypeDefinitionHandle H)? FrameworkTextWriter() =>
        world.FrameworkCoreVersion != null && !world.AmbiguousStorage.Contains(TextWriterType)
        && world.Types.GetValueOrDefault(TextWriterType) is { } writer
        && writer.M == world.Types.GetValueOrDefault("System.Object")?.M ? writer : null;

    Val? NullWriter() => FrameworkTextWriter() is { } writer
        ? Statics(writer.M, writer.H)?.GetValueOrDefault(TextWriterType + "::Null") : null;

    // Close and Dispose call the virtual Dispose(bool) before handing the
    // receiver to the GC. Only the latter step is inert for a non-null
    // writer whose exact class still uses Object's empty finalizer.
    bool WriterWithoutFinalizer(MethodRef caller, Callee call, Val value)
    {
        if (caller.Key is not ("System.IO.TextWriter::Dispose()Void" or "System.IO.TextWriter::Close()Void")
            || FrameworkTextWriter() is not { } writer || caller.M != writer.M || call.Def?.M != writer.M
            || value.Ref is not { } at || Smt.NullOf(value).K != false
            || _regions[at.Mem] is not { IsObject: true, Exact: true, Fields.Type: { } type }
            || IsA(type, TextWriterType, cases: false) != true
            || world.ByKey("System.Object::Finalize()Void") is not { } root || root.M != writer.M)
            return false;
        return Override(world.Resolve(root.M, root.H), type).Def == root;
    }

    // F# emits UnboxGeneric for :?> to a class that rejects null. Its
    // null check precedes the CLR cast. Leave special null representations,
    // value types and other instantiations to the normal call machinery.
    bool NonNullWriterCast(Module caller, Callee call, string type) =>
        !call.HasThis && call.Key == "Microsoft.FSharp.Core.LanguagePrimitives/IntrinsicFunctions::UnboxGeneric(Object)!!0`1"
        && FSharpMember(call) && FrameworkTextWriter() != null && NeverNullInFSharp(caller, type)
        && IsA(type, TextWriterType, cases: false) == true
        && world.Types.GetValueOrDefault(type) is { } target
        && target.M.Has(target.M.R.GetTypeDefinition(target.H).GetCustomAttributes(),
            "Microsoft.FSharp.Core.CompilationMappingAttribute", exact: true);

    // A type test may run inside a helper or a checked contract. Restart
    // with that subclass represented from entry, so earlier aliases and
    // writes still refer to the same object. Each retry adds a new type.
    string[] _testedWriters = [];
    (Unsupported Error, string Type)? _writerTest;

    Unsupported OpenTypeTest(int region, string target, string message)
    {
        var source = _regions[region];
        string own = source.RequireLayout().Type;
        var error = new Unsupported(message);
        if (source.PreExisting && !_testedWriters.Contains(target) && target != TextWriterType + "/NullTextWriter"
            && FrameworkTextWriter() != null && IsA(own, TextWriterType, cases: false) == true
            && IsA(target, own, cases: false) == true)
            _writerTest = (error, target);
        return error;
    }

    public Proof? RefineWriter(Unsupported error) =>
        _writerTest is { } test && test.Error == error ? Restart(PruneCalls, [.. _testedWriters, test.Type]) : null;

    // A method may test several unrelated writer classes. A reference
    // declared as an intermediate class can hold only its own descendants.
    string[] WriterSubtypes(string type) =>
        _testedWriters.Length == 0 || IsA(type, TextWriterType, cases: false) != true ? [] :
        _testedWriters.Where(t => t != type && IsA(t, type, cases: false) == true).ToArray();

    // For nested tests, the open parent represents only instances that
    // did not match any of its separately modelled subclasses.
    void MarkWriterRegion(int region, string[] alternatives)
    {
        if (_regions[region].Exact) return;
        _otherWriters.Add(region);
        string own = _regions[region].RequireLayout().Type;
        foreach (string type in alternatives)
            if (type != own && IsA(type, own, cases: false) == true)
                _writerAlternatives.Add((region, type));
    }

    // Wait until shared argument layouts and possible aliases of the
    // newline array are known. At most one distinct input region can be
    // TextWriter.Null. All names for that region make the same choice.
    void BindWriterInputs(List<int> objects, Slot[] slots, Val[] args)
    {
        Val? writerAlias = null;
        foreach (int i in objects)
        {
            if (args[i].Ref is not { } at || _regions[at.Mem] is not { Exact: false, Fields.Type: { } own }
                || own != TextWriterType && _testedWriters.Length == 0)
                continue;
            var subtypes = WriterSubtypes(own);
            if (own != TextWriterType && subtypes.Length == 0) continue;
            var group = objects.Where(j => args[j].Ref?.Mem == at.Mem).ToArray();
            // The receiver of a constructor is still being initialized.
            if (group.Contains(0) && IsCtor(_self)) continue;
            var sink = own == TextWriterType ? NullWriter() : null;
            if (own == TextWriterType && (sink?.Ref == null ||
                group.Any(j => IsA(TextWriterType + "/NullTextWriter", slots[j].RequireType()) != true))) continue;
            var alternatives = subtypes.Where(t => group.All(j => IsA(t, slots[j].RequireType()) == true)).ToArray();
            if (sink == null && alternatives.Length == 0) continue;
            Cond present = _s.Not(Smt.NullOf(args[i]));
            Val choice = args[i];
            string name = _regions[at.Mem].Name;
            foreach (string type in alternatives)
            {
                int region = MakeObject($"{InputName(name)} as {TypeShort(type)}", type, IsSealed(type));
                MarkWriterRegion(region, alternatives);
                var instance = new Val("object", 0, null, Ref: new(region, Smt.Const(0, 64)));
                choice = _s.Ite(_s.And(present, _s.FreshBool($"writerType{region}")), instance, choice);
            }
            if (sink != null)
            {
                writerAlias ??= _s.Fresh("writerAlias", 32);
                var selected = _s.Compare("=", writerAlias, IdOf(at.Mem));
                choice = _s.Ite(_s.And(selected, present), sink, choice);
            }
            _writerInputs.Add(name, choice);
            MarkWriterRegion(at.Mem, alternatives);
            foreach (int j in group) args[j] = choice;
        }
    }

    // The unused representative's fields say nothing about the singleton.
    string? DescribeWriter(string name, Func<string, string?> read)
    {
        if (!_writerInputs.TryGetValue(name, out var input)
            || read(input.Smt) is not string value || Literal(value) is not BigInteger id)
            return null;
        int region = ObjectRegions(input).FirstOrDefault(k => IdOf(k).K == (ulong)id, -1);
        if (region < 0) return null;
        if (_regions[region].Fields?.Type == TextWriterType) return "another TextWriter";
        return _staticObjects.Contains(region) ? "TextWriter.Null" : TypeShort(_regions[region].RequireLayout().Type);
    }

    // Only the singleton sees the zero-initialized buffer. Keep the null
    // store in memory, and still check every other writer's required field.
    bool InitialNullWriterBuffer(MethodRef method, int region, string field) =>
        field == TextWriterType + "::CoreNewLine" && method.Key == TextWriterType + "::.ctor()Void"
        && world.FrameworkCoreVersion != null && method.M == world.Types.GetValueOrDefault("System.Object")?.M
        && _regions[region].Fields?.Type == TextWriterType + "/NullTextWriter"
        && _statics.GetValueOrDefault((method.M, method.M.R.GetMethodDefinition(method.H).GetDeclaringType()))
            ?.GetValueOrDefault(TextWriterType + "::s_coreNewLine") == NullLiteral;

    // Resolve only the framework field, then apply the usual static
    // initialization and write checks to its definition in CoreLib.
    (Module, FieldDefinitionHandle)? NullWriterField(Module m, int token)
    {
        if (!FrameworkFieldReference(m, token, TextWriterType, "Null")
            || FieldTypeOf(m, token) != TextWriterType || FrameworkTextWriter() is not { } writer)
            return null;
        var reader = writer.M.R;
        foreach (var h in reader.GetTypeDefinition(writer.H).GetFields())
        {
            var field = reader.GetFieldDefinition(h);
            const FieldAttributes flags = FieldAttributes.Static | FieldAttributes.InitOnly;
            if (reader.StringComparer.Equals(field.Name, "Null") && (field.Attributes & flags) == flags
                && field.DecodeSignature(new TypeText(writer.M), null) == TextWriterType)
                return (writer.M, h);
        }
        return null;
    }

    // CoreLib constructs the null writer *before* assigning the shared
    // newline buffer. Run its actual constructor and both stores. Only
    // the conversion from a literal to a shared mutable array is special.
    (int Literal, int Store, int Length)? TextWriterStartup(Module m, MethodDefinitionHandle ctor, MethodBodyBlock body)
    {
        // Determinism would need a separate snapshot of the mutable
        // buffer for each call.
        if (_deterministic || world.FrameworkCoreVersion == null ||
            world.Types.GetValueOrDefault("System.Object")?.M != m) return null;
        var frame = new Frame { Method = world.Resolve(m, ctor).RequireDefinition(), Il = body.GetILReader() };
        if (body.ExceptionRegions.Length != 0 || Instructions(frame, annotated: true) is not [
            { Code: ILOpCode.Newobj, Call: "System.IO.TextWriter/NullTextWriter::.ctor()Void" },
            { Code: ILOpCode.Stsfld } singleton, { Code: ILOpCode.Ldstr } literal,
            { Code: ILOpCode.Call, Call: "System.String::ToCharArray()Char[]" },
            { Code: ILOpCode.Stsfld } array, { Code: ILOpCode.Ret }]
            || FieldName(m, singleton.Operand) != "System.IO.TextWriter::Null"
            || FieldName(m, array.Operand) != "System.IO.TextWriter::s_coreNewLine")
            return null;
        string newline = m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(literal.Operand)));
        return newline is "\n" or "\r\n" ? (literal.Pc, array.Pc, newline.Length) : null;
    }

    Val TextWriterBuffer(int characters)
    {
        // A subclass can expose and mutate the protected array. Its length
        // is fixed, but it may already alias an input and contain any chars.
        Val length = Smt.Const((ulong)characters, 32);
        int region = _regions.Count;
        _regions.Add(new("TextWriter newline", ScaledBytes(length, 2), PreExisting: true,
            ArrayOf: "Char", ArrayLen: length, ElemBytes: 2));
        _poolMem[region] = _s.FreshMem("textWriterNewLine_mem");
        Val Buffer(int k, Val count) => new("array", 0, null, Span: new(k, Smt.Const(0, 64), count, 2));
        Val buffer = Buffer(region, length);
        for (int k = 0; k < region; k++)
            if (_regions[k] is { PreExisting: true, ArrayOf: "Char", ArrayLen: { } size })
            {
                var alias = _s.And(_s.Compare("=", size, length), _s.FreshBool($"textWriterAlias{k}"));
                buffer = _s.Ite(alias, Buffer(k, size), buffer);
            }
        return buffer;
    }
}
