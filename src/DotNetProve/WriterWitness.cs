using System.Collections.Immutable;
using System.Reflection;

sealed partial class Proof
{
    (Unsupported Error, int Region)? _openCall;
    (string Name, MethodRef? Ctor)? _writerSample;

    // An unknown override prevents a universal proof. A single concrete
    // writer can still refute the spec. Retry from entry with a fresh heap,
    // leaving the original skip intact unless the solver finds a failure.
    public (Proof Proof, string Result)? WriterCounterexample(Unsupported error, Func<Proof, string> run)
    {
        if (_openCall is not { } call || call.Error != error || _objectInputs is not [var input]
            || _regions[call.Region].Fields is not { } layout || FrameworkTextWriter() == null
            || IsA(layout.Type, TextWriterType, cases: false) != true
            || (_regions[call.Region].Name != input.Name &&
                (!_writerInputs.TryGetValue(input.Name, out var writer) || !ObjectRegions(writer).Contains(call.Region))))
            return null;
        // Model one writer, including every name for it in this alias case.
        // A second independent object would need its own initial state.
        var method = _code.R.GetMethodDefinition(_self.H);
        var (names, slots, blocks) = _parameters;
        int owner = Array.IndexOf(names, input.Name);
        if ((method.Attributes & MethodAttributes.Static) == 0 || owner < 0
            || slots.Any(s => s.Kind is not ('r' or 's' or 't') || IsStruct(s))
            || _deterministic || _equivalentTo != null || _rules != null || _machine != null || _mutationTrial)
            return null;
        for (int i = 0; i < slots.Length; i++)
            if (slots[i].Kind == 'r' && (IsA(slots[i].RequireType(), TextWriterType, cases: false) != true ||
                i != owner && (blocks[i] < 0 || blocks[i] != blocks[owner])))
                return null;

        foreach (var ctor in WriterConstructors(layout.Type))
        {
            string type = ctor == null ? TextWriterType + "/NullTextWriter" : DeclaringType(ctor);
            if (slots.Any(s => s.Kind == 'r' && IsA(type, s.RequireType(), cases: false) != true)) continue;
            var candidate = new Proof(world, nativeWidth)
            {
                AliasCase = AliasCase, RecursivePeers = RecursivePeers, _writerSample = (input.Name, ctor)
            };
            try
            {
                string result = run(candidate);
                if (candidate.Refuted && candidate.Found.Count != 0 && candidate.Bound == null
                    && candidate.Relies.Count == 0 && candidate.OpaqueAssumptions.Count == 0
                    && candidate.Found.All(f => f.At == _self && f.Answer == "sat" && !f.UnderInvariant &&
                        (f.Failure == "returns false" || f.Failure?.StartsWith("breaks its Ensures", StringComparison.Ordinal) == true)))
                {
                    candidate._replayWriter?.Invoke();
                    return (candidate, result);
                }
            }
            catch (Exception ex) when (ex is Unsupported or PossibleEscape) { }
        }
        return null;
    }

    // Only the framework singleton and constructible classes in the
    // checked assembly. Nothing here implies that this list is exhaustive.
    IEnumerable<MethodRef?> WriterConstructors(string type)
    {
        if (type == TextWriterType) yield return null;
        foreach (var handle in _code.R.TypeDefinitions)
        {
            var definition = _code.R.GetTypeDefinition(handle);
            if ((definition.Attributes & TypeAttributes.Abstract) != 0 || definition.GetGenericParameters().Count != 0)
                continue;
            string name = _code.TypeName(handle);
            if (world.Types.GetValueOrDefault(name)?.M != _code || IsA(name, type, cases: false) != true
                || world.ByKey(name + "::.ctor()Void") is not { } ctor || ctor.M != _code) continue;
            var attrs = _code.R.GetMethodDefinition(ctor.H).Attributes;
            if ((attrs & MethodAttributes.MemberAccessMask) == MethodAttributes.Public) yield return ctor;
        }
    }

    Val SampleWriter(MethodRef? ctor, ref ImmutableDictionary<int, string> mem)
    {
        if (ctor == null) return NullWriter() ?? throw new Unsupported("missing TextWriter.Null");
        string type = DeclaringType(ctor);
        if (Contracts(ctor).Has || InvariantOf(type) != null)
            throw new Unsupported("writer construction needs a contract");
        var layout = LayoutOf(type);
        int region = _regions.Count;
        _regions.Add(new(type, Smt.Const((ulong)layout.Size, 64), IsObject: true, Logical: true,
            Fields: layout, Exact: true, PreExisting: true));
        var writer = new Val("object", 0, null, Ref: new(region, Smt.Const(0, 64)));
        var returns = Run(ctor, [writer], [], Cond.True, mem.SetItem(region, ZeroMem()));
        if (returns is not [{ Path.K: true } result])
            throw new Unsupported("writer constructor may not complete");
        mem = result.Mem;
        return writer;
    }
}
