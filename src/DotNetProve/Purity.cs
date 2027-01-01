using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Module
{
    // Only the assembly being proved opts in. The signature selects a
    // proof obligation, never an assumption about a call to another DLL.
    readonly HashSet<MethodDefinitionHandle> _fsharpPurity = new();
    public bool PureByConvention(MethodDefinitionHandle method) => _fsharpPurity.Contains(method);

    public void EnableFSharpPurity()
    {
        // Impure opts out of inferred checks only. An explicit Pure mark
        // still selects the method, including marks on its declaring type.
        bool OptedOut(CustomAttributeHandleCollection attrs) => Has(attrs, "ImpureAttribute", exact: true);
        var optedOutAccessors = new HashSet<MethodDefinitionHandle>();
        foreach (var handle in R.PropertyDefinitions)
        {
            var property = R.GetPropertyDefinition(handle);
            if (!OptedOut(property.GetCustomAttributes())) continue;
            var accessors = property.GetAccessors();
            optedOutAccessors.Add(accessors.Getter);
            optedOutAccessors.Add(accessors.Setter);
        }
        foreach (var h in R.MethodDefinitions)
        {
            var md = R.GetMethodDefinition(h);
            if (md.RelativeVirtualAddress == 0 || HasAttribute(h, "ConcurrentProveAttribute") || RequiresPurity(h) ||
                IsOpaqueHelper(h) || optedOutAccessors.Contains(h) || OptedOut(md.GetCustomAttributes()) ||
                Has(md.GetCustomAttributes(), "CompilerGeneratedAttribute")) continue;
            // F# emits closure classes, state machines and lifted functions
            // with an @ in their generated names.
            var owner = md.GetDeclaringType();
            if (R.GetString(md.Name).Contains('@') || TypeName(owner).Contains('@') ||
                Has(R.GetTypeDefinition(owner).GetCustomAttributes(), "CompilerGeneratedAttribute")) continue;
            var sig = md.DecodeSignature(new TypeText(this), null);
            // A sole () normally compiles away. A unit argument in a
            // curried function can survive as Microsoft.FSharp.Core.Unit.
            if (sig.ParameterTypes.Contains("Microsoft.FSharp.Core.Unit")) continue;
            // The receiver is an input for a record query such as r.Total
            // or r.Total(). Keep zero-argument module functions excluded.
            if (sig.ParameterTypes.Length == 0 && (!sig.Header.IsInstance ||
                !HasFSharpKind(R.GetTypeDefinition(owner), FSharpKind.RecordType))) continue;
            string result = sig.ReturnType;
            if (result.EndsWith('>') && World.GenericArgsAt(result) is >= 0 and int lt)
                result = result[..lt];
            if (result is "Void" or "Microsoft.FSharp.Core.Unit"
                or "System.Threading.Tasks.Task" or "System.Threading.Tasks.Task`1"
                or "System.Threading.Tasks.ValueTask" or "System.Threading.Tasks.ValueTask`1"
                or "Microsoft.FSharp.Control.FSharpAsync`1") continue;
            _fsharpPurity.Add(h);
        }
    }

    // Property and event annotations live on the metadata row, not on the
    // accessor methods. Deterministic implies the same purity obligation
    // for callers and for the contract retry when comparison is unsupported.
    HashSet<MethodDefinitionHandle>? _pure;
    public bool RequiresPurity(MethodDefinitionHandle method)
    {
        if (PureByConvention(method)) return true;
        return LazyInitializer.EnsureInitialized(ref _pure, ReadPureMethods).Contains(method);
    }

    HashSet<MethodDefinitionHandle> ReadPureMethods()
    {
        bool Marked(CustomAttributeHandleCollection attributes) =>
            Has(attributes, "System.Diagnostics.Contracts.PureAttribute", exact: true);
        var pure = new HashSet<MethodDefinitionHandle>();
        foreach (var handle in R.TypeDefinitions)
        {
            var type = R.GetTypeDefinition(handle);
            bool all = Marked(type.GetCustomAttributes());
            foreach (var h in type.GetMethods())
                if (all || Marked(R.GetMethodDefinition(h).GetCustomAttributes()) || HasAttribute(h, "DeterministicAttribute"))
                    pure.Add(h);
            foreach (var ph in type.GetProperties())
            {
                var property = R.GetPropertyDefinition(ph);
                if (!Marked(property.GetCustomAttributes())) continue;
                var accessors = property.GetAccessors();
                pure.Add(accessors.Getter);
                pure.Add(accessors.Setter);
            }
            foreach (var eh in type.GetEvents())
            {
                var ev = R.GetEventDefinition(eh);
                if (!Marked(ev.GetCustomAttributes())) continue;
                var accessors = ev.GetAccessors();
                pure.Add(accessors.Adder);
                pure.Add(accessors.Remover);
                pure.Add(accessors.Raiser);
            }
        }
        pure.Remove(default);
        return pure;
    }
}

sealed partial class Proof
{
    // An empty write frame protects all memory present on entry, including
    // objects reached later through fields. Locals and new objects are free
    // to change. A constructor also initializes its own receiver.
    WriteFrame? _purity;

    // A static counter may have any entry value. A store ends the path
    // with a purity violation, so every read on a surviving path sees the
    // same value. Keep the usual restrictions for references and addresses.
    readonly Dictionary<(Module, int), Val> _staticInputs = new();
    Val? ReadMutableStatic(Module m, int token)
    {
        // Reconstructing an existing object's readonly fields runs its
        // constructor in the past. A mutable static could have changed since.
        if (_constructing > 0) return null;
        if (_staticInputs.TryGetValue((m, token), out var value)) return value;
        var h = MetadataTokens.EntityHandle(token);
        if (h.Kind != HandleKind.FieldDefinition) return null;
        string field = FieldName(m, token);
        var fd = m.R.GetFieldDefinition((FieldDefinitionHandle)h);
        var owner = fd.GetDeclaringType();
        bool external = _deterministic && (fd.Attributes & System.Reflection.FieldAttributes.InitOnly) == 0 && SettableOutside(m, fd);
        if (!external && !MayWriteStatic(m, owner, field) || Statics(m, owner) == null) return null;
        Slot slot = SlotOf(fd.DecodeSignature(new TypeText(m), null));
        if (slot.Kind != 's' || slot.Type is not (null or "Boolean") || slot.Number != NumberKind.Bits) return null;
        string name = "in_" + SmtName(_deterministic ? $"{(_secondCall ? "second" : "first")} call {field}" : field);
        _inputs.Add((name, slot, slot.Bits));
        var raw = FreshScalar(name, slot);
        if (slot.Type == "Boolean")
            _s.Defs.Append($"(assert (bvule {raw.Smt} (_ bv1 8)))\n");
        return _staticInputs[(m, token)] = _s.Resize(raw, slot.StackWidth, slot.Signed);
    }

    string PurityPromise => _machine?.Aggregate != null ? "[Aggregate] purity"
        : _machine != null ? "[StateMachine] purity"
        : _rules != null ? "[DecisionTable] purity"
        : Marked("DeterministicAttribute") ? "[Deterministic] purity"
        : _equivalentTo != null ? "[EquivalentTo] purity"
        : _self.M.PureByConvention(_self.H) ? "F# purity convention" : "[Pure]";

    void CheckPurity(State st, Cond allowed, string effect, MethodRef method, int pc, ProofCaller? caller = null,
        bool blocksComparison = true)
    {
        if (_quiet > 0)
            throw new Unsupported($"a possible side effect in a contract expression under {PurityPromise}");
        Oblige(st, allowed, $"violates {PurityPromise}: {effect}", method, pc, caller: caller, blocksComparison: blocksComparison);
    }
}
