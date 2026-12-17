using System.Collections.Immutable;
using System.Numerics;
using System.Reflection.Metadata;

sealed partial class Proof
{
    // The key is the record's entire logical layout, with singleton IDs for
    // union fields. An allocation address is never part of the record key.
    sealed record MachineField(string Name, int High, MachineDomain Domain)
    {
        public int Low => HistoryChecks.FieldLow(High, Domain.Bits);
        public ulong Read(BigInteger value) => (ulong)((value >> Low) & ConstantBits.Mask(Domain.Bits));
    }
    sealed record RecordShape(Layout Layout, MachineField[] Fields);

    bool RecordState(string type) => world.Types.GetValueOrDefault(type) is { } def && def.M.IsFSharp &&
        def.M.HasFSharpKind(def.M.R.GetTypeDefinition(def.H), Module.FSharpKind.RecordType);

    static HashSet<string> ReadOnlyProperties(Module m, TypeDefinition td) =>
        td.GetProperties().Select(m.R.GetPropertyDefinition)
            .Where(p => p.GetAccessors().Setter.IsNil).Select(p => m.R.GetString(p.Name)).ToHashSet();

    MachineDomain StateDomain(string type)
    {
        if (!RecordState(type)) return DomainOf(type);
        var layout = LayoutOf(type);
        var (m, h) = world.Types[type]!.Value;
        var td = m.R.GetTypeDefinition(h);
        var properties = ReadOnlyProperties(m, td);
        if (!MachineRules.ImmutableRecord(layout.IsValueType, IsSealed(type), layout.Fields.Count, InvariantOf(type) != null))
            throw new Unsupported($"[StateMachine] needs an immutable reference record without a type invariant for {type}");
        var identityFields = td.GetFields().Select(m.R.GetFieldDefinition)
            .Where(f => f.DecodeSignature(new TypeText(m), null) == "UInt64")
            .Select(f => m.R.GetString(f.Name)).ToHashSet();
        var fields = new List<MachineField>();
        foreach (var (backing, offset, slot) in layout.Fields)
        {
            if (!backing.EndsWith('@') || !properties.Contains(backing[..^1]))
                throw new Unsupported($"[StateMachine] needs immutable record fields for {type}");
            string name = backing[..^1];
            var domain = identityFields.Contains(backing) ? IdentityDomain()
                : slot.Type == "Boolean" ? BooleanDomain()
                : slot.Type is string ft && MachineType(ft) ? DomainOf(ft)
                : throw new Unsupported($"[StateMachine] needs a Boolean, uint64, enum or fieldless union for {type}.{name}");
            if (!HistoryChecks.FieldAllowed(slot.Bits, domain.Bits, offset, layout.Size))
                throw new Unsupported($"unknown record field layout for {type}.{name}");
            fields.Add(new(name, HistoryChecks.FieldEnd(offset, slot.Bits, layout.Size), domain));
        }
        return new(SlotOf(type), new()) { Record = new(layout, fields.ToArray()) };
    }

    MachineDomain BooleanDomain() => new(SlotOf("Boolean"), new() { [0] = "false", [1] = "true" });

    Val RecordInput(RecordShape record)
    {
        var layout = record.Layout;
        var bits = _s.Fresh("machineState", HistoryChecks.RecordWidth(layout.Size));
        int region = _regions.Count;
        _regions.Add(new("state", Smt.Const((ulong)layout.Size, 64), IsObject: true, Logical: true,
            Fields: layout, Exact: true, PreExisting: true));
        var at = new RefV(region, Smt.Const(0, 64));
        _constantMem[region] = StoreMem(ImmutableDictionary<int, string>.Empty, region, at.Offset, bits, layout.Size)[region];
        return new("object", 0, null, Ref: at, Null: Cond.False);
    }

    Val RecordResult(RecordShape record, Return ret, MethodRef method)
    {
        Val obj = ret.RequireValue();
        Val id = ObjectId(obj) ?? throw new Unsupported("unknown state record reference");
        Val bits = Smt.Const(0, HistoryChecks.RecordWidth(record.Layout.Size));
        Cond valid = Cond.False;
        foreach (int region in ObjectRegions(obj))
        {
            if (_regions[region].Fields?.Type != record.Layout.Type || !_regions[region].Exact)
                throw new Unsupported("unknown state record layout");
            var selected = _s.Compare("=", id, IdOf(region));
            var data = LoadMem(ret.Mem, new(region, Smt.Const(0, 64)), record.Layout.Size);
            bits = _s.Ite(selected, data, bits);
            valid = _s.Or(valid, selected);
        }
        _obligations.Add(new(ret.Path, valid, "invalid state record", Short(method.Key), method, -1));
        foreach (var field in record.Fields)
        {
            var domain = field.Domain;
            if (!MachineRules.NeedsMembership(domain.IsUnion, domain.Slot.Type == "Boolean")) continue;
            var value = _s.Name($"((_ extract {field.High} {field.Low}) {bits.Smt})", domain.Bits);
            _obligations.Add(new(_s.And(ret.Path, valid), domain.Contains(_s, value),
                $"invalid state field {field.Name}", Short(method.Key), method, -1));
        }
        return bits;
    }

    IEnumerable<Callee> Initializers(MethodRef apply, string type, string name)
    {
        var m = apply.M;
        var owner = m.R.GetTypeDefinition(m.R.GetMethodDefinition(apply.H).GetDeclaringType());
        return owner.GetMethods().Where(h => m.R.StringComparer.Equals(m.R.GetMethodDefinition(h).Name, name))
            .Select(h => world.Resolve(m, h)).Where(fn => MachineRules.Initializer(fn.HasThis,
                fn.Sig.GenericParameterCount, fn.Sig.ParameterTypes.Length, fn.Sig.ReturnType == type));
    }

    MethodRef Initializer(Machine machine, MethodRef apply, string type)
    {
        var matches = Initializers(apply, type, machine.Start).ToArray();
        if (matches is not [var init] || Contracts(init.RequireDefinition()).Has)
            throw new Unsupported($"[StateMachine] needs a pure '{machine.Start}()' returning {TypeShort(type)} in the same module");
        return init.RequireDefinition();
    }

    void BuildInitial(Machine machine, MethodRef apply, RecordShape record)
    {
        var method = Initializer(machine, apply, record.Layout.Type);
        var returns = Run(method, [], [], Cond.True, ImmutableDictionary<int, string>.Empty);
        var initial = Smt.Const(0, machine.State.Bits);
        var returned = Cond.False;
        foreach (var ret in returns)
        {
            initial = _s.Ite(ret.Path, RecordResult(record, ret, method), initial);
            returned = _s.Or(returned, ret.Path);
        }
        _obligations.Add(new(DefinedExecution(), returned, "initializer did not return", Short(method.Key), method, -1));
        _s.Defs.Append($"(define-fun machineInitial () (_ BitVec {machine.State.Bits}) {initial.Smt})\n");
        machine.InitialChecks = _obligations.Count;
    }

    // Resolve the initializer independently of any command or reachable
    // state. Do not pick one arbitrary model if its value is ambiguous.
    BigInteger InitialRecord(Machine machine, int budget)
    {
        string prefix = $"(set-option :produce-models true)\n(set-option :timeout {budget})\n" + _s.Defs;
        var answers = Solve(prefix + "(echo \"#0\")\n(check-sat)\n(get-value (machineInitial))\n", [0], null, out var failure, [0]);
        if (!HistoryChecks.ValidInitial(failure != null, failure == null ? answers[0].Answer : "", excluding: false))
            throw new Unsupported(failure ?? "could not resolve the initial state record");
        var value = StateValue(answers[0].Model, "machineInitial");
        string exclude = $"(assert (not (= machineInitial {machine.Key(value)})))\n";
        answers = Solve(prefix + exclude + "(echo \"#0\")\n(check-sat)\n", [0], "unsat", out failure);
        if (!HistoryChecks.ValidInitial(failure != null, failure == null ? answers[0].Answer : "", excluding: true))
            throw new Unsupported(failure ?? "could not establish a unique initial state record");
        return value;
    }

    string StateName(MachineDomain domain, BigInteger value, IdentityNames? names = null) => domain.Record is { } record
        ? "{ " + string.Join(", ", record.Fields.Select(f => $"{f.Name} = {MachineName(f.Domain, f.Read(value), names)}")) + " }"
        : MachineName(domain, (ulong)value);
}
