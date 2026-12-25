using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // F# passes a generic comparer even when generated Equals ignores it
    // or only forwards it to a field's generated Equals. Check both
    // bodies before substituting the unused argument. Execute both as usual.
    bool UnusedComparer(Module m, BlobReader next, int depth = 4)
    {
        // F# emits tail. for a terminal equality in a separate spec assembly.
        if (next.RemainingBytes < 5) return false;
        int nextOp = next.ReadByte();
        if (nextOp == 0xfe && next.RemainingBytes >= 6 && (0xfe00 | next.ReadByte()) == (int)ILOpCode.Tail)
            nextOp = next.ReadByte();
        // A struct record's Equals is called on its address.
        if (nextOp is not ((int)ILOpCode.Callvirt or (int)ILOpCode.Call)) return false;
        var call = world.Resolve(m, MetadataTokens.EntityHandle(next.ReadInt32()));
        if (call.Def is not { } fn || !call.HasThis || !IsGenerated(fn) || Overridable(fn) ||
            call.Sig.ParameterTypes is not [var type, "System.Collections.IEqualityComparer"] ||
            _machine?.Uses(type) != true && !SingletonUnion(type) && !RecordState(type) ||
            (FSharpUnion(type) != type && !RecordState(type)) || DeclaringType(fn) != type) return false;
        var md = fn.M.R.GetMethodDefinition(fn.H);
        if (!fn.M.R.StringComparer.Equals(md.Name, "Equals") || md.RelativeVirtualAddress == 0) return false;
        var il = fn.M.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
        while (il.RemainingBytes > 0)
        {
            int op = il.ReadByte();
            if (op == 0xfe) op = 0xfe00 | il.ReadByte();
            var code = (ILOpCode)op;
            if (code == ILOpCode.Ldarg_2 && (depth == 0 || !UnusedComparer(fn.M, il, depth - 1)))
                return false;
            // A struct record reads the other value through ldarga. Only the
            // comparer's own slot matters: 0 is this, 1 the other value.
            if (code is ILOpCode.Ldarg_s or ILOpCode.Ldarga_s or ILOpCode.Ldarg or ILOpCode.Ldarga)
            {
                int slot = code is ILOpCode.Ldarg_s or ILOpCode.Ldarga_s ? il.ReadByte() : il.ReadUInt16();
                if (slot > 1) return false;
                continue;
            }
            if (InstructionEffects.MayUseComparer((int)code)) return false;
            if (code == ILOpCode.Switch)
            {
                uint count = il.ReadUInt32();
                int end = InstructionStream.TableEnd(il.Offset, count, il.Length);
                if (end < 0) return false;
                il.Offset = end;
                continue;
            }
            il.Offset += OperandSize(code);
        }
        return true;
    }

    // An observed case without a value matches every payload. A concrete
    // command in a path always carries its payload, including unnamed enums.
    readonly record struct MachineCommand(ulong Case, ulong? Value = null)
    {
        public bool Matches(MachineCommand actual) => MachineRules.MatchesCommand(Case, actual.Case,
            Value == null, actual.Value != null, Value.GetValueOrDefault(), actual.Value.GetValueOrDefault());

        public string Test(MachineDomain commands)
        {
            string tag = $"(= machineCommand {Smt.Const(Case, commands.Bits).Smt})";
            if (Value is not ulong value) return tag;
            var (domain, symbol) = commands.Payloads[Case];
            return $"(and {tag} (= {symbol} {Smt.Const(value, domain.Bits).Smt}))";
        }
    }

    string CommandName(MachineDomain commands, MachineCommand command, IdentityNames? names = null)
    {
        string name = MachineName(commands, command.Case);
        return command.Value is ulong v ? $"{name}({MachineName(commands.Payloads[command.Case].Domain, v, names)})" : name;
    }

    // Enums range over their entire representation. Fieldless F# unions
    // range over the actual singleton objects returned by their case getters.
    // Use the same object IDs as the IL interpreter, including in graph keys.
    sealed record MachineDomain(Slot Slot, Dictionary<ulong, string> Members, int[]? Regions = null)
    {
        public Dictionary<ulong, (MachineDomain Domain, string Symbol)> Payloads { get; init; } = new();

        public MachineCommand ReadCommand(string model)
        {
            ulong key = MachineValue(model, "machineCommand");
            return new(key, Payloads.TryGetValue(key, out var payload) ? MachineValue(model, payload.Symbol) : null);
        }

        public IEnumerable<MachineCommand> Selectors()
        {
            foreach (ulong key in Members.Keys)
            {
                yield return new(key);
                if (Payloads.TryGetValue(key, out var payload))
                    foreach (ulong value in payload.Domain.Members.Keys)
                        yield return new(key, value);
            }
        }

        // Non-singleton case objects are identified by their runtime type.
        public Dictionary<string, ulong> DataCases { get; init; } = new();
        public RecordShape? Record { get; init; }
        public bool IsIdentity => Slot.Type == "UInt64";
        public bool IsChoice => Slot.Kind == 'J';
        public bool IsCSharpUnion { get; init; }
        public bool IsUnion => Regions != null || IsChoice;
        public int Bits => HistoryChecks.StateWidth(Record?.Layout.Size ?? -1, IsUnion, Slot.Bits);
        public bool StandardEquality { get; init; } = true;

        public ulong Named(string name)
        {
            foreach (var pair in Members)
                if (pair.Value == name) return pair.Key;
            throw new Unsupported($"unknown [StateMachine] {(Regions == null ? "enum member" : "union case")} '{Slot.Type}.{name}'");
        }

        public Val Input(Smt smt, string symbol)
        {
            var value = smt.Fresh(symbol, Bits);
            if (MachineRules.NeedsMembership(IsUnion, Slot.Type == "Boolean"))
            {
                var valid = Contains(smt, value);
                smt.Defs.Append($"(assert {valid.Smt})\n");
            }
            return Argument(smt, value);
        }

        public Val Argument(Smt smt, Val value) => Regions == null
            ? smt.Resize(value, Slot.StackWidth, Slot.Signed)
            : new(value.Smt, 0, null, Null: IsCSharpUnion ? smt.Compare("=", value, ZeroIndex) : Cond.False,
                Obj: new(Regions, Type: Slot.RequireType()));

        public Cond Contains(Smt smt, Val value) => Members.Keys.Aggregate(Cond.False,
            (acc, id) => smt.Or(acc, smt.Compare("=", value, Smt.Const(id, Bits))));
    }

    bool MachineType(string type) => EnumType(type) || FSharpUnion(type) == type;

    MachineDomain DomainOf(string type, bool command = false)
    {
        var slot = SlotOf(type);
        if (EnumType(type))
            return new(slot, world.EnumNames[type].ToDictionary(p => HistoryChecks.Member(p.Key, slot.Bits), p => p.Value));

        if (world.Types[type] is not { } definition || StructUnion(type))
            throw new Unsupported($"[StateMachine] needs a reference union for {type}");
        var (m, h) = definition;
        var td = m.R.GetTypeDefinition(h);
        var cases = new SortedDictionary<int, (string Name, MethodRef Factory, string? Field)>();
        foreach (var method in td.GetMethods())
        {
            var md = m.R.GetMethodDefinition(method);
            if (!m.FSharpMapping(md.GetCustomAttributes(), Module.FSharpKind.UnionCase, out int? tag)) continue;
            var fn = world.Resolve(m, method);
            string name = m.R.GetString(md.Name);
            if (fn.HasThis || fn.Sig.ReturnType != type || tag == null || cases.ContainsKey(tag.Value) ||
                !IsGenerated(fn.RequireDefinition()))
                throw new Unsupported($"unrecognized union case for {type}");
            if (fn.Sig.ParameterTypes.Length == 0 && name.StartsWith("get_", StringComparison.Ordinal))
                cases.Add(tag.Value, (name[4..], fn.RequireDefinition(), null));
            else if (command && fn.Sig.ParameterTypes is [var field] && name.StartsWith("New", StringComparison.Ordinal))
                cases.Add(tag.Value, (name[3..], fn.RequireDefinition(), field));
            else
                throw new Unsupported(command ? $"[StateMachine] needs at most one field per command case for {type}"
                    : $"[StateMachine] needs fieldless union cases for {type}");
        }
        if (cases.Count == 0 || !cases.Keys.SequenceEqual(Enumerable.Range(0, cases.Count)))
            throw new Unsupported($"incomplete union case metadata for {type}");

        var members = new Dictionary<ulong, string>();
        var regions = new List<int>();
        if (cases.Values.All(c => c.Field == null) && Singletons(type)?.Count != cases.Count)
            throw new Unsupported($"[StateMachine] needs one singleton per union case for {type}");
        var attributes = td.GetCustomAttributes();
        var payloads = new Dictionary<ulong, (MachineDomain Domain, string Symbol)>();
        foreach (var (tag, (name, factory, field)) in cases)
        {
            int region;
            if (field == null)
            {
                var results = Run(factory, [], [], Cond.True, ImmutableDictionary<int, string>.Empty);
                if (results is not [{ Path.K: true } ret] || ret.RequireValue().Ref is not { Mem: int single } ||
                    Singletons(_regions[single].RequireLayout().Type)?.Contains(single) != true)
                    throw new Unsupported($"unrecognized union case getter {type}.{name}");
                region = single;
            }
            else
            {
                MachineDomain payload = field == "Boolean"
                    ? BooleanDomain()
                    : field == "UInt64" ? IdentityDomain()
                    : MachineType(field) ? DomainOf(field)
                    : throw new Unsupported($"[StateMachine] needs a Boolean, uint64, enum or fieldless union payload for {type}.{name}");
                string symbol = $"machinePayload{tag}";
                region = MakeCommand(factory, payload, symbol);
                payloads.Add(IdOf(region).K!.Value, (payload, symbol));
            }
            if (!members.TryAdd(IdOf(region).K!.Value, name))
                throw new Unsupported($"duplicate union case for {type}");
            regions.Add(region);
        }
        return new(slot, members, regions.ToArray())
        {
            Payloads = payloads,
            StandardEquality = !m.Has(attributes, "NoEqualityAttribute") && !m.Has(attributes, "CustomEqualityAttribute")
        };
    }

    // Each case has an independent symbolic argument. Construct the actual
    // F# object once and keep its field memory for both the step and the spec.
    int MakeCommand(MethodRef factory, MachineDomain payload, string symbol)
    {
        var results = Run(factory, [payload.Input(_s, symbol)], [], Cond.True, ImmutableDictionary<int, string>.Empty);
        if (results is not [{ Path.K: true } ret] || ret.RequireValue().Ref is not { Mem: int region } ||
            ret.Mem.Count != 1 || !ret.Mem.TryGetValue(region, out string? memory) || _regions[region].PreExisting)
            throw new Unsupported($"unrecognized command factory {Short(factory.Key)}");
        _constantMem.Add(region, memory);
        return region;
    }
}
