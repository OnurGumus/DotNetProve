using System.Collections.Immutable;
using System.Reflection;

sealed partial class Proof
{
    bool DataClass(string type) => world.Types.GetValueOrDefault(type) is { } def && !def.M.IsFSharp &&
        !IsValueType(def.M, def.M.R.GetTypeDefinition(def.H)) && ConcreteTypes(type) is { Count: > 0 };

    // Keep the exact graph and its discovery results for the original finite
    // domains. Use induction when a case needs the ordinary object model.
    bool NeedsInduction(string type, bool command)
    {
        if (EnumType(type)) return false;
        bool Simple(string field) => field is "Boolean" or "UInt64" || EnumType(field) ||
            FSharpUnion(field) == field && !NeedsInduction(field, false);
        var (m, h) = world.Types[type]!.Value;
        var td = m.R.GetTypeDefinition(h);
        if (RecordState(type))
            return command || td.GetFields().Select(m.R.GetFieldDefinition)
                .Any(f => (f.Attributes & FieldAttributes.Static) == 0 && !Simple(f.DecodeSignature(new TypeText(m), null)));
        if (FSharpUnion(type) != type) return true;
        foreach (var method in td.GetMethods())
        {
            var md = m.R.GetMethodDefinition(method);
            if (!m.FSharpMapping(md.GetCustomAttributes(), Module.FSharpKind.UnionCase, out _)) continue;
            var fields = world.Resolve(m, method).Sig.ParameterTypes;
            if (fields.Length > 0 && (!command || fields.Length != 1 || !Simple(fields[0]))) return true;
        }
        return false;
    }

    // Use the same symbolic field memory, constructor constraints, strings
    // and nested references as [Prove]. Only the outer case is finite.
    MachineDomain DataDomain(string type)
    {
        if (EnumType(type) || FSharpUnion(type) == type && !NeedsInduction(type, false)) return DomainOf(type);
        if (StructUnion(type) || ConcreteTypes(type) is not { Count: > 0 } types || InvariantOf(type) != null)
            throw new Unsupported($"[StateMachine] needs a closed reference type without a type invariant for {type}");
        if (RecordState(type))
        {
            var (module, handle) = world.Types[type]!.Value;
            var properties = ReadOnlyProperties(module, module.R.GetTypeDefinition(handle));
            if (LayoutOf(type).Fields.Any(f => !f.Name.EndsWith('@') || !properties.Contains(f.Name[..^1])))
                throw new Unsupported($"[StateMachine] needs immutable record fields for {type}");
        }
        var regions = new List<int>();
        var members = new Dictionary<ulong, string>();
        var data = new Dictionary<string, ulong>();
        var selectors = new Dictionary<ulong, (MachineDomain Domain, string Symbol)>();
        var caseNames = new Dictionary<string, int>();
        var singletons = new Dictionary<int, string>();
        if (FSharpUnion(type) == type)
        {
            var (m, h) = world.Types[type]!.Value;
            foreach (var method in m.R.GetTypeDefinition(h).GetMethods())
            {
                var md = m.R.GetMethodDefinition(method);
                if (!m.FSharpMapping(md.GetCustomAttributes(), Module.FSharpKind.UnionCase, out _)) continue;
                var fn = world.Resolve(m, method);
                string name = m.R.GetString(md.Name);
                if (fn.Sig.ParameterTypes.Length != 0)
                {
                    if (!name.StartsWith("New", StringComparison.Ordinal) || !IsGenerated(fn.RequireDefinition()))
                        throw new Unsupported($"unrecognized union case {type}.{name}");
                    caseNames.Add(name[3..], fn.Sig.ParameterTypes.Length);
                    continue;
                }
                if (!name.StartsWith("get_", StringComparison.Ordinal) || !IsGenerated(fn.RequireDefinition()) ||
                    Run(fn.RequireDefinition(), [], [], Cond.True, ImmutableDictionary<int, string>.Empty)
                        is not [{ Path.K: true, Value.Ref.Mem: int region }])
                    throw new Unsupported($"unrecognized union case getter {type}.{name}");
                singletons.Add(region, name[4..]);
            }
        }
        foreach (string concrete in types)
        {
            if (Singletons(concrete) is { } singles)
            {
                foreach (int single in singles)
                {
                    if (!singletons.TryGetValue(single, out string? name))
                        throw new Unsupported($"unrecognized singleton for {type}");
                    members.Add(IdOf(single).K!.Value, name);
                    regions.Add(single);
                }
                continue;
            }
            var layout = LayoutOf(concrete);
            if (layout.IsValueType || InvariantOf(concrete) != null)
                throw new Unsupported($"[StateMachine] needs a reference case without a type invariant for {concrete}");
            string label = type == concrete && caseNames.Count == 1 ? caseNames.Keys.Single() : TypeShort(concrete);
            // A generated case containing just its payload has no hidden
            // tag to reconstruct. All field values are possible, including
            // every packed decimal. Avoid packing and unpacking it in Z3.
            bool raw = caseNames.Remove(label, out int count);
            if (!raw && FSharpUnion(type) == type)
                throw new Unsupported($"unrecognized [StateMachine] case {concrete}");
            int region = MakeObject(TypeShort(concrete), concrete, true, replayConstructor: !raw || layout.Fields.Count != count);
            regions.Add(region);
            ulong key = IdOf(region).K!.Value;
            data.Add(concrete, key);
            members.Add(key, label);
            if (layout.Fields is [var only])
            {
                var (_, offset, slot) = only;
                MachineDomain? values = slot.Type == "Boolean" ? BooleanDomain()
                    : slot.Type is string field && MachineType(field) && !NeedsInduction(field, false)
                        ? DomainOf(field) : null;
                if (values == null) continue;
                var bits = DataField(region, offset, slot, ImmutableDictionary<int, string>.Empty);
                selectors.Add(key, (values, bits.Smt));
            }
        }
        if (caseNames.Count != 0 || members.Values.Distinct().Count() != members.Count || singletons.Keys.Except(regions).Any())
            throw new Unsupported($"ambiguous [StateMachine] cases for {type}");
        return new(SlotOf(type), members, regions.ToArray()) { DataCases = data, Payloads = selectors };
    }

    // Split normally treats a fresh field ID as a choice of the objects
    // available at its first read. Totality of a step is itself a proof
    // obligation here, so exclude non-objects explicitly. Do not constrain
    // an exhausted pool to the subset already allocated.
    readonly HashSet<int> _dataInputs = new();

    void ConstrainDataInputs(params MachineDomain[] domains)
    {
        var empty = ImmutableDictionary<int, string>.Empty;
        var pending = new Queue<int>(domains.SelectMany(d => d.Regions ?? []));
        while (pending.TryDequeue(out int r))
        {
            if (!_regions[r].PreExisting || !_dataInputs.Add(r)) continue;
            var layout = _regions[r].RequireLayout();
            foreach (var (_, offset, slot) in layout.Fields)
            {
                if (slot.Kind == 'a')
                    throw new Unsupported("[StateMachine] array fields need an immutable representation");
                Cond valid;
                if (slot.Type == "Boolean")
                    valid = BooleanDomain().Contains(_s, DataField(r, offset, slot, empty));
                else if (slot.Kind == 'o')
                {
                    string field = slot.RequireType();
                    if (ConcreteTypes(field) == null || InvariantOf(field) != null)
                        throw new Unsupported($"[StateMachine] needs a closed payload without a type invariant for {field}");
                    var value = LoadObjectReference(empty, new(r, Smt.Const((ulong)offset, 64)), field);
                    if (value.Obj?.Beyond is { } beyond) throw new Unsupported(beyond);
                    var id = ObjectId(value)!;
                    valid = Smt.NullOf(value);
                    foreach (int child in ObjectRegions(value))
                    {
                        valid = _s.Or(valid, _s.Compare("=", id, IdOf(child)));
                        pending.Enqueue(child);
                    }
                }
                else continue;
                _s.Defs.Append($"(assert {valid.Smt})\n");
            }
        }
    }

    Val DataField(int region, int offset, Slot slot, ImmutableDictionary<int, string> memory) =>
        LoadMem(memory, new(region, Smt.Const((ulong)offset, 64)), slot.Bits / 8);

    // Use a stable case key even if a transition allocated a fresh object.
    Val CaseKey(MachineDomain domain, Val value)
    {
        if (!domain.IsUnion) return _s.Resize(value, domain.Bits, false);
        var id = ObjectId(value) ?? throw new Unsupported("unknown workflow object");
        var result = Smt.Const(0, domain.Bits);
        foreach (int region in ObjectRegions(value))
        {
            var item = _regions[region];
            if (!item.Exact) throw new Unsupported("unknown workflow case");
            ulong key = domain.DataCases.GetValueOrDefault(item.RequireLayout().Type, IdOf(region).K!.Value);
            result = _s.Ite(_s.Compare("=", id, IdOf(region)), Smt.Const(key, domain.Bits), result);
        }
        return result;
    }
}
