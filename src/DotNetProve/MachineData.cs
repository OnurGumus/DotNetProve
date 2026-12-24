using System.Collections.Immutable;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    bool DataClass(string type) => world.Types.GetValueOrDefault(type) is { } def && !def.M.IsFSharp &&
        !IsValueType(def.M, def.M.R.GetTypeDefinition(def.H)) && ConcreteTypes(type) is { Count: > 0 };

    // Keep the exact graph and its discovery results for the original finite
    // domains. Use induction when a case needs the ordinary object model.
    bool NeedsInduction(string type, bool command)
    {
        if (IsChoiceType(type)) return true;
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

    // A singleton's CLR type may be shared by several fieldless cases.
    // Resolve the generated getters once, including for nested payloads.
    readonly Dictionary<string, (Dictionary<string, (int Fields, int Tag)> Cases, Dictionary<int, string> Singletons)> _dataNames = new();

    (Dictionary<string, (int Fields, int Tag)> Cases, Dictionary<int, string> Singletons) DataNames(string type)
    {
        if (_dataNames.TryGetValue(type, out var names)) return names;
        var caseNames = new Dictionary<string, (int Fields, int Tag)>();
        var singletons = new Dictionary<int, string>();
        if (FSharpUnion(type) == type)
        {
            var (m, h) = world.Types[type]!.Value;
            foreach (var method in m.R.GetTypeDefinition(h).GetMethods())
            {
                var md = m.R.GetMethodDefinition(method);
                if (!m.FSharpMapping(md.GetCustomAttributes(), Module.FSharpKind.UnionCase, out int? tag)) continue;
                var fn = world.Resolve(m, method);
                string name = m.R.GetString(md.Name);
                if (fn.Sig.ParameterTypes.Length != 0)
                {
                    if (tag == null || fn.HasThis || fn.Sig.ReturnType != type ||
                        !name.StartsWith("New", StringComparison.Ordinal) || !IsGenerated(fn.RequireDefinition()))
                        throw new Unsupported($"unrecognized union case {type}.{name}");
                    caseNames.Add(name[3..], (fn.Sig.ParameterTypes.Length, tag.Value));
                    continue;
                }
                if (!name.StartsWith("get_", StringComparison.Ordinal) || !IsGenerated(fn.RequireDefinition()) ||
                    Run(fn.RequireDefinition(), [], [], Cond.True, ImmutableDictionary<int, string>.Empty)
                        is not [{ Path.K: true, Value.Ref.Mem: int region }])
                    throw new Unsupported($"unrecognized union case getter {type}.{name}");
                singletons.Add(region, name[4..]);
            }
        }
        return _dataNames[type] = (caseNames, singletons);
    }

    // Use the same symbolic field memory, constructor constraints, strings
    // and nested references as [Prove]. Only the outer case is finite.
    MachineDomain DataDomain(string type)
    {
        if (IsChoiceType(type))
        {
            // Use one-based case keys, reserving zero for a null result.
            // The induction hypothesis keeps the full payload symbolic.
            int count = FunctionalTypes(type).Length;
            var cases = Enumerable.Range(0, count).ToDictionary(i => (ulong)i + 1, i => ChoiceName(i, count));
            return new(SlotOf(type), cases);
        }
        if (EnumType(type) || FSharpUnion(type) == type && !NeedsInduction(type, false)) return DomainOf(type);
        bool nativeUnion = UnionCases(type) != null;
        if (StructUnion(type) || ConcreteTypes(type) is not { Count: > 0 } types || InvariantOf(type) != null)
            throw new Unsupported(nativeUnion ? $"[StateMachine] needs closed C# union cases without a type invariant for {type}"
                : $"[StateMachine] needs a closed reference type without a type invariant for {type}");
        if (RecordState(type))
        {
            var (module, handle) = world.Types[type]!.Value;
            var properties = ReadOnlyProperties(module, module.R.GetTypeDefinition(handle));
            if (LayoutOf(type).Fields.Any(f => !f.Name.EndsWith('@') || !properties.Contains(f.Name[..^1])))
                throw new Unsupported($"[StateMachine] needs immutable record fields for {type}");
        }
        var regions = new List<int>();
        var members = new Dictionary<ulong, string>();
        // A default C# union has a null holder. It is a legal input even
        // when all the case types are non-nullable.
        if (nativeUnion) members.Add(0, $"default({TypeShort(type)})");
        var data = new Dictionary<string, ulong>();
        var selectors = new Dictionary<ulong, (MachineDomain Domain, string Symbol)>();
        var (declared, singletons) = DataNames(type);
        var caseNames = new Dictionary<string, (int Fields, int Tag)>(declared);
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
            if ((layout.IsValueType && !nativeUnion) || InvariantOf(concrete) != null)
                throw new Unsupported($"[StateMachine] needs a reference case without a type invariant for {concrete}");
            string label = type == concrete && caseNames.Count == 1 ? caseNames.Keys.Single() : TypeShort(concrete);
            // A generated case containing just its payload has no hidden
            // tag to reconstruct. All field values are possible, including
            // every packed decimal. Avoid packing and unpacking it in Z3.
            bool raw = caseNames.Remove(label, out var info);
            if (!raw && FSharpUnion(type) == type)
                throw new Unsupported($"unrecognized [StateMachine] case {concrete}");
            int region = MakeObject(TypeShort(concrete), concrete, true, replayConstructor: !raw || layout.Fields.Count != info.Fields);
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
        return new(SlotOf(type), members, regions.ToArray())
        {
            DataCases = data, Payloads = selectors, IsCSharpUnion = nativeUnion
        };
    }

    // Split normally treats a fresh field ID as a choice of the objects
    // available at its first read. Totality of a step is itself a proof
    // obligation here, so exclude non-objects explicitly. Do not constrain
    // an exhausted pool to the subset already allocated.
    readonly HashSet<int> _dataInputs = new();

    // Use the same storage key as ldfld. Inactive arms of an option or
    // Result contain arbitrary bits, not additional live object references.
    IEnumerable<(Cond Active, Slot Part, Val Value)> DataReferences(int region, int offset, Slot slot,
        ImmutableDictionary<int, string> memory)
    {
        var field = new RefV(region, Smt.Const((ulong)offset, 64));
        if (slot.Kind == 'o')
            yield return (Cond.True, slot, LoadObjectReference(memory, field, slot.RequireType()));
        else if (slot.Cases is { } cases && (cases.First?.Kind == 'o' || cases.Other.Kind == 'o'))
        {
            var value = CaseValue(ReadCase(DataField(region, offset, slot, memory), slot, FieldLocation(memory, field)));
            if (cases.First is { Kind: 'o' } first)
                yield return (_s.Not(value.Second), first, value.RequireFirst());
            if (cases.Other.Kind == 'o') yield return (value.Second, cases.Other, value.Other);
        }
    }

    void ConstrainDataInputs(params MachineDomain[] domains) =>
        ConstrainDataRegions(domains.SelectMany(d => d.Regions ?? []));

    // ScalarInput handles standalone bools. Apply the same domain inside
    // both packed struct inputs and records backed by object memory.
    void ConstrainBooleanFields(Layout layout, Func<int, Slot, Val> read, int start = 0)
    {
        foreach (var (_, offset, slot) in layout.Fields)
        {
            if (slot.Type == "Boolean")
            {
                var valid = BooleanDomain().Contains(_s, read(start + offset, slot));
                _s.Defs.Append($"(assert {valid.Smt})\n");
            }
            else if (IsStruct(slot))
                ConstrainBooleanFields(LayoutOf(slot.RequireType()), read, start + offset);
        }
    }

    void ConstrainDataRegions(IEnumerable<int> regions)
    {
        var empty = ImmutableDictionary<int, string>.Empty;
        var pending = new Queue<int>(regions);
        while (pending.TryDequeue(out int r))
        {
            if (!_regions[r].PreExisting || !_dataInputs.Add(r)) continue;
            var layout = _regions[r].RequireLayout();
            ConstrainBooleanFields(layout, (offset, slot) => DataField(r, offset, slot, empty));
            foreach (var (name, offset, slot) in layout.Fields)
            {
                // A generated match may dispatch on _tag while the history
                // uses the concrete case type. Constructor replay is optional
                // and can give up on option arguments. Keep the two in sync
                // even then, including for nested and freshly issued commands.
                if (!_staticObjects.Contains(r) && MachineDiscriminator(layout.Type, name, offset))
                {
                    string union = FSharpUnion(layout.Type)!;
                    var cases = DataNames(union).Cases;
                    string label = layout.Type == union && cases.Count == 1 ? cases.Keys.Single() : TypeShort(layout.Type);
                    if (slot.Bits != 32 || !cases.TryGetValue(label, out var info))
                        throw new Unsupported($"unknown discriminator for {layout.Type}");
                    var tag = DataField(r, offset, slot, empty);
                    _s.Defs.Append($"(assert (= {tag.Smt} (_ bv{info.Tag} 32)))\n");
                }
                if (slot.Kind == 'a')
                    throw new Unsupported("[StateMachine] array fields need an immutable representation");
                foreach (var (active, part, value) in DataReferences(r, offset, slot, empty))
                    foreach (int child in ConstrainDataReference(active, part.RequireType(), value))
                        pending.Enqueue(child);
            }
        }
    }

    int[] ConstrainDataReference(Cond active, string type, Val value)
    {
        if (ConcreteTypes(type) == null || InvariantOf(type) != null)
            throw new Unsupported($"[StateMachine] needs a closed payload without a type invariant for {type}");
        if (value.Obj?.Beyond is { } beyond) throw new Unsupported(beyond);
        return ConstrainInputReference(active, value);
    }

    int[] ConstrainInputReference(Cond active, Val value)
    {
        var id = ObjectId(value)!;
        var valid = _s.Or(_s.Not(active), Smt.NullOf(value));
        var children = ObjectRegions(value);
        foreach (int child in children)
            valid = _s.Or(valid, _s.Compare("=", id, IdOf(child)));
        _s.Defs.Append($"(assert {valid.Smt})\n");
        return children;
    }

    Val DataField(int region, int offset, Slot slot, ImmutableDictionary<int, string> memory) =>
        LoadMem(memory, new(region, Smt.Const((ulong)offset, 64)), slot.Bits / 8);

    // F# uses the same spelling for a payload named tag. Only hide the
    // actual field read by the generated union discriminator getter.
    bool MachineDiscriminator(string type, string field, int offset)
    {
        if (field != "_tag" || FSharpUnion(type) is not { } union) return false;
        var (m, h) = world.Types[union]!.Value;
        foreach (var handle in m.R.GetTypeDefinition(h).GetMethods())
        {
            var md = m.R.GetMethodDefinition(handle);
            if (!m.R.StringComparer.Equals(md.Name, "get_Tag") || md.RelativeVirtualAddress == 0 ||
                !IsGenerated(world.Resolve(m, handle).RequireDefinition())) continue;
            var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
            if (il.RemainingBytes != 7 || il.ReadByte() != (byte)ILOpCode.Ldarg_0 ||
                il.ReadByte() != (byte)ILOpCode.Ldfld) continue;
            var tag = Field(m, il.ReadInt32());
            if (il.ReadByte() == (byte)ILOpCode.Ret && tag.Of.Type == union && tag.Offset == offset) return true;
        }
        return false;
    }

    // Roslyn leaves 'this' on the stack across a conditional field assignment.
    // The ordinary escape scan stops there. For sealed readonly scalar payloads
    // we can check all constructors directly: no stores outside the object,
    // no callbacks, and no reference-valued fields that can publish 'this'.
    // A copy may be omitted from replay only if it preserves the entire tuple.
    HashSet<MethodDefinitionHandle>? VerifiedWorkflowCopies(Module m, TypeDefinitionHandle owner, Layout layout)
    {
        var td = m.R.GetTypeDefinition(owner);
        if ((td.Attributes & TypeAttributes.Sealed) == 0 || td.BaseType.IsNil ||
            m.TypeName(td.BaseType) != "System.Object" || layout.Fields.Any(f => f.Slot.Kind != 's' || IsStruct(f.Slot)))
            return null;
        var fields = td.GetFields().Where(h => (m.R.GetFieldDefinition(h).Attributes & FieldAttributes.Static) == 0)
            .Select(h => MetadataTokens.GetToken(h)).ToHashSet();
        var copies = new HashSet<MethodDefinitionHandle>();
        foreach (var handle in td.GetMethods())
        {
            var md = m.R.GetMethodDefinition(handle);
            if (!m.R.StringComparer.Equals(md.Name, ".ctor")) continue;
            if (md.RelativeVirtualAddress == 0) return null;
            var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
            var method = world.Resolve(m, handle);
            var frame = new Frame { Method = method.RequireDefinition(), Il = body.GetILReader() };
            if (body.ExceptionRegions.Length != 0 || Instructions(frame, annotated: false) is not { } code) return null;
            code.RemoveAll(i => i.Code == ILOpCode.Nop);
            if (code is not [{ Code: ILOpCode.Ldarg_0 }, { Code: ILOpCode.Call } call, .., { Code: ILOpCode.Ret }] ||
                !ObjectCtor(world.Resolve(m, MetadataTokens.EntityHandle(call.Operand)))) return null;
            if (method.Sig.ParameterTypes is [var source] && source == layout.Type)
            {
                var remaining = new HashSet<int>(fields);
                for (int i = 2; i < code.Count - 1; i += 4)
                {
                    if (i + 3 >= code.Count - 1 || code[i].Code != ILOpCode.Ldarg_0 || code[i + 1].Code != ILOpCode.Ldarg_1 ||
                        code[i + 2].Code != ILOpCode.Ldfld || code[i + 3].Code != ILOpCode.Stfld ||
                        code[i + 2].Operand != code[i + 3].Operand || !remaining.Remove(code[i + 2].Operand)) return null;
                }
                if (remaining.Count != 0) return null;
                copies.Add(handle);
                continue;
            }
            if (method.Sig.ParameterTypes.Any(t => !PrimitiveRules.Integral(Primitive(t)) && !EnumType(t))) return null;
            foreach (var i in code.Skip(2))
            {
                if (i.Code == ILOpCode.Stfld && fields.Contains(i.Operand)) continue;
                if (i.Argument >= 0 || i.LoadsLocal || i.StoresLocal || IlRules.DirectBranch((int)i.Code) ||
                    i.Code is ILOpCode.Ret or ILOpCode.Dup or ILOpCode.Pop or
                        >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i8 or
                        >= ILOpCode.Add and <= ILOpCode.Conv_u8 or
                        >= ILOpCode.Ceq and <= ILOpCode.Clt_un) continue;
                return null;
            }
        }
        return copies;
    }

    // MakeObject deliberately overapproximates inputs for induction. A model
    // of that approximation is not evidence that a caller can make a command.
    // Restrict only the separate search for witnesses, never the proof.
    Cond CommandConstruction(Val command)
    {
        var empty = ImmutableDictionary<int, string>.Empty;
        var checkedObjects = new Dictionary<int, Cond>();
        Cond ChoiceConstruction(Val value)
        {
            var choice = value.Choice!;
            var types = FunctionalTypes(choice.Type);
            var valid = Cond.True;
            for (int i = 0; i < types.Length; i++)
            {
                var slot = ChoicePayload(types[i]);
                var item = choice.Payloads[i];
                var possible = slot.Kind switch
                {
                    'J' => ChoiceConstruction(item),
                    'r' => Constructible(item),
                    _ when IsStruct(slot) => StructConstruction(item, slot),
                    _ => Cond.True
                };
                // Inactive arms are symbolic placeholders, not constructor arguments.
                if (possible.K == true) continue;
                var active = _s.Compare("=", choice.Tag, Smt.Const((ulong)i, 32));
                valid = _s.And(valid, _s.Or(_s.Not(active), possible));
            }
            return _s.Or(Smt.NullOf(value), valid);
        }

        Cond StructConstruction(Val bits, Slot slot)
        {
            if (slot.Type == "System.Guid" && FrameworkGuid()) return Cond.True;
            var layout = LayoutOf(slot.RequireType());
            // default(T) is available even if an explicit constructor sets fields.
            var zero = _s.Not(_s.NonZero(bits));
            if (!layout.IsValueType || layout.Fields.Any(f => f.Slot.Kind != 's'))
            {
                _unverifiedConstructor ??= TypeShort(layout.Type);
                return zero;
            }
            Val Read(int offset, Slot field) => CaseBits(bits, 8 * offset, field.Bits);
            var possible = ConstructorWitness(layout, Read);
            // A positional constructor can copy another struct, but the caller
            // still has to be able to produce that argument.
            foreach (var (_, offset, field) in layout.Fields)
                if (IsStruct(field))
                    possible = _s.And(possible, StructConstruction(Read(offset, field), field));
            return _s.Or(zero, possible);
        }

        Cond Constructible(Val obj)
        {
            var valid = Smt.NullOf(obj);
            foreach (int r in ObjectRegions(obj))
            {
                if (!checkedObjects.TryGetValue(r, out var possible))
                {
                    // A cyclic constructor argument cannot justify itself.
                    checkedObjects[r] = Cond.False;
                    var layout = _regions[r].RequireLayout();
                    possible = _staticObjects.Contains(r) || FSharpUnion(layout.Type) != null || RecordState(layout.Type)
                        ? Cond.True : ConstructorWitness(layout, (offset, slot) => DataField(r, offset, slot, empty));
                    // A boxed default(T) is distinct from an empty union.
                    if (layout.IsValueType)
                    {
                        var bits = LoadMem(empty, new(r, Smt.Const(0, 64)), layout.Size);
                        possible = _s.Or(possible, _s.Not(_s.NonZero(bits)));
                    }
                    foreach (var (_, offset, slot) in layout.Fields)
                    {
                        if (IsStruct(slot))
                            possible = _s.And(possible, StructConstruction(DataField(r, offset, slot, empty), slot));
                        foreach (var (active, _, child) in DataReferences(r, offset, slot, empty))
                            possible = _s.And(possible, _s.Or(_s.Not(active), Constructible(child)));
                    }
                    checkedObjects[r] = possible;
                }
                var selected = _s.Compare("=", ObjectId(obj)!, IdOf(r));
                valid = _s.Or(valid, _s.And(selected, possible));
            }
            return valid;
        }
        return command.Choice != null ? ChoiceConstruction(command) : Constructible(command);
    }

    string? _unverifiedConstructor;

    Cond ConstructorWitness(Layout layout, Func<int, Slot, Val> read)
    {
        var (m, h) = world.Types[layout.Type]!.Value;
        var td = m.R.GetTypeDefinition(h);
        string? parent = td.BaseType.IsNil ? null : m.TypeName(td.BaseType);
        if (CctorOf(layout.Type) != null || parent != null && CctorOf(parent) != null)
            throw new Unsupported($"cannot validate static initialization for {TypeShort(layout.Type)} in a command history");
        var fields = td.GetFields().Select(m.R.GetFieldDefinition)
            .Where(f => (f.Attributes & FieldAttributes.Static) == 0).ToArray();
        // A public, direct auto-init store can replace its own value after
        // construction. A custom setter or one with narrower access cannot
        // justify an arbitrary value in a concrete counterexample.
        var writable = new HashSet<string>();
        foreach (var handle in td.GetProperties())
        {
            var property = m.R.GetPropertyDefinition(handle);
            var setter = property.GetAccessors().Setter;
            if (setter.IsNil) continue;
            string field = $"<{m.R.GetString(property.Name)}>k__BackingField";
            if (world.AutoInitFields.Contains(layout.Type + "::" + field) &&
                IsPublic(world.Resolve(m, setter).RequireDefinition()))
                writable.Add(field);
        }
        var possible = Cond.False;
        var empty = ImmutableDictionary<int, string>.Empty;
        foreach (var handle in td.GetMethods())
        {
            var md = m.R.GetMethodDefinition(handle);
            if (!m.R.StringComparer.Equals(md.Name, ".ctor")) continue;
            var ctor = world.Resolve(m, handle);
            var method = ctor.RequireDefinition();
            var parameters = ctor.Sig.ParameterTypes;
            if (!IsPublic(method))
            {
                if (!IsGenerated(method) || parameters is not [var source] || source != layout.Type)
                    _unverifiedConstructor ??= TypeShort(layout.Type);
                continue;
            }
            // An ordinary positional record copies each independent input
            // once. This also handles nested references without inventing IDs.
            var copies = new Dictionary<string, int>();
            // A widening store (e.g. byte into int) can also compile to
            // ldarg/stfld. It does not make every destination value possible.
            if (fields.Length == layout.Fields.Count && fields.Length == parameters.Length
                && CopiesArguments(method, parameters.Length, layout.IsValueType, copies, parent == "System.Object" ? null : parent)
                && copies.Values.Distinct().Count() == fields.Length
                && fields.All(f => copies.TryGetValue(m.R.GetString(f.Name), out int arg) &&
                    f.DecodeSignature(new TypeText(m), null) == parameters[arg - 1]))
                return Cond.True;

            // For computed fields require an actual normal constructor return
            // with exactly these stored values. Never use a record copy
            // constructor with an unconstrained source as a witness.
            var slots = parameters.Select(TrySlotOf).ToArray();
            if (slots.Any(s => s is not { Kind: 's' or 't' } ||
                IsStruct(s) && !(s.Type == "System.Guid" && FrameworkGuid())))
            {
                _unverifiedConstructor ??= TypeShort(layout.Type);
                continue;
            }
            int made = _regions.Count;
            _regions.Add(new($"{layout.Type} witness", Smt.Const((ulong)layout.Size, 64),
                IsObject: !layout.IsValueType, Logical: true, Fields: layout, Exact: true));
            var args = new Val[slots.Length + 1];
            args[0] = new("object", 0, null, Ref: new(made, Smt.Const(0, 64)), Null: Cond.False);
            var entry = Cond.True;
            for (int i = 0; i < slots.Length; i++)
            {
                var slot = slots[i]!;
                string name = $"witness{made}_arg{i}";
                args[i + 1] = slot.Kind == 't' ? StringOf(_s.Fresh(name, 32)) :
                    _s.Resize(FreshScalar(name, slot), slot.StackWidth, slot.Signed);
                if (slot.Type == "Boolean")
                    entry = _s.And(entry, _s.Compare("bvule", args[i + 1], Smt.Const(1, slot.StackWidth)));
            }
            int first = _obligations.Count;
            int calls = _opaqueCalls.Count;
            var returns = Run(method, args, [], entry, empty.SetItem(made, ZeroMem()));
            if (_machine is { Reach: true } && _opaqueCalls.Count != calls)
                throw new Unsupported("[Reachable] command construction depends on an [OpaqueDeterministic] helper");
            var safe = DefinedExecution();
            _obligations.RemoveRange(first, _obligations.Count - first);
            _regions[made] = _regions[made] with { IsObject = false };
            foreach (var ret in returns)
            {
                var same = _s.And(safe, ret.Path);
                foreach (var (field, offset, slot) in layout.Fields)
                {
                    if (writable.Contains(field) && slot.Kind == 's' && !IsStruct(slot)) continue;
                    same = _s.And(same, _s.Compare("=", read(offset, slot),
                        DataField(made, offset, slot, ret.Mem)));
                }
                possible = _s.Or(possible, same);
            }
        }
        return possible;
    }

    // Use a stable case key even if a transition allocated a fresh object.
    Val ChoiceKey(Val value)
    {
        if (value.IsNullLiteral) return ZeroIndex;
        var choice = value.Choice ?? throw new Unsupported("unknown workflow choice");
        return _s.Ite(Smt.NullOf(value), ZeroIndex, _s.Binary("bvadd", choice.Tag, OneIndex));
    }

    Val DataInput(MachineDomain domain, string symbol, MethodRef apply, int seq)
    {
        if (!domain.IsChoice) return domain.Input(_s, symbol);
        string type = domain.Slot.RequireType();
        if (!DeclaredNonNull(apply, seq, type))
            throw new Unsupported("[StateMachine] needs a non-null choice state or command");
        var records = new Dictionary<string, ObjV>();
        var input = ChoiceInput(type, "fs_" + symbol, true, records);
        foreach (string record in records.Keys)
            if (!ImmutableGraph(record))
                throw new Unsupported("[StateMachine] needs an immutable choice payload for " + record);
        ConstrainDataRegions(records.Values.SelectMany(obj => obj.Regions));
        var valid = ValidChoice(input, apply, seq);
        if (valid.K != true) _s.Defs.Append($"(assert {valid.Smt})\n");
        var key = ChoiceKey(input);
        _s.Defs.Append($"(define-fun {symbol} () (_ BitVec 32) {key.Smt})\n");
        return input;
    }

    // In the workflow keep the case object, for bounds, identity and
    // witnesses. At the IL boundary a C# union is a struct containing
    // just that object's 32-bit symbolic ID.
    Val MachineArgument(MachineDomain domain, Val value) =>
        domain.IsCSharpUnion ? ObjectId(value) ?? throw new Unsupported("unknown C# union case") : value;

    Return MachineStateArgument(MachineDomain domain, Return state) =>
        domain.IsCSharpUnion ? state with { Value = MachineArgument(domain, state.RequireValue()) } : state;

    Return MachineUnionResult(MachineDomain domain, Return result)
    {
        var bits = result.RequireValue();
        // Preserve both existing objects (including command payloads) and
        // objects allocated by this path. Never invent a new case object.
        var regions = _dataInputs.Concat(result.Mem.Keys).Distinct().Where(r =>
            _regions[r] is { IsObject: true, Exact: true, Fields: { } layout } &&
            domain.DataCases.ContainsKey(layout.Type)).ToArray();
        var value = new Val(bits.Smt, 0, bits.K, Null: _s.Compare("=", bits, ZeroIndex),
            Obj: new(regions, Type: domain.Slot.RequireType()));
        return result with { Value = value };
    }

    Val CaseKey(MachineDomain domain, Val value)
    {
        if (domain.IsChoice) return ChoiceKey(value);
        if (!domain.IsUnion) return _s.Resize(value, domain.Bits, false);
        var id = ObjectId(value) ?? throw new Unsupported("unknown workflow object");
        // ID zero alone represents default. An unknown nonzero ID must
        // fail the membership check, never silently become default.
        var result = domain.IsCSharpUnion ? _s.Ite(Smt.NullOf(value), ZeroIndex, Smt.Const(uint.MaxValue, 32))
            : Smt.Const(0, domain.Bits);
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
