using System.Reflection.Metadata;

sealed partial class Proof
{
    sealed record Envelope(Layout Layout, int Offset);
    sealed record AggregatePair(MethodRef Decide, MethodRef Fold, string Action, string Event,
        Envelope? CommandEnvelope, Envelope? EventEnvelope);
    sealed record AggregateOutcome(Return State, Val Decision, string Case);
    readonly Dictionary<int, (int Offset, Val Payload)> _aggregateEnvelopes = new();

    // Use the ordinary induction engine, including its independent replay from
    // the seed. An edge predicate sees the actual decision, even if folding it
    // has no observable effect on state.
    void PrepareAggregate(CustomAttribute attr, MethodSignature<string> sig)
    {
        var md = _code.R.GetMethodDefinition(_self.H);
        var owner = _code.R.GetTypeDefinition(md.GetDeclaringType());
        var args = sig.ParameterTypes;
        if (sig.Header.IsInstance || sig.GenericParameterCount != 0 || owner.GetGenericParameters().Count != 0 ||
            sig.ReturnType != "Boolean" || args.Length is not (1 or 4) || args[^1] != args[0])
            throw new Unsupported("[Aggregate] expects a static Boolean (State) or (State, Command, Action, State) rule");
        foreach (string other in new[] { "Prove", "DecisionTable", "EquivalentTo", "Deterministic", "NoEscape",
            "NoAlloc", "NoOverflow", "NoThrow", "StateMachine", "Reachable", "ConcurrentProve", "Pure" })
            if (_code.HasAttribute(_self.H, other + "Attribute"))
                throw new Unsupported($"check [{other}] separately from [Aggregate]");

        var blob = _code.R.GetBlobReader(attr.Value);
        if (world.Resolve(_code, attr.Constructor).Sig.ParameterTypes is not ["String", "String", "String"] ||
            blob.ReadUInt16() != 1 || blob.ReadSerializedString() is not { Length: > 0 } decideName ||
            blob.ReadSerializedString() is not { Length: > 0 } foldName ||
            blob.ReadSerializedString() is not { Length: > 0 } start || blob.ReadUInt16() != 0 || blob.RemainingBytes != 0)
            throw new Unsupported("[Aggregate] needs the names of decide, fold and initial");

        string state = args[0];
        Callee Bind(string name, bool folding)
        {
            var matches = owner.GetMethods()
                .Where(h => _code.R.StringComparer.Equals(_code.R.GetMethodDefinition(h).Name, name))
                .Select(h => world.Resolve(_code, h))
                .Where(fn => !fn.HasThis && fn.Sig.GenericParameterCount == 0 &&
                    fn.Sig.ParameterTypes is [_, var s] && s == state && (!folding || fn.Sig.ReturnType == state)).ToArray();
            if (matches is not [var match] || Contracts(match.RequireDefinition()).Has)
                throw new Unsupported($"[Aggregate] needs a unique static '{name}({(folding ? "Event" : "Command")}, State)' without contracts in the same type");
            return match;
        }

        var decide = Bind(decideName, false);
        var fold = Bind(foldName, true);
        string action = decide.Sig.ReturnType;
        var command = AggregatePayload(decide.Sig.ParameterTypes[0], "CommandDetails", out var commandEnvelope);
        var evt = AggregatePayload(fold.Sig.ParameterTypes[0], "EventDetails", out var eventEnvelope);
        bool edge = args.Length == 4;
        if (edge && (args[1] != command || args[2] != action))
            throw new Unsupported("[Aggregate] rule must receive the command payload and the actual decision type");
        if (!WorkflowType(command) || !WorkflowType(state) || IsChoiceType(command) || IsChoiceType(state))
            throw new Unsupported("[Aggregate] needs a record, reference union or enum for the state and command");
        if ((FSharpUnion(action) != action && ClosedUnionRoot(action) != action) || StructUnion(action))
            throw new Unsupported("[Aggregate] decide must return an F# reference union");
        var apply = decide.RequireDefinition();
        var states = DataDomain(state);
        // nameof erases the difference between a case, a function and an F# value.
        bool named = states.Members.ContainsValue(start);
        bool function = Initializers(apply, state, start).Any();
        bool getter = Initializers(apply, state, "get_" + start).Any();
        if (named && function || getter && (named || function))
            throw new Unsupported($"ambiguous [Aggregate] initial state '{start}'");
        if (!named && !function && !getter) throw new Unsupported($"unknown [Aggregate] initial state '{start}'");
        if (getter) start = "get_" + start;
        _machine = new(states, DataDomain(command), start, null, edge)
        {
            Aggregate = new(apply, fold.RequireDefinition(), action, evt, commandEnvelope, eventEnvelope),
            Transition = apply, InductiveStep = apply,
            Invariants = MachineInvariants(md, owner, state).ToArray()
        };
    }

    string AggregatePayload(string type, string name, out Envelope? envelope)
    {
        envelope = null;
        if (!ClosedFSharpClass(type) || !RecordState(OpenName(type)) || FunctionalTypes(type) is not [var payload])
            return type;
        var layout = LayoutOf(type);
        foreach (var field in layout.Fields)
            if (field.Name == name + "@" && field.Slot.Type == payload && field.Slot.Kind == 'o')
            {
                envelope = new(layout, field.Offset);
                return payload;
            }
        return type;
    }

    // Supply a fresh envelope with only its payload accessible. Timestamp,
    // correlation ID, version, etc. have no semantics in a payload history.
    // Refuse other accesses at ldfld rather than supplying default values.
    Val WrapPayload(Envelope? envelope, Val payload)
    {
        if (envelope == null) return payload;
        int region = _regions.Count;
        _regions.Add(new("aggregate envelope", Smt.Const((ulong)envelope.Layout.Size, 64),
            IsObject: true, Logical: true, Fields: envelope.Layout, Exact: true));
        _aggregateEnvelopes.Add(region, (envelope.Offset, payload));
        return new("object", 0, null, Ref: new(region, Smt.Const(0, 64)));
    }

    // A single-case union stores the payload on the root. Its generated
    // factory, rather than a nested CLR type, identifies the action.
    string? SingleActionCase(string root)
    {
        var (m, h) = world.Types[root]!.Value;
        var cases = m.R.GetTypeDefinition(h).GetMethods().Where(method =>
            m.FSharpMapping(m.R.GetMethodDefinition(method).GetCustomAttributes(), Module.FSharpKind.UnionCase, out _));
        if (cases.ToArray() is not [var factory]) return null;
        var fn = world.Resolve(m, factory);
        if (fn.HasThis || fn.Sig.ParameterTypes.Length != 1 || !IsGenerated(fn.RequireDefinition())) return null;
        return m.R.GetString(m.R.GetMethodDefinition(factory).Name) switch
        {
            "NewPersistEvent" => "PersistEvent",
            "NewDeferEvent" => "DeferEvent",
            _ => null
        };
    }

    IEnumerable<AggregateOutcome> AggregateStep(AggregatePair pair, Val state, Val command, Return before)
    {
        var decide = pair.Decide;
        string root = OpenName(pair.Action);
        var decisions = Run(decide, [WrapPayload(pair.CommandEnvelope, command), state], [], before.Path, before.Mem);
        foreach (var decision in decisions)
        {
            var value = decision.RequireValue();
            var id = ObjectId(value) ?? throw new Unsupported("[Aggregate] unknown action reference");
            if (value.Obj?.Beyond is { } beyond) throw new Unsupported(beyond);
            Cond handled = Cond.False;
            foreach (int region in ObjectRegions(value))
            {
                var layout = _regions[region].RequireLayout();
                string name = OpenName(layout.Type);
                string? actionCase = name == root ? SingleActionCase(root)
                    : name == root + "/PersistEvent" ? "PersistEvent"
                    : name == root + "/DeferEvent" ? "DeferEvent" : null;
                if (actionCase == null || (ClosedUnionRoot(layout.Type) ?? FSharpUnion(layout.Type)) != pair.Action)
                    throw new Unsupported($"[Aggregate] unsupported action {name}, expected PersistEvent or DeferEvent");
                var fields = layout.Fields.Skip(name == root ? 0 : LayoutOf(pair.Action).Fields.Count).ToArray();
                if (fields is not [var field] || field.Slot.Kind != 'o' || field.Slot.Type != pair.Event)
                    throw new Unsupported("[Aggregate] action must carry exactly one event of the type accepted by fold");
                var selected = _s.Compare("=", id, IdOf(region));
                var path = _s.And(decision.Path, selected);
                handled = _s.Or(handled, selected);
                if (path.K == false) continue;
                var evt = LoadObjectReference(decision.Mem, new(region, Smt.Const((ulong)field.Offset, 64)), pair.Event);
                _obligations.Add(new(path, _s.Not(Smt.NullOf(evt)), "decision returned a null event", Short(decide.Key), decide, -1));
                // The event may be fresh to decide, but is an input to fold.
                _frames.Push(new WriteFrame(decision.Mem) { Pure = true });
                List<Return> folded;
                try { folded = Run(pair.Fold, [WrapPayload(pair.EventEnvelope, evt), state], [], path, decision.Mem); }
                finally { _frames.Pop(); }
                var action = new Val("object", 0, null, Ref: new(region, Smt.Const(0, 64)));
                foreach (var ret in folded) yield return new(ret, action, actionCase);
            }
            _obligations.Add(new(decision.Path, handled, "invalid aggregate action", Short(decide.Key), decide, -1));
        }
    }
}
