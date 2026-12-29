using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    const string ListTestArguments = "(" + FunctionType + "<!!0,Boolean>," + ListType + "<!!0>)";
    const string ListTestSignature = ListTestArguments + "Boolean`1";
    const string ListFindCall = ListModule + "::Find" + ListTestArguments + "!!0`1";
    const string ListTryFindCall = ListModule + "::TryFind" + ListTestArguments + OptionType + "<!!0>`1";

    static bool RecordPredicateCall(Callee c, string type) =>
        c.ReferencedAssembly == "FSharp.Core" && !c.HasThis && c.MethodArgs is [var item] && item == type &&
        c.Key is ListModule + "::Exists" + ListTestSignature or ListModule + "::ForAll" + ListTestSignature;

    // In an optimized loop the last instruction tests the head and jumps
    // either to the tail step or to the early return. Convert that branch
    // back to the Boolean the original predicate returned.
    sealed record RecordLoop(int Start, int End, bool Head, bool InvertBranch, bool Find)
    {
        public bool? Constant { get; private init; }
        public static RecordLoop ConstantFind(bool hit) => new(0, 0, false, false, true) { Constant = hit };
    }

    // A symbolic element need not have been dereferenced yet. Give equal
    // IDs the same field value in this memory snapshot, including across
    // separate filters and quantifiers. Link each possible object to its
    // actual bytes without restricting the list to the current object pool.
    readonly Dictionary<(ImmutableDictionary<int, string> Memory, TrackedField Field),
        (string Name, HashSet<int> Regions)> _recordFields = new();

    Val RecordField(Val item, TrackedField field, ImmutableDictionary<int, string> memory)
    {
        var id = ObjectId(item) ?? throw new Unsupported("an unknown record in a list predicate");
        if (!_recordFields.TryGetValue((memory, field), out var view))
        {
            view = ($"recordField{_recordFields.Count}", new());
            _recordFields.Add((memory, field), view);
            _s.Defs.Append($"(declare-fun {view.Name} ((_ BitVec 32)) (_ BitVec {field.Slot.Bits}))\n");
        }
        foreach (int k in ObjectRegions(item))
            if (view.Regions.Add(k))
            {
                var bytes = LoadMem(memory, new(k, Smt.Const((ulong)field.Offset, 64)), field.Slot.Bits / 8);
                _s.Defs.Append($"(assert (= ({view.Name} {IdOf(k).Smt}) {bytes.Smt}))\n");
            }
        var raw = _s.Name($"({view.Name} {id.Smt})", field.Slot.Bits);
        if (_scanFields.TryGetValue(id.Smt, out var fields)) fields.TryAdd(field, raw);
        return field.Slot.Kind == 'z' ? StringOf(raw) : ReadScalar(raw, field.Slot);
    }

    // Only accept a total predicate on a non-null record: direct scalar
    // loads, constants, stable captures and comparisons. This makes the
    // result independent of how early the scan stops.
    Func<Val, Cond>? RecordTest(Callee call, string type, ImmutableDictionary<int, string> memory,
        Val[] args, RecordLoop? loop, out bool readsRecord, Func<DelegateV, Func<Val, Cond>>? checkedBody = null)
    {
        readsRecord = false;
        if ((loop == null && args[0].Clo?.Bound != null) || !DirectHelper(call) || call.Def is not { } method) return null;
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0) return null;
        if (loop?.Constant is bool constant) return _ => constant ? Cond.True : Cond.False;
        var code = Instructions(new Frame { Method = method, Il = body.GetILReader() }, annotated: false);
        if (code == null) return null;
        // In Debug a named predicate can remain a static call. Follow one
        // direct, non-generic wrapper and validate its whole comparison.
        if (loop == null && call.HasThis && code is [{ Code: ILOpCode.Ldarg_1 },
            { Code: ILOpCode.Call } forward, { Code: ILOpCode.Ret }])
        {
            var helper = world.Resolve(m, MetadataTokens.EntityHandle(forward.Operand));
            if (helper is { HasThis: false, Def: { } target, Sig.ReturnType: "Boolean", Sig.ParameterTypes: [var input] }
                && input == type && target.M == m && CctorOf(DeclaringType(target)) == null)
                return RecordTest(helper, type, memory, args, null, out readsRecord);
            return null;
        }
        if (loop != null)
        {
            code = code.Where(x => x.Pc >= loop.Start && x.End <= loop.End).ToList();
            // An optimized exists/forall helper can forward the head to
            // a captured predicate. Validate the actual field test before
            // using the record scan, including the branch's polarity.
            if (loop.Head && args.Length == 2 && code is [{ Code: ILOpCode.Ldarg_0 }, { Code: ILOpCode.Ldloc_2 },
                { Code: ILOpCode.Callvirt } invoke, { Code: ILOpCode.Brfalse_s or ILOpCode.Brtrue_s } branch]
                && FoldInvocation(m, invoke))
            {
                var target = FunctionTarget(args[0], [type, "Boolean"]);
                var test = RecordTest(target, type, memory, [args[0]], null, out readsRecord);
                // A partially applied predicate may need the full read-only
                // interpreter, for example when it reads a nested struct.
                if (test == null && !loop.Find && checkedBody != null)
                {
                    readsRecord = true;
                    test = checkedBody(new(args[0], target.RequireDefinition()));
                }
                return test == null || loop.InvertBranch == InstructionSemantics.NegatesTest((int)branch.Code)
                    ? test : x => _s.Not(test(x));
            }
            if (code.Any(x => x.Code is ILOpCode.Call or ILOpCode.Stfld))
                RequireReadOnlyPredicate(method, "a collection predicate that writes memory");
        }
        if (code.Count is 0 or > MaxDepth) return null;
        var stack = new Stack<Func<Val, Val>>();
        for (int i = 0; i < code.Count - 1; i++)
        {
            var op = code[i];
            if (op.Code == ILOpCode.Nop) continue;
            if (loop != null && op.Code is >= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_2)
            {
                if (op.Argument >= args.Length - 1 || args[op.Argument] is not { Width: 32, Number: NumberKind.Bits } arg)
                    return null;
                stack.Push(_ => arg);
            }
            else if (loop == null && call.HasThis && op.Code == ILOpCode.Ldarg_0 && code[i + 1].Code == ILOpCode.Ldfld)
            {
                int token = code[++i].Operand;
                if (args[0].Clo is not { } closure || !ClosureModelled(closure.Type) ||
                    !closure.Fields.TryGetValue(FieldName(m, token), out var captured) ||
                    captured is not { Width: 32 or 64, Number: NumberKind.Bits }) return null;
                stack.Push(_ => captured);
            }
            else if ((loop == null ? op.Code == (call.HasThis ? ILOpCode.Ldarg_1 : ILOpCode.Ldarg_0)
                                  : loop.Head && op.Code == ILOpCode.Ldloc_2)
                && code[i + 1].Code == ILOpCode.Ldfld)
            {
                if (ReadTrackedField(m, code[++i].Operand) is not { Slot.Kind: 's' } field || field.Owner != type) return null;
                readsRecord = true;
                stack.Push(item => RecordField(item, field, memory));
            }
            else if (op.Code is >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4)
            {
                int n = InstructionEffects.IntegerLiteral((int)op.Code, op.Operand);
                stack.Push(_ => Smt.Const(unchecked((uint)n), 32));
            }
            else if (op.Code is >= ILOpCode.Ceq and <= ILOpCode.Clt_un && stack.Count >= 2)
            {
                var right = stack.Pop();
                var left = stack.Pop();
                string comparison = InstructionSemantics.ComparisonOperator((int)op.Code);
                stack.Push(x => _s.FromCond(_s.Compare(comparison, left(x), right(x))));
            }
            else return null;
        }
        var last = code[^1].Code;
        if (loop == null ? last != ILOpCode.Ret : last is < ILOpCode.Brfalse_s or > ILOpCode.Blt_un_s) return null;
        string opName = loop == null ? "" : BlockRules.BranchTest((int)last);
        if (stack.Count != (opName.Length == 0 ? 1 : 2)) return null;
        var top = stack.Pop();
        var other = stack.Count == 0 ? null : stack.Pop();
        bool invert = loop != null && loop.InvertBranch != InstructionSemantics.NegatesTest((int)last);
        return item =>
        {
            var holds = other == null ? _s.NonZero(top(item)) : _s.Compare(opName, other(item), top(item));
            return invert ? _s.Not(holds) : holds;
        };
    }

    int _recordScans;

    // Search for a match, or for a violation when implementing forall.
    // A Boolean scan only needs a witness. Find must return the earliest
    // one, with the identity it had in the source list.
    (Cond Found, Val Item) ScanRecords(ListV list, string type, Func<Val, Cond> hit,
        bool readsRecord, bool first, State st, Frame f, int pc)
    {
        if (list.Records == null)
            return FindKnownRecord(list, hit, readsRecord, st, f, pc);
        if (list.Records.Type != type) throw new Unsupported("inconsistent record list types");
        var path = st.Path;
        var nonempty = _s.NonZero(list.Length);
        if (!readsRecord)
        {
            var any = _s.And(nonempty, hit(NullLiteral));
            return (any, first && any.K != false ? list.At(ZeroIndex) : NullLiteral);
        }

        var index = _s.Fresh($"recordScan{_recordScans++}", 32);
        var witness = list.At(index);
        if (ObjectId(witness) is { } id) _scanFields.TryAdd(id.Smt, new());
        _s.Defs.Append($"(assert (=> (and {path.Smt} {nonempty.Smt}) (bvult {index.Smt} {list.Length.Smt})))\n");
        var found = _s.And(nonempty, hit(witness));
        list.Records.Subscribe((i, item, present) =>
        {
            // Include reads made after the search. The predicate still
            // sees the captured memory from the point of the call.
            var match = hit(item);
            var required = first ? _s.And(found, _s.Compare("bvule", index, i)) : found;
            _s.Defs.Append($"(assert (=> (and {path.Smt} {present.Smt} (bvult {i.Smt} {list.Length.Smt}) {match.Smt}) {required.Smt}))\n");
        });
        return (found, witness);
    }

    // A literal or a locally filtered list has an ordered sequence of
    // candidates. A discarded entry or one after a hit is never visited.
    (Cond Found, Val Item) FindKnownRecord(ListV list, Func<Val, Cond> hit, bool readsRecord, State st, Frame f, int pc)
    {
        var entries = list.Entries;
        if (entries == null && list.Length.K is not (<= MaxListEntries))
            throw new Unsupported("a record search without known non-null list elements");
        int count = entries?.Count ?? (int)list.Length.K!.Value;
        Cond found = Cond.False;
        Val result = NullLiteral;
        for (int i = 0; i < count && found.K != true; i++)
        {
            ListEntry entry = entries == null ? new(list.At(Smt.Const((ulong)i, 32)), Cond.True) : entries[i];
            var visit = _s.And(entry.Present, _s.Not(found));
            if (visit.K == false) continue;
            if (readsRecord)
            {
                NumericGuard(st, _s.Not(_s.And(visit, Smt.NullOf(entry.Item))),
                    "reads a field of null", f, pc, "System.NullReferenceException");
                if (st.Path.K == false) break;
            }
            var matches = _s.And(visit, hit(entry.Item));
            result = _s.Ite(matches, entry.Item, result);
            found = _s.Or(found, matches);
        }
        return (found, result);
    }
}
