using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // An index built by d[a[i]] = i, optionally returning on a successful
    // probe before each insertion. The probe must be its own inverse.
    sealed record IndexScan(int Array, int Cursor, int Map, bool Probe, int Operand, string? Operation);

    const string IndexMap = DictionaryType + "<Int32,Int32>";
    readonly HashSet<string> _inferredIndexState = new();
    HashSet<(MethodRef Method, int Pc, string? What)>? _indexScanSites;

    // A model at an arbitrary header can contain unreachable keys or counts.
    // Retry the same sites from entry, using the short loop prefix also used
    // for mutation checks. Only a failure can replace the original result.
    public (Proof Proof, string Result)? ConfirmIndexFailure(Func<Proof, string> run)
    {
        if (_indexScanSites == null || _nestedLoops || _machine != null || Found.Count != 0) return null;
        var prefix = new Proof(world, nativeWidth)
        {
            AliasCase = AliasCase, RecursivePeers = RecursivePeers, _loopPrefixSites = _indexScanSites
        };
        try
        {
            string result = run(prefix);
            if (prefix.Refuted && prefix.Found.All(f => f.Answer == "sat" && !f.UnderInvariant))
                return (prefix, result);
        }
        catch (Exception e) when (e is Unsupported or PossibleEscape) { }
        return null;
    }

    Dictionary<int, Loop>? IndexScans(Frame f)
    {
        if (!f.LocalSlots.Any(s => s.Type == IndexMap) || Instructions(f, annotated: false) is not { } code)
            return null;

        Dictionary<int, Loop>? loops = null;
        foreach (var back in code.Where(x => x.Code is (ILOpCode.Blt or ILOpCode.Blt_s) && x.Target < x.Pc))
        {
            int h = code.FindIndex(x => x.Pc == back.Target);
            if (h < 3) continue;
            var body = code.GetRange(h, code.IndexOf(back) - h);
            // Optimized C# emits i = 0; br test, then the body, i++ and i < a.Length.
            if (body.Count < 14) continue;
            int i = body[^4].Local, a = body[^3].Argument;
            if (!body[^4].LoadsLocal || body[^2].Code != ILOpCode.Ldlen || body[^1].Code != ILOpCode.Conv_i4 ||
                (uint)i >= f.LocalSlots.Length || (uint)a >= f.ArgSlots.Length ||
                f.LocalSlots[i] != ScalarSlot("Int32") || f.LocalRegion[i] >= 0 || f.ArgRegion[a] >= 0 ||
                code[h - 3].Code != ILOpCode.Ldc_i4_0 || !code[h - 2].StoresLocal || code[h - 2].Local != i ||
                code[h - 1].Code is not (ILOpCode.Br or ILOpCode.Br_s) || code[h - 1].Target != body[^4].Pc ||
                !Cursor(body[^8]) || body[^7].Code != ILOpCode.Ldc_i4_1 ||
                body[^6].Code is not (ILOpCode.Add or ILOpCode.Add_ovf) ||
                !body[^5].StoresLocal || body[^5].Local != i) continue;

            bool Cursor(Instruction x) => x.LoadsLocal && x.Local == i;
            bool Element(int p) => body[p].Argument == a && Cursor(body[p + 1]) && body[p + 2].Code == ILOpCode.Ldelem_i4;
            bool Member(Instruction x, string signature) => x.Code == ILOpCode.Callvirt &&
                world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand)).Key == DictionaryType + "::" + signature;

            // The only update on the path back to the test is d[a[i]] = i.
            int store = body.Count - 14;
            if (body[store] is not { LoadsLocal: true, Local: var d } || (uint)d >= f.LocalSlots.Length ||
                f.LocalSlots[d].Type != IndexMap || !Element(store + 1) || !Cursor(body[store + 4]) ||
                !Member(body[store + 5], "set_Item(!0,!1)Void")) continue;

            int operand = -1;
            string? operation = null;
            if (store > 0)
            {
                // if (d.TryGetValue(probe(a[i]), out ...)) return ...;
                if (store < 8 || !body[0].LoadsLocal || body[0].Local != d) continue;
                int address = 4;
                if (!Element(1))
                {
                    if (store < 10 || !Element(2)) continue;
                    operand = body[1].Argument;
                    operation = body[5].Code switch
                    {
                        ILOpCode.Sub or ILOpCode.Sub_ovf => "bvsub",
                        ILOpCode.Xor => "bvxor",
                        _ => null
                    };
                    if (operation == null || (uint)operand >= f.ArgSlots.Length ||
                        f.ArgRegion[operand] >= 0 || f.ArgSlots[operand] != ScalarSlot("Int32")) continue;
                    address = 6;
                }
                if (body[address].Code is not (ILOpCode.Ldloca or ILOpCode.Ldloca_s) ||
                    !Member(body[address + 1], "TryGetValue(!0,!1&)Boolean") ||
                    body[address + 2].Code is not (ILOpCode.Brfalse or ILOpCode.Brfalse_s) ||
                    body[address + 2].Target != body[store].Pc || body[store - 1].Code != ILOpCode.Ret) continue;
                // Branches within the return expression must stay on the hit path.
                int hit = address + 3;
                if (body.GetRange(hit, store - hit).Any(x => x.Code.IsBranch() &&
                    (x.Target <= x.Pc || x.Target >= body[store].Pc))) continue;
            }
            var scan = new IndexScan(a, i, d, store > 0, operand, operation);
            var loop = new Loop(back.Target, code[h - 1], body[^4].Pc, back.End, -1)
            {
                // Without a hit path, check that only the dictionary is written.
                Inferred = new(facts => ScanFacts(scan, facts), Applicable: st => CanInfer(scan, st),
                    DictionaryDestination: scan.Probe ? null : d)
            };
            if (code.Any(x => (x.Pc < loop.Header || x.Pc >= loop.Exit) &&
                ControlFlow.EntersLoop(x.Target, loop.Header, loop.Test, loop.Exit))) continue;
            loop.Modified.Add((false, i));
            loop.Body.AddRange(body.Take(body.Count - 4));
            (loops ??= new()).Add(loop.Cut, loop);
        }
        return loops;
    }

    bool CanInfer(IndexScan scan, State st) =>
        ProofRules.LoopContext(st.Stack.Count, _quiet, _constructing, _indices.Count, !_cctorOf.IsNil) &&
        // The exact interpreter knows which keys coincide. An arbitrary
        // loop table can lose cardinality. Keep exact execution whenever the
        // known length and the final test fit the normal visit budget.
        st.Locals[scan.Cursor].K == 0 && st.Args[scan.Array].Span is { ElemBytes: 4, Length.K: null or >= Limit } &&
        WholeArray(st.Args[scan.Array]) != null && st.Locals[scan.Map].Table is { Region: var region } &&
        _numericDictionaries.Contains(region) && TableCount(st.Mem[region]).K == 0;

    // These are candidates. ProveLoop checks them on entry and at the
    // back edge, and executes the original test, body and return instructions.
    Val ScanFacts(IndexScan scan, LoopFacts facts)
    {
        var head = facts.Head;
        var array = head.Args[scan.Array].Span!;
        Val i = head.Locals[scan.Cursor], zero = Smt.Const(0, 32);
        string version = head.Mem[head.Locals[scan.Map].Table!.Region];
        Val count = TableCount(version);
        if (facts.Assuming && _loopPrefixSites == null)
        {
            _inferredIndexState.Add(i.Smt);
            _inferredIndexState.Add(version);
            _inferredIndexState.Add(count.Smt);
        }
        Val At(Val k) => ElementOf(head, array, k);
        Val Probe(Val key) => scan.Operation == null ? key : _s.Binary(scan.Operation, head.Args[scan.Operand], key);
        (Cond Found, Val Index) Lookup(Val key)
        {
            string entry = $"({version} {TableKey(key, "Int32", head).Smt})";
            return (_s.And(_s.NonZero(count), ContainsEntry(entry)), _s.Name($"((_ extract 31 0) {entry})", 32));
        }

        facts.Add(_s.Compare("bvule", i, array.Length));
        facts.Add(_s.Compare("bvule", count, i));
        if (!scan.Probe)
        {
            // A uniform array contributes just one key after the first store.
            var first = At(zero);
            var uniform = facts.All(zero, array.Length, k => _s.Compare("=", At(k), first));
            var expected = _s.Ite(_s.NonZero(i), Smt.Const(1, 32), zero);
            facts.Add(_s.Or(_s.Not(uniform), _s.Compare("=", count, expected)));
        }
        facts.Add(facts.All(zero, i, k =>
        {
            Val value = At(k);
            var (found, hit) = Lookup(value);
            // A later occurrence may have replaced the original index.
            if (scan.Probe) return found;
            return _s.And(found, _s.And(_s.Compare("bvule", k, hit),
                _s.And(_s.Compare("bvult", hit, i), _s.Compare("=", At(hit), value))));
        }));
        if (scan.Probe)
        {
            // Two processed positions cannot match. The only probe key
            // allowed in the prefix is the position's own fixed point.
            facts.Add(facts.All(zero, i, k =>
            {
                Val value = At(k), key = Probe(value);
                var (found, hit) = Lookup(key);
                return _s.Or(_s.Not(found), _s.And(_s.Compare("=", key, value), _s.Compare("=", hit, k)));
            }));
            facts.Add(facts.All(i, array.Length, k =>
            {
                Val key = Probe(At(k));
                var (found, hit) = Lookup(key);
                return _s.Or(_s.Not(found), _s.And(_s.Compare("bvult", hit, k), _s.Compare("=", At(hit), key)));
            }));
        }
        return _s.Resize(_s.Binary("bvsub", array.Length, i), 64, true);
    }
}
