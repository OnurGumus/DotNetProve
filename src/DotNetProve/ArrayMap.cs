using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // for (int i = 0; i < source.Length; i++) destination[i] = expression;
    // The induction hypothesis uses the same expression at every completed
    // index. ProveLoop still runs the store and checks the whole prefix.
    Dictionary<int, Loop>? ArrayMap(Frame f, Val[] args)
    {
        if (Bound != null ||
            ScanInstructions(f, args, allowText: true, allowLocalArray: true) is not { } code) return null;
        int b = code.FindIndex(x => x.Target >= 0 && x.Target <= x.Pc);
        if (b < 4) return null;
        int t = b - 4, h = code.FindIndex(x => x.Pc == code[b].Target);
        bool outputBound = code[t + 1].LoadsLocal && f.LocalSlots[code[t + 1].Local] is { Type: "array", Elem: "Int32" };
        int first = outputBound && h >= 3 && IntLiteral(code[h - 3]) == 1 ? 1 : 0;
        if (h < 3 || t - h < 8 || code[h - 1].Code is not (Br or Br_s) || code[h - 1].Target != code[t].Pc ||
            !CountedLoop(f, code, h - 1, code[b], out int countdown, first) || countdown >= 0 ||
            code[t + 2].Code != Ldlen || code[t + 3].Code != Conv_i4)
            return null;
        int source = code[t + 1].Argument, i = code[t].Local;
        if (code[t + 1].LoadsLocal && f.LocalSlots[code[t + 1].Local] is { Type: "array", Elem: "Char" })
            return CharacterMap(f, code, h, t, b, i, code[t + 1].Local);
        var dest = code[h];
        int slot = dest.LoadsLocal ? dest.Local : dest.Argument;
        if (outputBound)
        {
            if (!dest.LoadsLocal || dest.Local != code[t + 1].Local) return null;
        }
        else if ((uint)source >= args.Length || f.ArgSlots[source] is not { Type: "array", Elem: "Int32" }) return null;
        if (slot < 0 || !code[h + 1].LoadsLocal || code[h + 1].Local != i) return null;
        var target = (dest.LoadsLocal ? f.LocalSlots : f.ArgSlots)[slot];
        int store = t - 5;
        if (target.Type != "array" || (target.Elem, code[store].Code) is not
            (("Boolean", Stelem_i1) or ("Int32", Stelem_i4))) return null;
        if (code.Any(x => x.Code.IsBranch() && x != code[b] && (x.Target <= x.Pc ||
            ControlFlow.EntersLoop(x.Target, dest.Pc, code[t].Pc, code[b].End)))) return null;

        // A fresh destination can be shorter than its source. Replay the
        // actual index arithmetic for each earlier assignment, including
        // reflected indices and reads from an already computed prefix.
        // A final read-only search call suggests a relation on the cell.
        // Reject other calls, extra stores, side effects and control flow.
        MappedSearch? search = !outputBound && dest.LoadsLocal && target.Elem == "Int32" &&
            code[store - 1].Code == Call ? SearchResult(f, code[store - 1]) : null;
        // Small concrete maps are cheaper and give exact witnesses by
        // executing the stores, including searches on aliased inputs.
        if (search != null && args[source].Span?.Length.K is <= 3) return null;
        int end = search == null ? store : store - 1;
        for (int j = h + 2; j < end; j++)
        {
            var x = code[j];
            if (outputBound && (x.Argument >= 0 && f.ArgSlots[x.Argument] is { Type: "array", Elem: "Int32" } ||
                first == 1 && x.LoadsLocal && x.Local == slot || x.Code is Ldelem_i4 or Ldlen or Conv_i4 or Shr)) continue;
            if (!outputBound && x.Argument == source && j + 2 < end && code[j + 1].LoadsLocal &&
                code[j + 1].Local == i && code[j + 2].Code == Ldelem_i4) { j += 2; continue; }
            if (search != null && x.Argument >= 0 && (f.ArgSlots[x.Argument] is { Type: "array", Elem: "Int32" } ||
                f.ArgSlots[x.Argument] == ScalarSlot("Int64"))) continue;
            if (IntLiteral(x) != null || x.LoadsLocal && f.LocalSlots[x.Local] == ScalarSlot("Int32") ||
                x.Argument >= 0 && f.ArgSlots[x.Argument] == ScalarSlot("Int32") ||
                x.Code is Add or Sub or And or Or or Xor or Clt or Cgt or Ceq) continue;
            return null;
        }

        Val Destination(State st) => (dest.LoadsLocal ? st.Locals : st.Args)[slot];
        bool Applicable(State st) =>
            ProofRules.LoopContext(st.Stack.Count, _quiet, _constructing, _indices.Count, !_cctorOf.IsNil) &&
            st.Locals[i].K == (ulong)first && WholeArray(Destination(st)) is int dst &&
            (outputBound || search != null ?
                (outputBound || WholeArray(st.Args[source]) != null) &&
                !_regions[dst].PreExisting && !st.Args.Any(a => a.Span?.Mem == dst) :
                WholeArray(st.Args[source]) is int src &&
                (src != dst || !code.Skip(h + 2).Take(store - h - 2).Any(x => x.Code == Ldelem_i4)));

        Val? previous = null;
        Val Generate(LoopFacts facts)
        {
            State head = facts.Head;
            var output = Destination(head).Span!;
            Val index = head.Locals[i];
            Val length = outputBound ? output.Length : head.Args[source].Span!.Length;
            if (!outputBound) facts.Add(_s.Compare("=", length, output.Length));
            Val remaining = CounterFacts(facts, index, length, countdown);
            if (first == 1)
            {
                facts.Add(_s.Compare("bvsge", index, OneIndex));
                Val zero = Smt.Const(0, 32);
                facts.Add(_s.Compare("=", facts.At(head, output, zero), facts.At(facts.Entry, output, zero)));
                // Establish the range before replaying arithmetic that reads
                // an earlier result. The induction step checks both facts.
                facts.Add(facts.All(OneIndex, index, k => _s.Compare("bvule", facts.At(head, output, k), k)));
            }
            Cond Matches(Val k, Cond range)
            {
                var path = head.Fork(code[h + 2].Pc, range);
                path.Locals[i] = k;
                for (int j = h + 2; j < end; j++)
                {
                    State? next = null;
                    Step(f.Method.M, f, path, s => next = s, []);
                    if (next == null || next.Pc != code[j].End)
                        throw new Unsupported("a non-linear array map expression");
                    path = next;
                }
                Val cell = facts.At(head, output, k);
                if (search != null) return MappedBoundary(facts, search, path, cell);
                if (path.Stack is not [{ Width: 32 } value]) throw new Unsupported("an invalid array map expression");
                return _s.Compare("=", cell, _s.Resize(value, output.ElemBytes * 8, false));
            }

            // A rank argument identifies an original item. Track the
            // other observer in the result array, in either argument order.
            var probes = SpecOnlyIndices(args);
            if (probes.Length > 1 && _sortedSnapshots.Count != 0)
                probes = probes.Where(p => !_sortedSnapshots.Values.Any(s =>
                    s.Items.Any(item => item.Index.Smt == p.Smt))).ToArray();
            if (search != null && probes is [var observed])
            {
                Cond done = _s.Compare("bvult", observed, index);
                Val cell = facts.At(head, output, observed);
                if (facts.Assuming) previous = cell;
                Cond claim = _s.Or(_s.Not(done), Matches(observed, _s.And(head.Path, done)));
                if (facts.BeforeStep is { } before && previous != null)
                {
                    // Split preservation on whether the store just wrote
                    // this cell. Both implications are proof obligations.
                    Cond written = _s.Compare("=", observed, before[i]);
                    facts.Add(_s.Or(written, _s.Compare("=", cell, previous)));
                    facts.Add(_s.Or(_s.Not(written), claim));
                    facts.Add(_s.Or(written, claim));
                }
                else facts.Add(claim);
            }
            else facts.Add(Quantify(Smt.Const((uint)first, 32), index, head, f, false, false, Matches));
            return remaining;
        }

        var loop = new Loop(dest.Pc, code[h - 1], code[t].Pc, code[b].End, -1);
        var candidate = new Inference(Generate, slot, Applicable, LocalDestination: dest.LoadsLocal);
        loop.Body.AddRange(code.GetRange(h, t - h));
        loop.Modified.Add((false, i));
        bool track = outputBound || search != null;
        if (track) _retryScanPrefix = true;
        return new() { [loop.Cut] = track ? TrackScan(loop, candidate) : loop with { Inferred = candidate } };
    }

    bool _hasCharacterMap;

    // A conditional character assignment can compile to one store per
    // branch. Replay just the expression at a symbolic earlier index,
    // stopping before each store. The normal loop check executes the stores.
    Dictionary<int, Loop>? CharacterMap(Frame f, List<Instruction> code, int h, int t, int b, int i, int dst)
    {
        if (code.Any(x => x.Code.IsBranch() && x != code[b] &&
            (x.Target <= x.Pc || (x.Pc < code[h].Pc || x.Pc >= code[b].End) &&
                ControlFlow.EntersLoop(x.Target, code[h].Pc, code[t].Pc, code[b].End)))) return null;
        var expression = code.GetRange(h, t - h - 4);
        var stores = expression.Where(x => x.Code == Stelem_i2).Select(x => x.Pc).ToHashSet();
        if (stores.Count == 0) return null;
        foreach (var x in expression)
        {
            if (x.Code.IsBranch() && x.Target <= code[t - 4].Pc ||
                x.LoadsLocal && (x.Local == dst || f.LocalSlots[x.Local] == ScalarSlot("Int32")) ||
                x.Argument >= 0 && (f.ArgSlots[x.Argument].Kind == 't' || f.ArgSlots[x.Argument] == ScalarSlot("Int32")) ||
                IntLiteral(x) != null || x.Code is Add or Sub or Mul or Div or Rem or And or Or or Xor or Shr or
                    Clt or Cgt or Ceq or Stelem_i2 or Nop) continue;
            if (x.Code is ILOpCode.Call or Callvirt)
            {
                var callee = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand));
                if (callee.Key is "System.String::get_Length()Int32" or "System.String::get_Chars(Int32)Char")
                {
                    RequireFrameworkMember(callee);
                    continue;
                }
            }
            return null;
        }

        Val Generate(LoopFacts facts)
        {
            State head = facts.Head;
            var output = head.Locals[dst].Span!;
            Val index = head.Locals[i];
            Val remaining = CounterFacts(facts, index, output.Length, -1);
            facts.Add(Quantify(ZeroIndex, index, head, f, false, false, (k, range) =>
            {
                var first = head.Fork(code[h].Pc, range);
                first.Locals[i] = k;
                var work = new Stack<State>();
                work.Push(first);
                Cond matches = Cond.True;
                int steps = 0;
                while (work.TryPop(out var path))
                {
                    if (++steps > 256 || path.Pc >= code[t - 4].Pc)
                        throw new Unsupported("a character assignment needs one store on each path");
                    if (stores.Contains(path.Pc))
                    {
                        if (path.Stack is not [var array, var at, { Width: 32 } value] ||
                            WholeArray(array) != output.Mem || at.Smt != k.Smt)
                            throw new Unsupported("a character assignment must write the current position");
                        Cond same = _s.Compare("=", facts.At(head, output, k), _s.Resize(value, 16, false));
                        matches = _s.And(matches, _s.Or(_s.Not(path.Path), same));
                    }
                    else Step(f.Method.M, f, path, work.Push, []);
                }
                return matches;
            }));
            return remaining;
        }

        bool Applicable(State st) => st.Locals[i].K == 0 && WholeArray(st.Locals[dst]) != null;
        _hasCharacterMap = true;
        var loop = new Loop(code[h].Pc, code[h - 1], code[t].Pc, code[b].End, -1);
        loop.Body.AddRange(code.GetRange(h, t - h));
        loop.Modified.Add((false, i));
        return new() { [loop.Cut] = InferReadOnly(loop, new(Generate, dst, Applicable, LocalDestination: true)) };
    }
}
