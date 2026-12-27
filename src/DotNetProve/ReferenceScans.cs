using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // Keep the spec's arrays as candidate reference sequences. Their order
    // is only a search heuristic. A table, including any aliases, must agree
    // with the actual initial values and every update of the compiled loop.
    Frame? _referenceFrame;
    SpanV[] _referenceInputs = [];
    Val[] _referenceIndices = [];

    void RememberReferences(Frame frame, Val[] args)
    {
        _referenceFrame = frame;
        _referenceIndices = args.Where((v, i) => frame.ArgSlots[i] == ScalarSlot("Int32")).ToArray();
        _referenceInputs = args.Where((v, i) =>
                frame.ArgSlots[i] is { Type: "array", Elem: "Int32" or "Int64" } && WholeArray(v) != null)
            .Select(v => v.Span!).ToArray();
    }

    // Passing an argument can change its metadata while retaining its
    // symbolic value. Compare expressions when choosing observers.
    Val[] SpecOnlyIndices(Val[] args) =>
        _referenceIndices.Where(v => !args.Any(a => a.Smt == v.Smt)).ToArray();

    Dictionary<int, Loop>? ReferenceScan(Frame f, Val[] args)
    {
        if (Bound != null || f.Root || f.LocalSlots.Length == 0 ||
            _referenceInputs.Length == 0 && _referenceIndices.Length == 0 ||
            f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0)) return null;
        if (Instructions(f, false) is not { } code) return null;
        if (f.Method.M.IsFSharp) code = JoinedComparison(code) ?? code;
        if (ReadOnlyScan(code, x => x.Code is Call or Callvirt or Conv_i8 or Conv_i4 or Mul or Mul_ovf or Rem or Ceq or Clt or Cgt) is not { } scan)
            return null;
        var (loop, t, b) = scan;
        int enter = code.IndexOf(loop.Measure), i = code[t].Local;
        bool inclusive = code[b].Code is Ble or Ble_s;
        if (!WritesOnlyInt32Locals(f, loop) || WritesMemory(f.Method)) return null;
        if (b == t + 2 && code[t + 1].LoadsLocal && code[b].Code is Blt or Blt_s &&
            loop.Modified.Contains((false, code[t + 1].Local)))
            return ShrinkingInterval(loop, i, code[t + 1].Local, args);
        if (b == t + 9 && IntLiteral(code[t + 1]) == 0 && code[t + 2].Code is Ble or Ble_s &&
            code[t + 4].LoadsLocal && code[t + 4].Local == i && IntLiteral(code[t + 5]) == 1 &&
            code[t + 6].Code == Sub && code[t + 7].Code == Ldelem_i4 &&
            code[b].Code is >= Beq_s and <= Blt_un_s or >= Beq and <= Blt_un)
            return SuffixScan(f, args, loop, i, code[t + 3].Argument, code[t + 8].Argument, (int)code[b].Code);
        // Remove one occurrence per parameter, even for aliased arrays.
        var tables = _referenceInputs.ToList();
        foreach (var a in args)
            if (a.Span != null) tables.Remove(a.Span);
        if (tables.Count == 0 || _s.Quantifiers.Count == 0 || enter < 2 ||
            !code[enter - 1].StoresLocal || code[enter - 1].Local != i ||
            IntLiteral(code[enter - 2]) is not int start || start < 0 ||
            !inclusive && code[b].Code is not (Blt or Blt_s) ||
            loop.Body is not [.., { LoadsLocal: true } load, var step, { Code: Add or Add_ovf }, { StoresLocal: true } store] ||
            load.Local != i || store.Local != i || IntLiteral(step) != 1 ||
            code[^1].Code != Ret) return null;

        Val limit;
        int arg = code[t + 1].Argument;
        if (b == t + 2 && IntLiteral(code[t + 1]) is int constant)
            limit = Smt.Const(unchecked((uint)constant), 32);
        else if (b == t + 2 && (uint)arg < args.Length && f.ArgSlots[arg] == ScalarSlot("Int32"))
            limit = args[arg];
        else if (b == t + 4 && (uint)arg < args.Length && WholeArray(args[arg]) != null &&
                 code[t + 2].Code == Ldlen && code[t + 3].Code == Conv_i4)
            limit = args[arg].Span!.Length;
        else return null;

        // Values read before the first assignment may carry state between
        // iterations. Temporary registers still belong to loop.Modified.
        var carried = loop.Modified.Select(x => x.Slot).Where(s => s != i &&
            loop.Body.First(x => x.Local == s).LoadsLocal).Order().ToArray();
        if (!code.Skip(b + 1).Any(x => x.LoadsLocal && carried.Contains(x.Local)) || carried.Length > 1 && start == 0) return null;
        if (tables.Count != 1 && tables.Count != carried.Length) return null;
        // A sliding window shifts the remaining registers left by one. A
        // set of parallel recurrences keeps one register per table.
        if (tables.Count == 1 && carried.Length > 1)
        {
            if (start < carried.Length || !code.Skip(b + 1).Any(x => x.LoadsLocal && x.Local == carried[^1])) return null;
            for (int j = 1; j < carried.Length; j++)
            {
                int at = loop.Body.FindIndex(x => x.StoresLocal && x.Local == carried[j - 1]);
                if (at < 1 || !loop.Body[at - 1].LoadsLocal || loop.Body[at - 1].Local != carried[j]) return null;
            }
        }

        // When a register samples an input at the current index, try
        // bounding the latest sample and any index observed by the spec
        // by that input. Retaining a previous sample can preserve this
        // relation when the source is sorted.
        SpanV? SampledSource(int slot)
        {
            int at = loop.Body.FindIndex(x => x.StoresLocal && x.Local == slot);
            if (start != 1 || at < 3 || loop.Body[at - 1].Code != Ldelem_i4 ||
                !loop.Body[at - 2].LoadsLocal || loop.Body[at - 2].Local != i) return null;
            int n = loop.Body[at - 3].Argument;
            return (uint)n < args.Length && f.ArgSlots[n] is { Type: "array", Elem: "Int32" } &&
                WholeArray(args[n]) != null ? args[n].Span : null;
        }

        Val Generate(LoopFacts facts)
        {
            var head = facts.Head;
            Val cursor = head.Locals[i];
            Val end = limit;
            if (inclusive)
            {
                facts.Add(_s.Compare("bvslt", limit, Smt.Const(int.MaxValue, 32)));
                end = _s.Binary("bvadd", limit, OneIndex);
            }
            facts.Add(_s.Compare("bvsge", cursor, Smt.Const((uint)start, 32)));
            facts.Add(_s.Compare("bvsle", cursor, end));
            if (facts.Assuming) _s.NoteAccess(cursor.Smt);
            for (int j = 0; j < carried.Length; j++)
            {
                SpanV table = tables.Count == 1 ? tables[0] : tables[j];
                int lag = start == 0 ? 0 : tables.Count == 1 ? carried.Length - j : 1;
                Val at = lag == 0 ? cursor : _s.Binary("bvsub", cursor, Smt.Const((uint)lag, 32));
                facts.Add(_s.Compare("bvult", at, table.Length));
                Val actual = _s.Resize(head.Locals[carried[j]], table.ElemBytes * 8, true);
                facts.Add(_s.Compare("=", actual, facts.At(head, table, at)));
                if (table.ElemBytes == 4 && SampledSource(carried[j]) is { } source)
                {
                    facts.Add(_s.Compare("bvule", cursor, source.Length));
                    facts.Add(_s.Compare("bvsle", actual, facts.At(head, source, at)));
                    foreach (var k in _referenceIndices)
                        facts.Add(_s.Or(_s.Compare("bvuge", k, cursor),
                            _s.Compare("bvsle", facts.At(head, table, k), facts.At(head, source, k))));
                }
            }
            return _s.Binary("bvsub", _s.Resize(end, 64, true), _s.Resize(cursor, 64, true));
        }
        _retryScanPrefix = true;
        return new() { [loop.Cut] = InferReadOnly(loop, new(Generate, ReadOnly: true)) };
    }

    // A second cursor can be the size of a live output prefix. A
    // position written at input p is still live if the reference sizes
    // never return to that position after p. No particular push or pop
    // condition is assumed. Verify both the size and the observed cell.
    Dictionary<int, Loop>? LivePrefix(Frame f, Val[] args)
    {
        if (Bound != null || f.Root || _referenceInputs.Length == 0 || SpecOnlyIndices(args) is not [var p] ||
            !f.LocalSlots.Any(x => x is { Type: "array", Elem: "Char" or "Int32" }) ||
            f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0) ||
            _referenceInputs.Where(s => !args.Any(x => x.Span == s)).ToArray() is not [{ ElemBytes: 4 } sizes] ||
            Instructions(f, true, forwardSwitches: true) is not { } code || code.Any(x => x.SwitchTargets != null))
            return null;
        bool Extra(Instruction x) => x.Code is Stelem_i2 or Stelem_i4 ||
            x.Code is Call or Callvirt && x.Call is "System.String::get_Length()Int32" or "System.String::get_Chars(Int32)Char" &&
                PureAnnotation(f.Method.M, x);
        if (ReadOnlyScan(code, Extra) is not { } scan || !WritesOnlyInt32Locals(f, scan.Loop)) return null;
        var (loop, t, b) = scan;
        if (loop.Modified.Count != 2 || !CountedLoop(f, code, code.IndexOf(loop.Measure), code[b], out int down) ||
            down >= 0 || code[t + 1].Argument < 0 ||
            args[code[t + 1].Argument].Span is not { } input) return null;
        bool text = b == t + 3 && code[t + 2].Call == "System.String::get_Length()Int32";
        if (text ? input.ElemBytes != 2 : b != t + 4 || code[t + 2].Code != Ldlen ||
            code[t + 3].Code != Conv_i4 || input.ElemBytes != 4) return null;
        int cursor = code[t].Local, size = loop.Modified.Single(x => x.Slot != cursor).Slot;
        var outputs = loop.Body.Where(x => x.LoadsLocal &&
            f.LocalSlots[x.Local] is { Type: "array", Elem: "Char" or "Int32" }).Select(x => x.Local).Distinct().ToArray();
        if (outputs is not [var dst] || !loop.Body.Any(x => x.Code == (text ? Stelem_i2 : Stelem_i4))) return null;

        bool Applicable(State st) => st.Locals[cursor].K == 0 && WholeArray(st.Locals[dst]) is int mem &&
            !_regions[mem].PreExisting && st.Locals[dst].Span!.ElemBytes == input.ElemBytes;
        Val Generate(LoopFacts facts)
        {
            var head = facts.Head;
            Val i = head.Locals[cursor], n = head.Locals[size];
            var output = head.Locals[dst].Span!;
            Val remaining = CounterFacts(facts, i, input.Length, down);
            facts.Add(_s.Compare("bvult", i, sizes.Length));
            facts.Add(_s.Compare("=", n, facts.At(head, sizes, i)));
            facts.Add(_s.Compare("bvule", n, i));
            facts.Add(_s.Compare("bvule", n, output.Length));
            Val slot = facts.At(head, sizes, p);
            Cond erased = facts.Any(_s.Binary("bvadd", p, OneIndex), sizes.Length, j =>
                _s.Compare("bvsle", facts.At(head, sizes, j), slot));
            Cond absent = _s.Or(_s.Compare("bvuge", p, i), erased);
            facts.Add(_s.Or(absent, _s.Compare("bvult", slot, n)));
            Cond same = _s.Compare("=", facts.At(head, output, slot), facts.At(head, input, p));
            facts.Add(_s.Or(absent, same));
            return remaining;
        }
        _retryScanPrefix = true;
        return new() { [loop.Cut] = TrackScan(loop, new(Generate, dst, Applicable, LocalDestination: true)) };
    }

    // For a search with two moving endpoints, try enclosing a value
    // from the spec throughout the search. Verify containment, progress
    // and the actual return value regardless of how the pivot is chosen.
    Dictionary<int, Loop>? ShrinkingInterval(Loop loop, int lower, int upper, Val[] args)
    {
        var targets = SpecOnlyIndices(args);
        if (targets.Length != 1 || lower == upper) return null;
        Val Generate(LoopFacts facts)
        {
            Val lo = facts.Head.Locals[lower], hi = facts.Head.Locals[upper];
            facts.Add(_s.Compare("bvsle", facts.Entry.Locals[lower], lo));
            facts.Add(_s.Compare("bvsle", lo, targets[0]));
            facts.Add(_s.Compare("bvsle", targets[0], hi));
            facts.Add(_s.Compare("bvsle", hi, facts.Entry.Locals[upper]));
            return _s.Binary("bvsub", _s.Resize(hi, 64, true), _s.Resize(lo, 64, true));
        }
        _retryScanPrefix = true;
        return new() { [loop.Cut] = InferReadOnly(loop, new(Generate, ReadOnly: true)) };
    }

    // A backward scan may skip more than one element. At each index
    // observed by the spec, check that the guard held throughout the
    // skipped suffix. The body must justify the entire jump.
    Dictionary<int, Loop>? SuffixScan(Frame f, Val[] args, Loop loop, int i, int source, int bound, int op)
    {
        if ((uint)source >= args.Length || f.ArgSlots[source] is not { Type: "array", Elem: "Int32" } ||
            WholeArray(args[source]) == null || (uint)bound >= args.Length ||
            f.ArgSlots[bound] != ScalarSlot("Int32") || loop.Modified.Count != 1) return null;
        var indices = SpecOnlyIndices(args);
        if (indices.Length == 0) return null;
        Val Generate(LoopFacts facts)
        {
            var data = args[source].Span!;
            Val cursor = facts.Head.Locals[i], end = facts.Entry.Locals[i];
            facts.Add(_s.Compare("bvule", end, data.Length));
            facts.Add(_s.Compare("bvule", cursor, end));
            foreach (Val k in indices)
            {
                Cond test = _s.Compare(BlockRules.BranchTest(op), facts.At(facts.Head, data, k), args[bound]);
                if (InstructionSemantics.NegatesTest(op)) test = _s.Not(test);
                facts.Add(_s.Or(_s.Compare("bvult", k, cursor), _s.Or(_s.Compare("bvuge", k, end), test)));
            }
            return _s.Resize(cursor, 64, true);
        }
        _retryScanPrefix = true;
        return new() { [loop.Cut] = InferReadOnly(loop, new(Generate, ReadOnly: true)) };
    }
}
