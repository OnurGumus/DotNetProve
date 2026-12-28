using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A counted scan keeps one variable-length row in a fresh array.
    // A nested read-only loop shortens it before the next write. Try
    // the caller's tables as rows, lengths and lower bounds. The body
    // must establish the next row regardless of how it updates the end.
    Dictionary<int, Loop>? PrefixRows(Frame f, Val[] args)
    {
        if (Bound != null || f.Root || _referenceFrame == null || _s.Quantifiers.Count == 0 ||
            _referenceInputs.Where(a => !args.Any(x => x.Span == a)).ToArray() is not
                [{ ElemBytes: 4 } rows, { ElemBytes: 4 } lengths, { ElemBytes: 4 } lower] ||
            ScanInstructions(f, args, allowLocalArray: true) is not { } code) return null;
        int pitch = ReferenceStride(_referenceFrame);
        if (pitch == 0) return null;
        if (f.Method.M.IsFSharp) code = JoinedComparison(code) ?? code;
        if (code.FindAll(x => x.Target >= 0 && x.Target < x.Pc) is not [var innerBack, var outerBack]) return null;
        bool Extra(Instruction x)
        {
            if (x.Code is Stelem_i4 or Ceq or Clt or Cgt) return true;
            if (x.Code != Call) return false;
            var call = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand));
            return !call.HasThis && DirectHelper(call) && call.Def is { } fn && !WritesMemory(fn) &&
                call.Sig.ReturnType is "Int32" or "Boolean" && call.Sig.ParameterTypes.All(t => t == "Int32");
        }

        if (ReadOnlyScan(code.Where(x => x != innerBack).ToList(), Extra) is not { } parent ||
            ReadOnlyScan(code.Take(code.IndexOf(innerBack) + 1).ToList()) is not { } child) return null;
        var outer = parent.Loop;
        var inner = child.Loop;
        int t = code.IndexOf(outerBack) - 4;
        if (outer.Header >= inner.Header || inner.Exit >= outer.Test || t <= child.Back ||
            !WritesOnlyInt32Locals(f, outer) || inner.Modified.Count != 1 ||
            !CountedLoop(f, code, code.IndexOf(outer.Measure), outerBack, out int down) || down >= 0 ||
            code[t].Pc != outer.Test || code[t + 1].Argument < 0 || code[t + 2].Code != Ldlen ||
            code[t + 3].Code != Conv_i4 || args[code[t + 1].Argument].Span is not { } input ||
            !outer.Body.Any(x => x.Code == Stelem_i4) ||
            outer.Body.Where(x => x.LoadsLocal && f.LocalSlots[x.Local] is { Type: "array", Elem: "Int32" })
                .Select(x => x.Local).Distinct().ToArray() is not [var dst]) return null;
        int cursor = code[t].Local, size = code[child.Test].Local;
        if (cursor == size) return null;

        bool Fresh(State st) => WholeArray(st.Locals[dst]) is int mem && !_regions[mem].PreExisting;
        Val Advance(LoopFacts facts)
        {
            var head = facts.Head;
            Val i = head.Locals[cursor], n = head.Locals[size];
            var output = head.Locals[dst].Span!;
            Val remaining = CounterFacts(facts, i, input.Length, down);
            facts.Add(_s.Compare("bvult", i, lengths.Length));
            facts.Add(_s.Compare("=", n, facts.At(head, lengths, i)));
            facts.Add(_s.Compare("bvule", n, i));
            facts.Add(_s.Compare("bvule", n, output.Length));
            Val offset = _s.Binary("bvmul", i, Smt.Const((uint)pitch, 32));
            if (facts.Assuming)
            {
                foreach (var p in SpecOnlyIndices(args)) _s.RangeAccess(n.Smt, p);
            }
            facts.Add(facts.All(ZeroIndex, n, j => _s.Compare("=", facts.At(head, output, j),
                facts.At(head, rows, _s.Binary("bvadd", offset, j)))));
            return remaining;
        }

        Val Shorten(LoopFacts facts)
        {
            var head = facts.Head;
            Val i = head.Locals[cursor], n = head.Locals[size];
            Val end = facts.At(head, lower, i);
            facts.Add(_s.Compare("bvule", end, n));
            facts.Add(_s.Compare("bvule", n, facts.Entry.Locals[size]));
            // The guard can read the last live slot. Instantiate the
            // reference predicates at the same position in the flat table.
            if (facts.Assuming)
            {
                Val last = _s.Binary("bvsub", n, OneIndex);
                Val offset = _s.Binary("bvmul", i, Smt.Const((uint)pitch, 32));
                Val flat = _s.Binary("bvadd", offset, last);
                _s.RangeAccess(facts.Entry.Locals[size].Smt, last);
                // A native length cast can give the same upper bound
                // different symbolic names. Try both the row number
                // and its last occupied cell for the caller's tables.
                foreach (var q in _s.Quantifiers)
                {
                    if (q.Hi == facts.Entry.Locals[size].Smt) continue;
                    _s.RangeAccess(q.Hi, i);
                    _s.RangeAccess(q.Hi, flat);
                }
            }
            return _s.Resize(n, 64, true);
        }

        var root = TrackScan(outer, new(Advance, dst, Fresh, LocalDestination: true));
        root.Children.Add(inner.Cut, TrackScan(inner, new(Shorten, ReadOnly: true)));
        _samplePrefixTable = (lengths.Mem, 0);
        _nestedLoops = true;
        return new() { [root.Cut] = root };
    }
}
