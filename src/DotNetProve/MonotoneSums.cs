using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    int? _samplePrefixTable;

    // Binary search using a total computed by an inner scan. Compare
    // the running sum at the pivot with a prefix table at an arbitrary
    // probe from the spec. The direction of the comparison is a guess.
    Dictionary<int, Loop>? MonotoneSums(Frame f, Val[] args)
    {
        if (Bound != null || f.Root || _referenceInputs.Length < 2 ||
            SpecOnlyIndices(args) is not [var probe] ||
            _referenceInputs.Where(a => !args.Any(v => v.Span == a)).ToArray() is not [{ ElemBytes: 8 } table] ||
            ScanInstructions(f, args) is not { } code || WritesMemory(f.Method) ||
            code.Where(x => x.Target >= 0 && x.Target < x.Pc).ToArray() is not [var innerBack, var outerBack] ||
            code.Count(x => x.Code.IsBranch()) != 6) return null;
        bool Scalar(Instruction x)
        {
            if (x.Code is Conv_i8 or Mul or Mul_ovf) return true;
            if (x.Code != Call) return false;
            var call = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand));
            if (call.HasThis || !DirectHelper(call) || call.Def is not { } fn || WritesMemory(fn) ||
                call.Sig.ReturnType is not ("Int32" or "Boolean") ||
                call.Sig.ParameterTypes.Any(t => t is not ("Int32" or "Int64"))) return false;

            // The replay must have no hidden control flow, assumptions or
            // state changes. The actual call still runs in the loop body.
            var md = fn.M.R.GetMethodDefinition(fn.H);
            var body = fn.M.Pe.GetMethodBody(md.RelativeVirtualAddress);
            return body.ExceptionRegions.IsEmpty &&
                Instructions(new Frame { Method = fn, Il = body.GetILReader() }, false) is { } il &&
                il.All(op => op.Argument >= 0 || IntLiteral(op) != null || op.Code is
                    Add or Add_ovf or Sub or Sub_ovf or Mul or Mul_ovf or Div or Conv_i8 or
                    Clt or Cgt or Ceq or Nop or Ret);
        }

        // Omit only the nested back edge when collecting the parent's
        // writes. The child executes from its own test through ProveLoop.
        if (ReadOnlyScan(code.Where(x => x != innerBack).ToList(), Scalar) is not { } parent ||
            ReadOnlyScan(code.Take(code.IndexOf(innerBack) + 1).ToList(), Scalar) is not { } child) return null;
        var outer = parent.Loop;
        var (inner, t, b) = child;
        int guard = code.IndexOf(outerBack) - 2;
        if (outer.Header >= inner.Header || inner.Exit >= outer.Test || guard <= b + 2 ||
            outerBack.Code is not (Blt or Blt_s) || code[guard].Pc != outer.Test || !code[guard + 1].LoadsLocal ||
            code[b + 1] is not { LoadsLocal: true } total || code[b + 2].Argument < 0 ||
            !CountedLoop(f, code, code.IndexOf(inner.Measure), innerBack, out int down) || down >= 0 ||
            b != t + 4 || code[t + 1].Argument < 0 || args[code[t + 1].Argument].Span is not { ElemBytes: 4 } data ||
            code[t + 2].Code != Ldlen || code[t + 3].Code != Conv_i4 ||
            inner.Body.Any(x => x.Code.IsBranch() || x.Code == Ret)) return null;
        int lo = code[guard].Local, hi = code[guard + 1].Local, cursor = code[t].Local, sum = total.Local;
        int threshold = code[b + 2].Argument;
        if (f.ArgSlots[threshold] != ScalarSlot("Int32") ||
            !inner.Modified.Contains((false, sum)) || f.LocalSlots[sum] != ScalarSlot("Int64") ||
            outer.Modified.Any(x => x.Arg || x.Slot != sum && f.LocalSlots[x.Slot] != ScalarSlot("Int32")) ||
            !outer.Modified.Contains((false, hi)) || inner.Modified.Any(x => x.Slot == lo || x.Slot == hi) ||
            inner.Body.Where(x => x.LoadsLocal && !inner.Modified.Contains((false, x.Local)))
                .Select(x => x.Local).Distinct().ToArray() is not [var pivot] ||
            !outer.Modified.Contains((false, pivot)) || pivot == lo || pivot == hi) return null;
        int update = inner.Body.FindIndex(x => x.StoresLocal && x.Local == sum);
        if (update != inner.Body.Count - 5 || update < 2) return null;

        Val Wide(Val x) => _s.Resize(x, 64, true);
        Cond Le(Val a, Val b) => _s.Compare("bvsle", a, b);
        Cond Lt(Val a, Val b) => _s.Compare("bvslt", a, b);
        Val SearchStep(LoopFacts facts)
        {
            var st = facts.Head;
            Val lower = st.Locals[lo], upper = st.Locals[hi], last = facts.Entry.Locals[hi];
            facts.Add(Le(facts.Entry.Locals[lo], lower));
            facts.Add(Le(lower, upper));
            facts.Add(Le(upper, last));
            facts.Add(_s.Compare("bvult", data.Length, table.Length));
            var fits = Le(facts.At(st, table, data.Length), Wide(st.Args[threshold]));
            facts.Add(_s.Or(_s.Not(fits), Le(lower, probe)));
            facts.Add(_s.Or(fits, _s.Or(Le(last, probe), Lt(probe, upper))));
            return _s.Binary("bvsub", Wide(upper), Wide(lower));
        }

        Val SumStep(LoopFacts facts)
        {
            var st = facts.Head;
            Val i = st.Locals[cursor], actual = st.Locals[sum], at = st.Locals[pivot];
            var remaining = CounterFacts(facts, i, data.Length, -1);
            Val expected = facts.At(st, table, i);
            facts.Add(Le(Smt.Const(0, 64), actual));
            // A sum of i nonnegative Int32 values fits below i * 2^31.
            // Check this bound even when the implementation uses wider terms.
            facts.Add(Le(actual, _s.Binary("bvshl", Wide(i), Smt.Const(31, 64))));
            facts.Add(_s.Or(Lt(at, probe), Le(actual, expected)));
            facts.Add(_s.Or(Lt(probe, at), Le(expected, actual)));

            // Instantiate the reference step at this index. The caller's
            // recurrence must establish it independently. Replay the same
            // scalar instructions with the probe replacing the pivot.
            Cond more = Lt(i, data.Length);
            var path = st.Fork(inner.Header, _s.And(st.Path, more));
            path.Locals[pivot] = probe;
            path.Locals[sum] = expected;
            for (int j = 0; j <= update; j++)
            {
                State? next = null;
                Step(f.Method.M, f, path, x => next = next == null ? x :
                    throw new Unsupported("a branching reference sum"), []);
                if (next == null || next.Pc != inner.Body[j].End)
                    throw new Unsupported("a non-linear reference sum");
                path = next;
            }
            Val successor = facts.At(st, table, _s.Binary("bvadd", i, OneIndex));
            facts.Add(_s.Or(_s.Not(more), _s.Compare("=", successor, path.Locals[sum])));
            return remaining;
        }

        var root = TrackScan(outer, new(SearchStep, ReadOnly: true));
        root.Children.Add(inner.Cut, TrackScan(inner, new(SumStep, ReadOnly: true)));
        _samplePrefixTable = table.Mem;
        _nestedLoops = true;
        return new() { [root.Cut] = root };
    }
}
