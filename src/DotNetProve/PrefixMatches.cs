using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record PrefixMatches(SpanV Required, SpanV Available, string RequiredMemory, string AvailableMemory,
        Func<Val, Val, Cond> Match);
    PrefixMatches? _prefixMatches;

    // Try a table indexed by prefix length. Some tables omit the
    // always-true empty prefix and store length k + 1 in slot k.
    // The branch only suggests a comparison. Check both loops in IL.
    Dictionary<int, Loop>? ReachablePrefixes(Frame f, Val[] args)
    {
        if (Bound != null || _prefixMatches != null || args is not [var required, var available] ||
            required.Span is not { } a || available.Span is not { } b ||
            a.Length.K <= ExactItems && b.Length.K <= ExactItems || !f.LocalSlots.Any(slot => slot.Elem == "Boolean") ||
            f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0)) return null;
        bool text = f.ArgSlots.All(x => x.Kind == 't');
        if (!text && (!f.ArgSlots.All(x => x.Elem == "Int32") ||
            WholeArray(required) == null || WholeArray(available) == null)) return null;
        if (Instructions(f, true, forwardSwitches: true) is not { } code || code.Any(x => x.SwitchTargets != null) ||
            code.Where(x => x.Code.IsBranch()).ToArray() is not
                [{ Code: Br or Br_s } enter, { Code: Br or Br_s } row, var skip, ..,
                 { Code: Bgt or Bgt_s } innerBack, { Code: Blt or Blt_s } outerBack] ||
            skip.Code is not (>= Beq_s and <= Blt_un_s or >= Beq and <= Blt_un) ||
            enter.End != outerBack.Target || row.End != innerBack.Target ||
            row.End >= row.Target || innerBack.End >= enter.Target ||
            !CountedLoop(f, code, code.IndexOf(enter), outerBack, out int down) || down >= 0 ||
            !CountedLoop(f, code, code.IndexOf(row), innerBack, out int i) || i < 0) return null;
        int j = code.First(x => x.Pc == enter.Target).Local;
        int alloc = code.FindIndex(x => x.Code == Newarr || x.Call == "Microsoft.FSharp.Collections.ArrayModule::ZeroCreate(Int32)!!0[]`1");
        if (alloc < 1 || alloc + 1 >= code.IndexOf(enter) ||
            code[alloc + 1] is not { StoresLocal: true } table || !BlockRules.LocalSlot(table.Local, f.LocalSlots.Length) ||
            f.LocalSlots[table.Local].Elem != "Boolean" || i == j) return null;
        bool includesEmpty = code[alloc - 1].Code is Add or Add_ovf;
        var outer = new Loop(enter.End, enter, enter.Target, outerBack.End, -1);
        var inner = new Loop(row.End, row, row.Target, innerBack.End, -1);
        foreach (var x in code.Where(x => x.Pc >= outer.Header && x.Pc < outerBack.Pc))
        {
            if (x.StoresLocal)
            {
                outer.Modified.Add((false, x.Local));
                if (x.Pc >= inner.Header && x.Pc < inner.Test) inner.Modified.Add((false, x.Local));
            }
            else if (x.Code.IsBranch())
            {
                if (x != row && x != innerBack && (x.Pc < inner.Header || x.Target <= x.Pc || x.Target > inner.Test))
                    return null;
            }
            else if (x.Code is ILOpCode.Call or Callvirt)
            {
                if (!text || x.Call is not ("System.String::get_Length()Int32" or "System.String::get_Chars(Int32)Char") ||
                    !PureAnnotation(f.Method.M, x)) return null;
            }
            else if (!x.LoadsLocal && x.Argument < 0 && IntLiteral(x) == null &&
                x.Code is not (Nop or Ldlen or Conv_i4 or Ldelem_i4 or Ldelem_u1 or Stelem_i1 or Add or Add_ovf or Sub or Sub_ovf))
                return null;
        }
        if (!WritesOnlyInt32Locals(f, outer) || !outer.Modified.SetEquals([(false, i), (false, j)]) ||
            !inner.Modified.SetEquals([(false, i)])) return null;

        bool Applicable(State entry)
        {
            if (_prefixMatches != null || entry.Args[0].Span != a || entry.Args[1].Span != b ||
                WholeArray(entry.Locals[table.Local]) == null) return false;
            Cond Match(Val x, Val y)
            {
                int op = (int)skip.Code;
                var test = _s.Compare(InstructionSemantics.BranchOperator(op), x, y);
                return InstructionSemantics.NegatesTest(op) ? test : _s.Not(test);
            }
            _prefixMatches = new(a, b, MemoryVersion(entry.Mem, a.Mem), MemoryVersion(entry.Mem, b.Mem), Match);
            if (_loopPrefixSites == null)
            {
                _s.Defs.Append("(declare-fun matched_prefix ((_ BitVec 32)) (_ BitVec 32))\n");
                _inferredOrderState.Add("matched_prefix");
            }
            return true;
        }

        Val Generate(LoopFacts facts, bool whole)
        {
            var head = facts.Head;
            var flags = head.Locals[table.Local].Span!;
            var spec = _prefixMatches!;
            Val rowIndex = head.Locals[j], cursor = head.Locals[i];
            Val measure = whole ? CounterFacts(facts, rowIndex, b.Length, -1) : CounterFacts(facts, cursor, a.Length, i);
            facts.Add(_s.Compare("=", flags.Length, includesEmpty ? _s.Binary("bvadd", a.Length, OneIndex) : a.Length));
            if (!whole) facts.Add(_s.Compare("bvule", cursor, a.Length));
            Val before = whole ? MatchStep(facts, spec, rowIndex) : MatchedLength(spec, rowIndex);
            Val after = whole ? before : MatchedLength(spec, _s.Binary("bvadd", rowIndex, OneIndex));
            // Every shorter prefix is reachable by truncation. During a
            // descending pass only entries above the cursor use the new row.
            facts.Add(facts.All(ZeroIndex, flags.Length, k =>
            {
                Val size = includesEmpty ? k : _s.Binary("bvadd", k, OneIndex);
                Val limit = whole ? before : _s.Ite(_s.Compare("bvugt", size, cursor), after, before);
                Val flag = _s.Resize(_s.FromCond(_s.Compare("bvule", size, limit)), 8, false);
                return _s.Compare("=", facts.At(head, flags, k), flag);
            }));
            return measure;
        }
        outer.Children.Add(inner.Cut, InferReadOnly(inner, new(facts => Generate(facts, false),
            table.Local, LocalDestination: true)));
        return new() { [outer.Cut] = InferReadOnly(outer, new(facts => Generate(facts, true),
            table.Local, Applicable, LocalDestination: true)) };
    }

    // Removing the last position can shorten a match by at most one.
    // A gain requires matching the next requirement there. Conversely
    // that match extends a witness of the previous length.
    Val MatchStep(LoopFacts facts, PrefixMatches spec, Val j)
    {
        Cond Accepts(Val count, Val item) => _s.And(_s.Compare("bvult", count, spec.Required.Length),
            spec.Match(facts.At(facts.Head, spec.Required, count), item));
        return PrefixStep(facts, facts.Head, spec.Available, j, end => MatchedLength(spec, end), Accepts);
    }

    // M(j) is the maximum number of leading requirements assigned to
    // distinct increasing positions below j. The bound also fixes M(0).
    Val MatchedLength(PrefixMatches spec, Val j)
    {
        Val value = _s.Name($"(matched_prefix {j.Smt})", 32);
        Cond fits = _s.And(_s.Compare("bvule", value, j), _s.Compare("bvule", value, spec.Required.Length));
        return _s.Ite(fits, value, ZeroIndex);
    }

    Inference? OrderedMatchScan(Frame f, Loop loop, int i, List<Instruction> body, List<Instruction> test)
    {
        if (_prefixMatches is not { } spec ||
            body is not [.., { StoresLocal: true } store] || store.Local == i ||
            test.Count == 0 || test[0].Argument < 0) return null;
        bool text = spec.Available.ElemBytes == 2;
        if (text ? test is not [_, { Call: "System.String::get_Length()Int32" }] ||
            !PureAnnotation(f.Method.M, test[1]) : test is not [_, { Code: Ldlen }, { Code: Conv_i4 }]) return null;
        foreach (var x in body)
        {
            if (x.StoresLocal)
            {
                if (x.Local != store.Local) return null;
            }
            else if (x.Code.IsBranch())
            {
                if (x.Target <= x.Pc || x.Target > loop.Test && x.Target != loop.Exit) return null;
            }
            else if (x.Code is ILOpCode.Call or Callvirt)
            {
                if (!text || x.Call is not ("System.String::get_Length()Int32" or "System.String::get_Chars(Int32)Char") ||
                    !PureAnnotation(f.Method.M, x)) return null;
            }
            else if (!x.LoadsLocal && x.Argument < 0 && IntLiteral(x) == null &&
                x.Code is not (Ldelem_i4 or Ldlen or Conv_i4 or Add or Add_ovf or Sub or Sub_ovf or Ceq or Clt or Cgt)) return null;
        }
        loop.Modified.Add((false, store.Local));
        bool Applicable(State entry) => entry.Args[test[0].Argument].Span == spec.Available &&
            entry.Args.Any(arg => arg.Span == spec.Required) &&
            MemoryVersion(entry.Mem, spec.Required.Mem) == spec.RequiredMemory &&
            MemoryVersion(entry.Mem, spec.Available.Mem) == spec.AvailableMemory;

        Val Generate(LoopFacts facts)
        {
            State head = facts.Head;
            Val j = head.Locals[i], n = spec.Available.Length;
            Val remaining = CounterFacts(facts, j, n, -1);
            Val length = MatchStep(facts, spec, j);
            facts.Add(_s.Compare("=", head.Locals[store.Local], length));
            // Any witness survives an extension of the available sequence.
            // This is what justifies stopping as soon as all requirements fit.
            if (facts.Assuming) facts.Add(_s.Compare("bvule", length, MatchedLength(spec, n)));
            return remaining;
        }
        return new(Generate, Applicable: Applicable, ReadOnly: true);
    }
}
