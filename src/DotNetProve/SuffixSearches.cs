using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A forward search compares an element with a fixed starting
    // position. Use the loop's own comparison as the candidate test
    // for every position skipped, even if the cursor moves by a jump.
    sealed record ForwardTest(Loop Loop, int Cursor, int Branch);

    ForwardTest? ForwardComparison(Frame f)
    {
        if (f.ArgSlots.Length is not (2 or 3) ||
            f.ArgSlots[..^1].Any(x => x is not { Type: "array", Elem: "Int32" }) ||
            f.ArgSlots[^1] != ScalarSlot("Int32") || f.LocalRegion.Any(r => r >= 0) ||
            f.ArgRegion.Any(r => r >= 0) || Instructions(f, false) is not { } code) return null;
        if (f.Method.M.IsFSharp) code = JoinedComparison(code) ?? code;
        if (ReadOnlyScan(code) is not { } scan || !WritesOnlyInt32Locals(f, scan.Loop) ||
            scan.Loop.Modified.Count != 1 || WritesMemory(f.Method)) return null;
        var (loop, t, b) = scan;
        if (b != t + 11 || code[t + 1].Argument != 0 || code[t + 2].Code != Ldlen ||
            code[t + 3].Code != Conv_i4 || code[t + 4].Code is not (Bge or Bge_s) ||
            code[t + 5].Argument != 0 || !code[t + 6].LoadsLocal || code[t + 6].Local != code[t].Local ||
            code[t + 7].Code != Ldelem_i4 || code[t + 8].Argument != 0 ||
            code[t + 9].Argument != f.ArgSlots.Length - 1 || code[t + 10].Code != Ldelem_i4 ||
            code[b].Code is not (>= Beq_s and <= Blt_un_s or >= Beq and <= Blt_un)) return null;
        return new(loop, code[t].Local, (int)code[b].Code);
    }

    Cond Skipped(LoopFacts facts, SpanV data, int op, Val at, Val start)
    {
        var head = facts.Head;
        Cond test = _s.Compare(InstructionSemantics.BranchOperator(op),
            facts.At(head, data, at), facts.At(head, data, start));
        return InstructionSemantics.NegatesTest(op) ? _s.Not(test) : test;
    }

    Dictionary<int, Loop>? SuffixSearches(Frame f, Val[] args)
    {
        // The last extra integer in the spec is a candidate observer.
        // A wrong choice can leave a proof open, never change the call.
        if (Bound != null || f.Root || SpecOnlyIndices(args) is not [.., var witness]) return null;
        Cond Le(Val a, Val b) => _s.Compare("bvsle", a, b);
        Cond Lt(Val a, Val b) => _s.Compare("bvslt", a, b);
        Val Plus(Val a, Val b) => _s.Binary("bvadd", a, b);
        Val Minus(Val a, Val b) => _s.Binary("bvsub", a, b);
        if (ForwardComparison(f) is { } test && args[0].Span is { } data)
        {
            Val Forward(LoopFacts facts)
            {
                Val at = facts.Head.Locals[test.Cursor], start = facts.Head.Args[^1];
                facts.Add(Lt(start, at));
                facts.Add(Le(at, data.Length));
                facts.Add(_s.Or(Le(witness, start), _s.Or(Le(at, witness),
                    Skipped(facts, data, test.Branch, witness, start))));
                if (facts.Assuming) _s.RangeAccess(data.Length.Smt, at);
                return _s.Resize(Minus(data.Length, at), 64, true);
            }
            _retryScanPrefix = true;
            return new() { [test.Loop.Cut] = TrackScan(test.Loop, new(Forward, ReadOnly: true)) };
        }

        // Try a distance to the first match for each completed slot of
        // a backward map. The store and the helper's actual return paths
        // must establish both the target and the skipped interval.
        if (ScanInstructions(f, args, allowLocalArray: true) is not { } code ||
            ReadOnlyScan(code, x => x.Code is Call or Stelem_i4) is not { } scan ||
            !WritesOnlyInt32Locals(f, scan.Loop) || scan.Loop.Modified.Count != 1) return null;
        var (loop, t, b) = scan;
        int cursor = code[t].Local;
        if (b != t + 2 || IntLiteral(code[t + 1]) != 0 || code[b].Code is not (Bge or Bge_s) ||
            loop.Body is not [{ LoadsLocal: true } dest, { LoadsLocal: true } pos, var source, ..,
                { LoadsLocal: true } index, { Code: Call } call, { Code: Stelem_i4 }, { LoadsLocal: true } dec,
                { Code: Ldc_i4_1 }, { Code: Sub or Sub_ovf }, { StoresLocal: true }] ||
            pos.Local != cursor || index.Local != cursor || dec.Local != cursor ||
            f.LocalSlots[dest.Local] is not { Type: "array", Elem: "Int32" } ||
            source.Argument < 0 || args[source.Argument].Span is not { ElemBytes: 4 } input) return null;
        var helper = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(call.Operand));
        if (helper.HasThis || !DirectHelper(helper) || helper.Def is not { } fn || fn.M != f.Method.M ||
            helper.Sig.ReturnType != "Int32" || helper.TypeArgs.Length != 0) return null;
        bool usesOutput = loop.Body.Count == 11 && loop.Body[3].LoadsLocal && loop.Body[3].Local == dest.Local;
        if (usesOutput ? helper.Sig.ParameterTypes is not ["Int32[]", "Int32[]", "Int32"] :
            loop.Body.Count != 10 || helper.Sig.ParameterTypes is not ["Int32[]", "Int32"]) return null;
        if (ForwardComparison(CreateFrame(fn, [], ImmutableDictionary<int, string>.Empty)) is not { } predicate)
            return null;

        bool Fresh(State st) => WholeArray(st.Locals[dest.Local]) is int mem && !_regions[mem].PreExisting && mem != input.Mem;
        Val Backward(LoopFacts facts)
        {
            var head = facts.Head;
            var output = head.Locals[dest.Local].Span!;
            Val i = head.Locals[cursor], n = input.Length, begin = Plus(i, OneIndex);
            facts.Add(_s.Compare("=", output.Length, n));
            facts.Add(_s.Compare("bvule", begin, n));
            if (facts.Assuming)
                foreach (var p in SpecOnlyIndices(args)) _s.RangeAccess(n.Smt, p);
            facts.Add(facts.All(begin, n, j =>
            {
                Val d = facts.At(head, output, j), match = Plus(j, d);
                Cond none = _s.Compare("=", d, ZeroIndex);
                Cond found = _s.Or(none, _s.Not(Skipped(facts, input, predicate.Branch, match, j)));
                Cond outside = _s.Or(Le(witness, j), _s.And(_s.Not(none), Le(match, witness)));
                Cond earlier = _s.Or(outside, Skipped(facts, input, predicate.Branch, witness, j));
                return _s.And(_s.Compare("bvult", d, Minus(n, j)), _s.And(found, earlier));
            }));
            return _s.Resize(begin, 64, true);
        }
        _retryScanPrefix = true;
        return new() { [loop.Cut] = TrackScan(loop, new(Backward, dest.Local, Fresh, LocalDestination: true)) };
    }
}
