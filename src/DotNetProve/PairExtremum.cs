using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record PairExtremum(SpanV Source, string Memory, Val A, Val B, Val Score, ScoreOrder Order, Func<Val, Val, Cond, Val> Evaluate);
    PairExtremum? _pairExtremum;

    // The same pair must always give the same score on the saved input.
    // Only admit straight-line integer expressions and framework Min/Max.
    bool IsPairScore(MethodRef fn)
    {
        var md = fn.M.R.GetMethodDefinition(fn.H);
        if (md.RelativeVirtualAddress == 0 || md.DecodeSignature(new TypeText(fn.M), null) is not
            { Header.IsInstance: false, ParameterTypes: ["Int32[]", "Int32", "Int32"], ReturnType: "Int32" })
            return false;
        var body = fn.M.Pe.GetMethodBody(md.RelativeVirtualAddress);
        var frame = new Frame { Method = fn, Il = body.GetILReader() };
        if (body.ExceptionRegions.Length != 0 || Instructions(frame, true) is not [.., { Code: Ret }] code ||
            code.Any(x => x.Argument < 0 && IntLiteral(x) == null && !IntegerArithmetic(x) &&
                x.Code is not (Ldelem_i4 or Sub or Sub_ovf or Add or Add_ovf or Ret)))
            return false;
        foreach (var call in code.Where(x => x.Code == ILOpCode.Call))
            RequireFrameworkMember(world.Resolve(fn.M, MetadataTokens.EntityHandle(call.Operand)));
        return true;
    }

    // Read a reference calculation with two length-bounded loops and
    // best = Math.Max(best, Score(input, i, j)) (or Min). The syntax only
    // suggests a triangle. ProveLoop checks the starts, steps and updates.
    Dictionary<int, Loop>? PairReduction(Frame f, Val[] args)
    {
        if (_pairExtremum != null || Bound != null || args is not [var input] ||
            f.ArgSlots[0].Elem != "Int32" || input.Span is not { Length.K: null } source ||
            WholeArray(input) == null || Smt.NullOf(input).K != false ||
            f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0) ||
            Instructions(f, true, forwardSwitches: true) is not { } code || code.Any(x => x.SwitchTargets != null) ||
            code.Where(x => x.Code.IsBranch()).ToArray() is not [var enter, var row, var innerBack, var outerBack] ||
            enter.Code is not (Br or Br_s) || row.Code is not (Br or Br_s) ||
            innerBack.Code is not (Blt or Blt_s) || outerBack.Code is not (Blt or Blt_s) ||
            enter.End != outerBack.Target || row.End != innerBack.Target ||
            row.End >= row.Target || innerBack.End >= enter.Target ||
            code.Skip(code.IndexOf(outerBack) + 1).ToArray() is not [{ LoadsLocal: true } best, { Code: Ret }])
            return null;

        int Cursor(Instruction start, Instruction back) =>
            code.Where(x => x.Pc >= start.Target && x.Pc < back.Pc).ToArray() is
                [{ LoadsLocal: true } cursor, { Argument: 0 }, { Code: Ldlen }, { Code: Conv_i4 }] ? cursor.Local : -1;
        int i = Cursor(enter, outerBack), j = Cursor(row, innerBack);
        if (i < 0 || j < 0 || i == j || i == best.Local || j == best.Local ||
            code.Skip(code.IndexOf(row) + 1).Take(7).ToArray() is not [
                { LoadsLocal: true } prior, { Argument: 0 }, { LoadsLocal: true } left, { LoadsLocal: true } right,
                { Code: ILOpCode.Call } score, { Code: ILOpCode.Call } reduce, { StoresLocal: true } update] ||
            prior.Local != best.Local || update.Local != best.Local || left.Local != i || right.Local != j ||
            !IntegerArithmetic(reduce) || update.End > row.Target) return null;
        var m = f.Method.M;
        if (world.Resolve(m, MetadataTokens.EntityHandle(score.Operand)).Def is not { } fn || !IsPairScore(fn)) return null;
        RequireFrameworkMember(world.Resolve(m, MetadataTokens.EntityHandle(reduce.Operand)));

        var outer = new Loop(enter.End, enter, enter.Target, outerBack.End, -1);
        var inner = new Loop(row.End, row, row.Target, innerBack.End, -1);
        foreach (var x in code.Where(x => x.Pc >= outer.Header && x.Pc < outer.Test))
        {
            if (x.StoresLocal)
            {
                outer.Modified.Add((false, x.Local));
                if (x.Pc >= inner.Header && x.Pc < inner.Test) inner.Modified.Add((false, x.Local));
            }
            else if (!x.LoadsLocal && x.Argument < 0 && !x.Code.IsBranch() && IntLiteral(x) == null &&
                x != score && x != reduce && x.Code is not (Add or Add_ovf or Sub or Sub_ovf or Ldlen or Conv_i4))
                return null;
        }
        if (!WritesOnlyInt32Locals(f, outer) || !outer.Modified.SetEquals([(false, i), (false, j), (false, best.Local)]) ||
            !inner.Modified.SetEquals([(false, j), (false, best.Local)])) return null;

        var order = new ScoreOrder(_s, reduce.Call == "System.Math::Min(Int32,Int32)Int32");
        Val n = source.Length;
        Cond empty = _s.Compare("bvule", n, OneIndex);
        bool Applicable(State st)
        {
            if (_pairExtremum != null || st.Args[0].Span != source) return false;
            var memory = st.Mem;
            Val Evaluate(Val l, Val r, Cond path)
            {
                var results = Run(fn, [input, l, r], [], path, memory, checks: f.ChecksAt(score.Pc) | BodyChecks.NoThrow);
                if (results is not [{ Value: { Width: 32 } value }])
                    throw new Unsupported("expected one integer result from the pair score");
                return value;
            }

            // A nonempty finite triangle has an extremal pair. Its indices
            // are still arbitrary here, so check safety for every pair.
            Val a = _s.Fresh("pair_left", 32), b = _s.Fresh("pair_right", 32);
            Cond valid = _s.And(_s.Compare("bvult", a, b), _s.Compare("bvult", b, n));
            st.Path = _s.And(st.Path, _s.Or(empty, valid));
            Val seed = st.Locals[best.Local];
            // Only evaluate the hypothetical winner during induction.
            // A counterexample must execute the actual calls, even when a
            // bad starting index skips a pair whose score would throw.
            Val optimum = seed;
            if (_loopPrefixSites == null)
            {
                _inferredOrderState.Add(a.Smt);
                _inferredOrderState.Add(b.Smt);
                Val value = Evaluate(a, b, _s.And(st.Path, _s.Not(empty)));
                optimum = _s.Ite(empty, seed, order.Pick(seed, value));
            }
            _pairExtremum = new(source, MemoryVersion(memory, source.Mem), a, b, optimum, order, Evaluate);
            return true;
        }

        Val Generate(LoopFacts facts, bool wholeRows)
        {
            var pair = _pairExtremum!;
            var locals = facts.Head.Locals;
            Val a = locals[i], b = locals[j], total = locals[best.Local];
            Val measure = CounterFacts(facts, wholeRows ? a : b, n, -1);
            Cond passed = _s.Compare("bvult", pair.A, a);
            if (!wholeRows)
            {
                facts.Add(_s.Compare("bvult", a, b));
                passed = _s.Or(passed, _s.And(_s.Compare("=", a, pair.A), _s.Compare("bvult", pair.B, b)));
                if (facts.Assuming)
                {
                    Cond active = _s.Compare("bvult", b, n);
                    Val current = pair.Evaluate(a, b, _s.And(facts.Head.Path, active));
                    facts.Add(_s.Or(_s.Not(active), order.Covers(pair.Score, current)));
                }
            }
            // Completed rows and the current row prefix contain only real
            // candidates. Once they include the winner, equality must hold.
            facts.Add(order.Covers(pair.Score, total));
            facts.Add(_s.Or(_s.Not(_s.Or(empty, passed)), _s.Compare("=", total, pair.Score)));
            return measure;
        }
        outer.Children.Add(inner.Cut, InferReadOnly(inner, new(facts => Generate(facts, false), ReadOnly: true)));
        return new() { [outer.Cut] = InferReadOnly(outer, new(facts => Generate(facts, true),
            Applicable: Applicable, ReadOnly: true)) };
    }

    Dictionary<int, Loop>? PairExtremumScan(Frame f, Val[] args)
    {
        if (_pairExtremum is not { } pair || Bound != null || !args.Any(v => v.Span == pair.Source) ||
            f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0) ||
            Instructions(f, true, forwardSwitches: true) is not { } code || code.Any(x => x.SwitchTargets != null) ||
            ReadOnlyScan(code, IntegerArithmetic) is not { } scan) return null;
        var (loop, t, back) = scan;
        if (back != t + 2 || !code[t + 1].LoadsLocal || code[back].Code is not (Blt or Blt_s) ||
            code.Skip(back + 1).ToArray() is not [{ LoadsLocal: true } result, { Code: Ret }] ||
            !loop.Modified.Contains((false, result.Local)) || !WritesOnlyInt32Locals(f, loop)) return null;
        int l = code[t].Local, r = code[t + 1].Local;
        if (l == r || l == result.Local || r == result.Local || !loop.Modified.Contains((false, r))) return null;
        foreach (var call in loop.Body.Where(x => x.Code == ILOpCode.Call))
            RequireFrameworkMember(world.Resolve(f.Method.M, MetadataTokens.EntityHandle(call.Operand)));

        bool Applicable(State entry) => MemoryVersion(entry.Mem, pair.Source.Mem) == pair.Memory;
        Val Generate(LoopFacts facts)
        {
            State head = facts.Head;
            Val left = head.Locals[l], right = head.Locals[r], best = head.Locals[result.Local];
            facts.Add(_s.Compare("bvule", left, right));
            facts.Add(_s.Compare("bvult", right, pair.Source.Length));
            facts.Add(pair.Order.Covers(pair.Score, best));
            Cond inside = _s.And(_s.Compare("bvule", left, pair.A), _s.Compare("bvule", pair.B, right));
            facts.Add(_s.Or(inside, _s.Compare("=", best, pair.Score)));
            if (facts.Assuming)
            {
                // Only the independently evaluated score is bounded by the
                // optimum. The actual update and discarded side must prove
                // the invariant on every branch of the original IL.
                Cond active = _s.Compare("bvult", left, right);
                Val current = pair.Evaluate(left, right, _s.And(head.Path, active));
                facts.Add(_s.Or(_s.Not(active), pair.Order.Covers(pair.Score, current)));
            }
            return _s.Resize(_s.Binary("bvsub", right, left), 64, true);
        }
        return new() { [loop.Cut] = InferReadOnly(loop, new(Generate, Applicable: Applicable, ReadOnly: true)) };
    }
}
