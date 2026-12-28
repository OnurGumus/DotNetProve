using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // F# can lower "length guard && comparison" to a Boolean join.
    // Recognize the read-only suffix for candidate selection only. Keep
    // the real test PC, body and back edge for the induction step.
    static List<Instruction>? JoinedComparison(List<Instruction> code)
    {
        int b = code.FindIndex(x => x.Target >= 0 && x.Target <= x.Pc);
        if (b < 6 || code[b].Code is not (Brtrue or Brtrue_s)) return null;
        int h = code.FindIndex(x => x.Pc == code[b].Target);
        if (h < 1 || code[h - 1].Code is not (Br or Br_s)) return null;
        int t = code.FindIndex(x => x.Pc == code[h - 1].Target);
        if (t <= h || t >= b) return null;
        int first = t;
        while (first < b && code[first].Code == Nop) first++;
        int zero = b - 1;
        while (zero > first && code[zero].Code == Nop) zero--;
        if (zero <= first + 2 || IntLiteral(code[zero]) != 0 ||
            code[zero - 1].Code is not (Br or Br_s) || code[zero - 1].Target != code[b].Pc) return null;
        int cmp = zero - 2;
        while (cmp > first && code[cmp].Code == Nop) cmp--;
        // F# also emits "comparison == false" for <= and >=.
        bool inverted = cmp >= first + 3 && code[cmp].Code == Ceq && IntLiteral(code[cmp - 1]) == 0 &&
            code[cmp - 2].Code is Clt or Cgt;
        if (inverted) cmp -= 2;
        if (cmp <= first || code[cmp].Code is not (Ceq or Clt or Cgt or Clt_un or Cgt_un or Ldelem_u1)) return null;
        // No entry into the discarded nops or either arm of the join.
        if (code.Any(x => x.Target > code[t].Pc && x.Target < code[first].Pc ||
            x.Target >= code[cmp].Pc && x.Target <= code[b].Pc && x.Pc != code[zero - 1].Pc &&
            !(x.Pc >= code[first].Pc && x.Pc < code[cmp].Pc && x.Target == code[zero].Pc))) return null;
        var test = code.GetRange(first, cmp - first);
        test[0] = test[0] with { Pc = code[t].Pc };
        for (int i = 0; i < test.Count; i++)
            if (test[i].Target == code[zero].Pc)
                test[i] = test[i] with { Target = code[b].End };
        if (code[cmp].Code == Ldelem_u1)
            return [.. code.Take(t), .. test, code[cmp], .. code.Skip(b)];
        var branch = code[cmp].Code switch
        {
            Ceq => Beq, Clt => inverted ? Bge : Blt, Cgt => inverted ? Ble : Bgt,
            Clt_un => Blt_un, _ => Bgt_un
        };
        return [.. code.Take(t), .. test, code[b] with { Code = branch }, .. code.Skip(b + 1)];
    }

    // A conditional branch in the body can bypass an early return.
    // Alternatively, the last comparison in a short-circuit test can
    // take the back edge. In both cases try the taken condition over
    // the visited range. These are proposals, never trusted summaries.
    Inference? ScanPredicate(Frame f, Loop loop, List<Instruction> code, int t, int b, bool flags = false)
    {
        var load = flags ? Ldelem_u1 : Ldelem_i4;
        string element = flags ? "Boolean" : "Int32";
        int cursor = code[t].Local;
        int p = t - loop.Body.Count;
        bool IsArray(Instruction x) =>
            x.Argument >= 0 && f.ArgSlots[x.Argument].Type == "array" && f.ArgSlots[x.Argument].Elem == element ||
            x.LoadsLocal && f.LocalSlots[x.Local].Type == "array" && f.LocalSlots[x.Local].Elem == element;
        static Val Source(State st, Instruction x) =>
            x.LoadsLocal ? st.Locals[x.Local] : st.Args[x.Argument];

        // A sequence of length guards before an element predicate.
        bool inTest = code.FindIndex(t, b - t, x => x.Code == load) >= 0;
        if (inTest)
        {
            p = t;
            while (p + 5 < b && code[p].LoadsLocal && code[p].Local == cursor &&
                IsArray(code[p + 1]) && code[p + 2].Code == Ldlen && code[p + 3].Code == Conv_i4 &&
                code[p + 4].Code is Bge or Bge_s) p += 5;
            if (p == t) return null;
        }

        // Allow a postincrement or postdecrement inside a subscript.
        // ProveLoop executes the stores and checks that the actual new
        // indices preserve every range fact and decrease the measure.
        int end = inTest ? b + 1 : t;
        bool Element(out Instruction array, out int index, out bool fromEnd)
        {
            array = code[p];
            index = -1;
            fromEnd = false;
            if (p + 2 >= end || !IsArray(array)) return false;
            // A shared cursor can count from the end of each array.
            // Keep each length attached to its own element load.
            if (!flags && inTest && p + 8 < end && IsArray(code[p + 1]) &&
                (array.Argument >= 0 ? code[p + 1].Argument == array.Argument :
                    code[p + 1].LoadsLocal && code[p + 1].Local == array.Local) &&
                code[p + 2].Code == Ldlen && code[p + 3].Code == Conv_i4 && code[p + 4].Code == Ldc_i4_1 &&
                code[p + 5].Code is Sub or Sub_ovf && code[p + 6].LoadsLocal &&
                code[p + 7].Code is Sub or Sub_ovf && code[p + 8].Code == Ldelem_i4)
            {
                index = code[p + 6].Local;
                fromEnd = true;
                p += 9;
                return true;
            }
            if (!code[p + 1].LoadsLocal) return false;
            index = code[p + 1].Local;
            p += 2;
            if (p + 4 < end && code[p].Code == Dup && code[p + 1].Code == Ldc_i4_1 &&
                code[p + 2].Code is Add or Add_ovf or Sub or Sub_ovf &&
                code[p + 3].StoresLocal && code[p + 3].Local == index) p += 4;
            return code[p++].Code == load;
        }

        if (!Element(out var first, out int i, out bool reverseFirst) || i != cursor || p >= end) return null;
        if (flags && !ExecutionRules.TruthBranch((int)code[p].Code)) return null;
        int? mask = null;
        if (p + 2 < end && IntLiteral(code[p]) is int bits && code[p + 1].Code == And)
        {
            mask = bits;
            p += 2;
        }
        Instruction? second = null;
        bool reverseSecond = false;
        int j = i, parameter = -1;
        int? constant = null;
        if (!ExecutionRules.TruthBranch((int)code[p].Code))
        {
            if (IntLiteral(code[p]) is int k) { constant = k; p++; }
            else if (code[p].Argument is >= 0 and var arg && f.ArgSlots[arg] == ScalarSlot("Int32"))
            {
                parameter = arg;
                p++;
            }
            else if (Element(out var other, out j, out reverseSecond)) second = other;
            else return null;
        }
        if (p >= end || code[p].Code is not (>= Brfalse_s and <= Blt_un_s or >= Brfalse and <= Blt_un))
            return null;
        var branch = code[p];
        // In a counting scan, the taken branch skips count++ instead of
        // skipping an early return. Both loops use the same element test.
        int counter = -1;
        // F# can lower the two arms to a join with nops and a forward
        // branch before the cursor update. Keep the original IL for the
        // induction step, including both paths through the join.
        bool JoinsCursor()
        {
            if (p + 9 > t || branch.Target < code[p + 5].Pc || branch.Target > code[t - 4].Pc) return false;
            for (int k = p + 5; k < t - 4; ++k)
                if (code[k].Code != Nop &&
                    !(code[k].Code is Br or Br_s && code[k].Target == code[t - 4].Pc)) return false;
            return true;
        }
        if (!inTest && JoinsCursor() && second == null &&
            code[p + 1].LoadsLocal && code[p + 1].Local != cursor &&
            Increment(p + 1, code[p + 1].Local) && Increment(t - 4, cursor) &&
            b - t == 4 && code[t + 1].Argument == first.Argument && code[t + 1].Local == first.Local)
            counter = code[p + 1].Local;
        else if (inTest ? p != b : branch.Target <= branch.Pc ||
            !code.Skip(p + 1).TakeWhile(x => x.Pc < branch.Target).Any(x => x.Code == Ret)) return null;

        bool Increment(int at, int slot) =>
            code[at].LoadsLocal && code[at].Local == slot && code[at + 1].Code == Ldc_i4_1 &&
            code[at + 2].Code is Add or Add_ovf && code[at + 3].StoresLocal && code[at + 3].Local == slot;

        bool paired = i != j;
        bool backward = !inTest && !paired && b - t == 2 && code[t + 1].Code == Ldc_i4_0 &&
            code[b].Code is Bge or Bge_s or Bgt or Bgt_s;
        if (!inTest && !backward)
        {
            if (code[b].Code is not (Blt or Blt_s)) return null;
            if (paired)
            {
                if (!loop.Modified.Contains((false, j)) ||
                    !code[b - 1].LoadsLocal || code[b - 1].Local != j) return null;
            }
            else if (b - t != 4 || !IsArray(code[t + 1]) ||
                code[t + 2].Code != Ldlen || code[t + 3].Code != Conv_i4) return null;
        }
        if (paired && inTest || loop.Modified.Count != (paired || counter >= 0 ? 2 : 1)) return null;

        bool Applicable(State st)
        {
            if (!ProofRules.LoopContext(st.Stack.Count, _quiet, _constructing, _indices.Count, !_cctorOf.IsNil) ||
                !backward && st.Locals[i].K != 0 ||
                counter >= 0 && st.Locals[counter].K != 0 ||
                (backward || paired) && st.Locals[j].K != null) return false;
            bool Eligible(Val v) => v.Span is { } a && a.ElemBytes == (flags ? 1 : 4) && (flags || a.Length.K == null) &&
                WholeArray(v) != null && (Smt.NullOf(v).K == false ||
                    counter >= 0 && Answer(_s.And(st.Path, Smt.NullOf(v)), limitMs: 150) == "unsat") &&
                !BoundedScan(st, a.Length);
            var source = Source(st, first);
            if (!Eligible(source)) return false;
            if (second == null) return true;
            var other = Source(st, second);
            return source == other || Eligible(other);
        }

        Val Generate(LoopFacts facts)
        {
            var head = facts.Head;
            var a = Source(head, first).Span!;
            var other = second == null ? null : Source(head, second).Span!;
            Val zero = Smt.Const(0, 32), one = Smt.Const(1, 32);
            Val AddOne(Val x) => _s.Binary("bvadd", x, one);
            Val Minus(Val x, Val y) => _s.Binary("bvsub", x, y);
            Val Mirror(Val k) => Minus(Minus(a.Length, one), k);
            Cond Continue(Val k, Val l)
            {
                Val x = facts.At(head, a, reverseFirst ? Mirror(k) : k);
                if (mask is int m) x = _s.Binary("bvand", x, Smt.Const(unchecked((uint)m), 32));
                int op = (int)branch.Code;
                Cond test;
                if (ExecutionRules.TruthBranch(op)) test = _s.NonZero(x);
                else
                {
                    Val y = other != null ? facts.At(head, other, reverseSecond ? Minus(Minus(other.Length, one), l) : l) :
                        parameter >= 0 ? head.Args[parameter] : Smt.Const(unchecked((uint)constant!.Value), 32);
                    test = _s.Compare(InstructionSemantics.BranchOperator(op), x, y);
                }
                return InstructionSemantics.NegatesTest(op) ? _s.Not(test) : test;
            }

            Val position = head.Locals[i];
            Val boundary = backward ? AddOne(position) : position;
            facts.Add(_s.Compare("bvule", boundary, a.Length));
            if (other != null) facts.Add(_s.Compare("bvule", boundary, other.Length));
            if (counter >= 0)
            {
                Val count = head.Locals[counter];
                facts.Add(_s.Compare("bvule", count, position));
                Val Hit(Val k) => _s.FromCond(_s.Not(Continue(k, k)));
                if (facts.Assuming)
                {
                    // The two zero seeds and the verified step determine
                    // the full count only when the cursor reaches Length.
                    Val total = CountMatches(head, f, new(a.Length, Hit));
                    facts.Add(_s.Or(_s.Compare("bvult", position, a.Length), _s.Compare("=", count, total)));
                }
                else if (facts.BeforeStep is { } before)
                {
                    // Check the actual IL against one prefix extension.
                    facts.Add(_s.Compare("=", position, AddOne(before[i])));
                    facts.Add(_s.Compare("=", count, _s.Binary("bvadd", before[counter], Hit(before[i]))));
                }
            }
            else if (paired)
            {
                // A witness in the suffix also supplies its mirrored
                // index as an instance of the prefix predicate.
                Val right = head.Locals[j];
                facts.Add(_s.Compare("=", right, Mirror(position)));
                facts.Add(_s.Compare("bvule", position, AddOne(right)));
                facts.Add(facts.All(zero, position, k => Continue(k, Mirror(k))));
            }
            else if (backward)
                facts.Add(facts.All(boundary, a.Length, k => Continue(k, k)));
            else
                facts.Add(facts.All(zero, position, k => Continue(k, k)));
            return _s.Resize(backward ? boundary : Minus(a.Length, position), 64, true);
        }
        return new(Generate, Applicable: Applicable);
    }

    // An array write immediately before a search can supply its stopping
    // index. Check that the stored value really stops the scan and that
    // the test held at every earlier index, including any skipped on entry.
    Dictionary<int, Loop>? SentinelScan(Frame f)
    {
        if (Bound != null || !f.LocalSlots.Any(s => s is { Type: "array", Elem: "Int32" }) ||
            f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0) ||
            Instructions(f, false) is not { } code) return null;
        int b = code.FindIndex(x => x.Target >= 0 && x.Target <= x.Pc);
        if (b < 0 || code[b].Code is not (>= Beq_s and <= Blt_un_s or >= Beq and <= Blt_un)) return null;
        int h = code.FindIndex(x => x.Pc == code[b].Target), t = h + 4;
        if (h < 5 || b - t is not (4 or 6) ||
            code[h - 1].Code is not (Br or Br_s) || code[h - 1].Target != code[t].Pc ||
            code[h - 2].Code != Stelem_i4 || !code[h - 4].LoadsLocal || !code[h - 5].LoadsLocal ||
            !code[t].LoadsLocal || code[t].Local != code[h - 5].Local ||
            !code[t + 1].LoadsLocal || code[t + 2].Code != Ldelem_i4 ||
            code.Any(x => x.Code.IsBranch() && x != code[b] && x != code[h - 1] &&
                (x.Target <= x.Pc || ControlFlow.EntersLoop(x.Target, code[h].Pc, code[t].Pc, code[b].End))))
            return null;
        int i = code[t + 1].Local, end = code[h - 4].Local, array = code[t].Local, arg = code[t + 3].Argument;
        if (i == end || f.LocalSlots[i] != ScalarSlot("Int32") || f.LocalSlots[end] != ScalarSlot("Int32") ||
            f.LocalSlots[array] is not { Type: "array", Elem: "Int32" } ||
            (uint)arg >= f.ArgSlots.Length || f.ArgSlots[arg] != ScalarSlot("Int32") ||
            !code[h].LoadsLocal || code[h].Local != i || IntLiteral(code[h + 1]) != 1 ||
            code[h + 2].Code is not (Add or Add_ovf) || !code[h + 3].StoresLocal || code[h + 3].Local != i ||
            b == t + 6 && (IntLiteral(code[t + 4]) == null || code[t + 5].Code is not (Add or Sub))) return null;

        Val Generate(LoopFacts facts)
        {
            var head = facts.Head;
            var items = head.Locals[array].Span!;
            Val limit = head.Locals[end], cursor = head.Locals[i], threshold = head.Args[arg];
            if (b == t + 6)
                threshold = _s.Binary(code[t + 5].Code == Add ? "bvadd" : "bvsub", threshold,
                    Smt.Const(unchecked((uint)IntLiteral(code[t + 4])!.Value), 32));
            Cond Test(Val k)
            {
                int op = (int)code[b].Code;
                var test = _s.Compare(BlockRules.BranchTest(op), facts.At(head, items, k), threshold);
                return InstructionSemantics.NegatesTest(op) ? _s.Not(test) : test;
            }
            facts.Add(_s.Compare("bvult", limit, items.Length));
            facts.Add(_s.Compare("bvule", cursor, limit));
            facts.Add(_s.Not(Test(limit)));
            facts.Add(facts.All(ZeroIndex, cursor, Test));
            return _s.Resize(_s.Binary("bvsub", limit, cursor), 64, true);
        }
        var loop = new Loop(code[h].Pc, code[h - 1], code[t].Pc, code[b].End, -1);
        loop.Body.AddRange(code.GetRange(h, t - h));
        loop.Modified.Add((false, i));
        return new() { [loop.Cut] = InferReadOnly(loop, new(Generate,
            Applicable: st => WholeArray(st.Locals[array]) != null, ReadOnly: true)) };
    }
}
