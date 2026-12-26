using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    sealed record ListFoldLoop(int Cursor, int Tail, int Total, int Start, int Store, int Exit, bool ReadsHead, int[] Temps, bool Assumes, bool AddProjection, bool CallsFunction, bool RowSum = false);

    // fsc can inline List.fold. Match the initial tail read as well as the
    // back edge so an unrelated or stale tail cannot determine the length.
    Dictionary<int, ListFoldLoop>? ListFoldLoops(Frame f, List<Instruction> code)
    {
        Dictionary<int, ListFoldLoop>? loops = null;
        bool Getter(Instruction x, string name)
        {
            if (x.Code != ILOpCode.Call) return false;
            var c = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand));
            return c.ReferencedAssembly == "FSharp.Core" && c.HasThis && c.Sig.ParameterTypes.Length == 0
                && Short(c.Key) == ListType + "::get_" + name;
        }
        for (int k = 0; k < code.Count; k++)
        {
            var back = code[k];
            bool top = back.Code is ILOpCode.Br or ILOpCode.Br_s;
            if ((!top && back.Code is not (ILOpCode.Brtrue or ILOpCode.Brtrue_s)) || back.Target >= back.Pc) continue;
            int first = code.FindIndex(x => x.Pc == back.Target);
            int entry = first - (top ? 3 : 4);
            if (entry < 0 || k - entry < (top ? 13 : 12)) continue;
            var loop = code.GetRange(entry, k - entry);
            // Both shapes start by assigning tail <- cursor.TailOrNull.
            // fsc tests tail either at the top (brfalse exit, ... nop, br test)
            // or at the bottom (br test, ... ldloc tail, brtrue update).
            if (!loop[0].LoadsLocal || !Getter(loop[1], "TailOrNull") || !loop[2].StoresLocal
                || !loop[^7].StoresLocal) continue;
            if (top)
            {
                if (loop[4].Code is not (ILOpCode.Brfalse or ILOpCode.Brfalse_s)
                    || loop[4].Target != back.End || loop[^1].Code != ILOpCode.Nop) continue;
            }
            else if (loop[3].Code is not (ILOpCode.Br or ILOpCode.Br_s) || loop[3].Target != loop[^1].Pc) continue;
            var test = top ? loop[3] : loop[^1];
            int cursor = loop[0].Local, tail = loop[2].Local, total = loop[^7].Local;
            Slot slot = f.LocalSlots[total];
            if (cursor == tail || f.LocalSlots[cursor].Kind != 'l' || f.LocalSlots[cursor] != f.LocalSlots[tail]
                || f.LocalRegion[cursor] >= 0 || f.LocalRegion[tail] >= 0 || f.LocalRegion[total] >= 0
                || !ScalarAccumulator(slot) && AccumulatorLayout(slot) == null
                || !loop[^6].LoadsLocal || loop[^6].Local != tail || !loop[^5].StoresLocal || loop[^5].Local != cursor
                || !loop[^4].LoadsLocal || loop[^4].Local != cursor || !Getter(loop[^3], "TailOrNull")
                || !loop[^2].StoresLocal || loop[^2].Local != tail || !test.LoadsLocal || test.Local != tail)
                continue;

            // The head can disappear entirely when counting. Otherwise
            // supply its value on the stack before evaluating the update.
            int start = top ? 5 : 4;
            bool head = loop[start].LoadsLocal && loop[start].Local == cursor && Getter(loop[start + 1], "HeadOrDefault");
            if (head) start += 2;
            if (start >= loop.Count - 7) continue;
            var body = loop.GetRange(start, loop.Count - 7 - start);
            // Optimized List.sumBy (fun row -> int64 row.Length). The
            // row temporary must not escape this exact checked addition.
            if (!top && head && slot is { Bits: 64, Signed: true, Number: NumberKind.Bits } &&
                body is [{ StoresLocal: true } storeRow, { LoadsLocal: true } acc,
                    { LoadsLocal: true } readRow, { Code: ILOpCode.Callvirt } length,
                    { Code: ILOpCode.Conv_i8 }, { Code: ILOpCode.Add_ovf }] &&
                acc.Local == total && storeRow.Local == readRow.Local &&
                f.LocalSlots[storeRow.Local].Kind == 'l' && f.LocalRegion[storeRow.Local] < 0 &&
                !code.Any(x => x.Local == storeRow.Local && x.Pc != storeRow.Pc && x.Pc != readRow.Pc) &&
                world.Resolve(f.Method.M, MetadataTokens.EntityHandle(length.Operand)) is { } getter &&
                getter.HasThis && FSharpMember(getter) && getter.Key == ListType + "::get_Length()Int32")
            {
                (loops ??= new())[loop[0].Pc] = new(cursor, tail, total, storeRow.Pc, loop[^7].Pc, back.End,
                    true, [], false, false, false, RowSum: true);
                continue;
            }
            var temps = new List<int>();
            bool allowed = true, assumes = false;
            for (int j = 0; j < body.Count; j++)
            {
                var x = body[j];
                if (x.Local == cursor || x.Local == tail) allowed = false;
                if (x.StoresLocal)
                {
                    int t = x.Local;
                    if (t == total || !ArrayTemporary(f, code, body, j)) allowed = false;
                    temps.Add(t);
                }
                else if (slot.Number == NumberKind.Decimal && DecimalProjection(f.Method.M, x)) continue;
                else if (!ReadsTemporary(body, j, temps) && !FoldLoopExpression(f.Method.M, x, slot, loop[^7].Pc, ref assumes))
                    allowed = false;
            }
            if (!allowed) continue;
            // Only the head is passed to the projection. The accumulator
            // appears exactly once, as the left operand of decimal addition.
            bool add = head && slot.Number == NumberKind.Decimal && body.Count is 4 or 5
                && body[0].StoresLocal && body[1].LoadsLocal && body[1].Local == total
                && body[2].LoadsLocal && body[2].Local == body[0].Local
                && (body.Count == 4 || body[3].Code == ILOpCode.Call && DecimalProjection(f.Method.M, body[3]))
                && body[^1].Code == ILOpCode.Call
                && world.Resolve(f.Method.M, MetadataTokens.EntityHandle(body[^1].Operand)) is { } op
                && DecimalExpression(op, ILOpCode.Call) && MethodName(op.Key) == "op_Addition";
            if (top && !add) continue;
            (loops ??= new())[loop[0].Pc] = new(cursor, tail, total, body[0].Pc, loop[^7].Pc, back.End, head, temps.ToArray(), assumes, add,
                body.Any(x => CallbackCall(f.Method.M, x) == CallbackEffect.CallsFunction));
        }
        return loops;
    }

    // A named projection can pattern match on a union. Inspect the whole
    // helper so a store or an assumption cannot disappear in a reduction.
    bool DecimalProjection(Module m, Instruction x)
    {
        if (x.Code is ILOpCode.Isinst or ILOpCode.Castclass)
            return FSharpUnion(m.TypeName(MetadataTokens.EntityHandle(x.Operand))) != null;
        if (x.Code != ILOpCode.Call || world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)) is not
            { HasThis: false, Def: { } fn, Sig.ReturnType: "System.Decimal", Sig.ParameterTypes: [var input] }
            || FSharpUnion(input) != input || WritesMemory(fn)) return false;
        int at = fn.M.R.GetMethodDefinition(fn.H).RelativeVirtualAddress;
        return at != 0 && Instructions(new Frame { Method = fn, Il = fn.M.Pe.GetMethodBody(at).GetILReader() }, annotated: false)
            is { } code && code.All(i => i.Code is ILOpCode.Ret or ILOpCode.Isinst or ILOpCode.Castclass
                || i.StoresLocal || SumExpression(fn.M, i));
    }

    void RunListFold(ListFoldLoop loop, Frame f, State st, Action<State> add)
    {
        Val source = st.Locals[loop.Cursor];
        NumericGuard(st, _s.Not(Smt.NullOf(source)), "calls Microsoft.FSharp.Collections.ListModule::Fold on null", f, st.Pc);
        if (st.Path.K == false) return;
        if (loop.Assumes) throw new Unsupported("fold requires a read-only accumulator function");
        ListV items = source.List ?? throw new Unsupported("fold on an unknown F# list");
        Slot slot = f.LocalSlots[loop.Total];
        if (loop.RowSum)
        {
            // With zero seed even Int32.MaxValue rows of that length
            // cannot overflow Int64. Keep the ordinary loop for other seeds.
            RequireExactWitness("a row length sum");
            var valid = Quantify(ZeroIndex, items.Length, st, f, false, false,
                (i, _) => _s.Not(Smt.NullOf(items.At(i))));
            NumericGuard(st, valid, "reads a null row while summing lengths", f, st.Pc, "System.NullReferenceException");
            if (st.Path.K == false) return;
            st.Locals[loop.Total] = items.RowTotal!;
        }
        else st.Locals[loop.Total] = FoldItems(st, items, slot, st.Locals[loop.Total], (acc, value, path) =>
        {
            var body = st.Fork(loop.Start, path);
            body.Stack.Clear();
            if (loop.ReadsHead) body.Stack.Add(value);
            body.Locals[loop.Total] = acc;
            return ReductionStep(f, st, body, loop.Store, slot, acc);
        }, f, loop.AddProjection);
        foreach (int t in loop.Temps)
            if (f.LocalRegion[t] < 0)
                st.Locals[t] = _indices.Count != 0 ? new Val("unsupported: temporary after a nested list fold", -1, null)
                    : f.LocalSlots[t].Kind == 'r' ? DeadTemporary() : FoldValue(f.LocalSlots[t]);
        st.Locals[loop.Cursor] = ListValue(new(ZeroIndex, items.At));
        st.Locals[loop.Tail] = NullLiteral;
        st.Pc = loop.Exit;
        add(st);
    }

    string? _nestedDecimalScan;
    static readonly string NestedFoldLimit = $"nested decimal fold needs a safe amount bound or a proven length of at most {ExactItems}";

    string ScanInstances(string q, HashSet<string>? path = null) =>
        string.Concat(_s.Quantifiers.Where(x => path == null || path.Contains(x.Name)).Select(x => x.Exists
            ? $"(assert (=> (not {x.Name}) (not (each_{x.Q} {q}))))\n"
            : $"(assert (=> {x.Name} (each_{x.Q} {q})))\n"));

    Val NestedDecimalFold(State st, Frame f, ListV items, Val seed, Func<Val, Val, Cond, Val> step, bool addProjection)
    {
        Val n = items.Length;
        // Instantiate earlier bounds at the same person's index. The outer
        // path belongs only in pruning queries, never in the predicate body.
        string q = _indices.Peek();
        if (n.K > ExactItems) throw new Unsupported(NestedFoldLimit);
        if (n.K != null) return ReduceInOrder(st, n, seed, step);
        _nestedDecimalScan ??= q;
        string hints = ScanInstances(q);
        bool Absent(Cond path) => Answer(_s.And(_forAllOuterPath, path), 500, hints) == "unsat";
        if (!Absent(_s.And(st.Path, _s.Compare("bvult", Smt.Const(ExactItems, 32), n))))
        {
            if (addProjection && items is { Amounts: not null, Keep: null } && seed.Smt == "0"
                && _quiet == 0 && TryDecimalSum(st, items, _s.Fresh($"fa{_forAlls++}", 32), seed, step, Absent) is { } sum)
                return sum;
            if (addProjection && seed.Smt == "0" && _quiet == 0 &&
                items is { Keep: null, MappedFrom: { Amounts: not null, Keep: null } original })
            {
                // A timeout here falls back to a much larger quantified
                // query. Leave room for concurrent proofs on busy runners.
                bool NoDecrease(Cond path) => Answer(_s.And(_forAllOuterPath, path), 15000, hints) == "unsat";
                if (MappedDecimalSum(st, original, items, seed, step, NoDecrease) is { } mapped) return mapped;
                _mappedProbes.Add(original.Amounts.Field);
                // A single transformed item is enough to disprove many
                // updates. Never extrapolate a successful singleton check.
                NumericGuard(st, _s.Compare("bvule", n, OneIndex), NestedFoldLimit, f, st.Pc);
                Cond present = _s.NonZero(n);
                return _s.Ite(present, step(seed, ZeroIndex, _s.And(st.Path, present)), seed);
            }
            // Look for a real failure in a pair of values. A longer list
            // stops the scan and leaves the proof open, even if the shorter
            // executions all succeed.
            NumericGuard(st, _s.Compare("bvule", n, Smt.Const(2, 32)), NestedFoldLimit, f, st.Pc);
        }
        return ReduceInOrder(st, n, seed, step, Absent);
    }

    int _mappedTotals;
    readonly HashSet<string> _mappedProbes = new();

    // Specialize the input functions themselves so the solver can simplify
    // rounding inside nested quantifiers. Only SAT from this restricted
    // search is meaningful. Keep lengths and union cases symbolic.
    string UnitMapInputs(string defs)
    {
        const string domain = "((_ BitVec 32) (_ BitVec 32))";
        const string args = "((p (_ BitVec 32)) (i (_ BitVec 32)))";
        foreach (string field in _mappedProbes)
            defs = defs.Replace($"(declare-fun {field}_coefficient {domain} Int)",
                                $"(define-fun {field}_coefficient {args} Int 1)")
                       .Replace($"(declare-fun {field}_scale {domain} (_ BitVec 5))",
                                $"(define-fun {field}_scale {args} (_ BitVec 5) (_ bv0 5))");
        return defs;
    }

    // Induct over corresponding prefixes. If each updated projection is at
    // least the old amount, monotone decimal rounding preserves the order
    // of the two running sums. Both sides must also be safe at every step.
    Val? MappedDecimalSum(State st, ListV original, ListV mapped, Val zero,
        Func<Val, Val, Cond, Val> step, Func<Cond, bool> absent)
    {
        Val i = _s.Fresh($"fa{_forAlls++}", 32);
        Cond active = _s.And(st.Path, _s.Compare("bvult", i, mapped.Length));
        Val Amount(Val index)
        {
            Val item = original.At(index);
            return item.Row?.Fields ?? item;
        }
        Val prior = Amount(i);
        int start = _obligations.Count;
        Val updated = step(zero, i, active);
        Cond valid = _s.Name($"(and (>= {updated} {prior}) (<= (abs {updated}) {SumCap}))");
        for (int k = start; k < _obligations.Count; k++)
        {
            var check = _obligations[k];
            valid = _s.And(valid, _s.Or(_s.Not(check.Path), check.Prop));
        }
        _obligations.RemoveRange(start, _obligations.Count - start);
        if (!absent(_s.And(active, _s.Not(valid)))) return null;
        Val? baseline = TryDecimalSum(st, original, i, zero, (_, index, _) => Amount(index), absent);
        if (baseline == null) return null;
        // Every owner may see a different increase. Its exact size is
        // unknown, so models relying on it cannot refute another claim.
        string delta = $"map_delta{_mappedTotals++}";
        _s.Defs.Append($"(declare-fun {delta} ((_ BitVec 32)) Int)\n");
        _foldNames.Add(delta);
        return _s.DecimalValue($"(+ {baseline} (abs ({delta} {_indices.Peek()})))");
    }

    Val? DecimalListFold(State st, Frame loop, ListV items, Slot slot, Val seed,
        Func<Val, Val, Cond, Val> step, bool addProjection)
    {
        var source = items.ConsTail ?? items;
        Val i = _s.Fresh($"fa{_forAlls++}", 32);
        string hints = ScanInstances(i.Smt);
        bool Absent(Cond path) => Answer(path, 500, hints) == "unsat";
        Val Project(Val acc, Val index, Cond path) => step(acc, source.At(index), path);
        if (addProjection && TryDecimalSum(st, source, i, seed, Project, Absent) is { } total)
        {
            if (items.ConsTail == null) return total;
            Val head = step(seed, items.At(ZeroIndex), st.Path);
            if (!Absent(_s.And(st.Path, _s.Name($"(or (< {head} 0) (> {head} {SumCap}))"))))
                throw new Unsupported("decimal prepend needs a safe nonnegative amount");
            // Both folds visit the same suffix. Decimal addition is monotone
            // in the running total, even when rounded. Do not reassociate it
            // into head + sum(tail). Cons has already checked the new length.
            Val updated = FoldValue(slot);
            st.Path = _s.And(st.Path, _s.Name($"(>= {updated} {total})"));
            return updated;
        }
        if (items.Amounts == null) return null;
        // A different projection or an unsafe amount may fail immediately.
        // A successful probe leaves longer executions inconclusive.
        Val item = items.At(i);
        Val payload = item.Row?.Fields ?? item;
        Cond active = _s.And(st.Path, _s.Compare("bvult", i, items.Length));
        bool safePayload = Absent(_s.And(active, _s.Name($"(> (abs {payload}) {SumCap})")));
        NumericGuard(st, _s.Compare("bvule", items.Length, safePayload ? OneIndex : Smt.Const(2, 32)),
            DecimalFoldLimit, loop, st.Pc);
        return ReduceInOrder(st, items.Length, seed, Project, Absent);
    }

    const string DecimalFoldLimit = "decimal list fold invariant inconclusive";

    // Induction over a prefix of length k. Its magnitude is at most k*C,
    // initially zero. Adding a value in [-C,C] stays within (k+1)*C,
    // including rounding: the endpoints are representable whole numbers
    // at every possible length. C is in units of 10^-28.
    static readonly System.Numerics.BigInteger SumCap = MaxCoefficient / int.MaxValue * Unit;

    Val? TryDecimalSum(State st, ListV items, Val i, Val zero,
        Func<Val, Val, Cond, Val> step, Func<Cond, bool> absent)
    {
        var cap = SumCap;
        Cond active = _s.And(st.Path, _s.Compare("bvult", i, items.Length));
        Val item = items.At(i);
        Val amount = item.Row is { Union: not null } row ? row.Fields : item;
        if (amount.Number != NumberKind.Decimal) return null;
        int before = _obligations.Count;
        Val projected = step(zero, i, active);
        Cond valid = _s.Name($"(and (= {projected} {amount}) (<= (abs {amount}) {cap}))");
        for (int k = before; k < _obligations.Count; k++)
        {
            var check = _obligations[k];
            valid = _s.And(valid, _s.Or(_s.Not(check.Path), check.Prop));
        }
        _obligations.RemoveRange(before, _obligations.Count - before);
        if (!absent(_s.And(active, _s.Not(valid)))) return null;

        // Tighten each side independently, retaining the safe endpoint if
        // a candidate fails or the solver cannot establish it.
        var lower = -cap;
        var upper = cap;
        foreach (var candidate in _sumCandidates.Take(8))
        {
            if (candidate >= cap) break;
            if (lower == -cap && absent(_s.And(active, _s.Name($"(< {amount} (- {candidate}))")))) lower = -candidate;
            if (upper == cap && absent(_s.And(active, _s.Name($"(> {amount} {candidate})")))) upper = candidate;
            if (lower != -cap && upper != cap) break;
        }
        // The ordered sum is deterministic for this immutable list, even
        // when addition rounds. Keep distinct owners and fields independent.
        // A countermodel using this abstraction is inconclusive.
        string total;
        if (items.Amounts is { } amounts)
        {
            if (_decimalSums.Add(amounts.Field)) _foldNames.Add(amounts.Total);
            total = $"({amounts.Total} {amounts.Owner})";
        }
        else total = FoldValue(ScalarSlot("Decimal")).Smt;
        string n = $"(bv2int {items.Length})";
        string lo = $"(- (* {n} {-lower}))", hi = $"(* {n} {upper})";
        string within = $"(and (<= {lo} {total}) (<= {total} {hi}))";
        if (_indices.Count != 0) return _s.DecimalValue($"(ite {within} {total} {lo})");
        st.Path = _s.And(st.Path, _s.Name(within));
        return _s.DecimalValue(total);
    }

    readonly HashSet<string> _decimalSums = new();

    // An arbitrary total may be unreachable. For a counterexample only,
    // specialize every summarized field to a singleton with a whole amount.
    // Its exact sum is its coefficient in units of 10^-28.
    string SingletonSums() => string.Concat(_decimalSums.Select(field =>
    {
        string coefficient = $"({field}_coefficient p (_ bv0 32))";
        return $"(assert (forall ((p (_ BitVec 32))) (and (= ({field}_len p) (_ bv1 31)) " +
            $"(= ({field}_scale p (_ bv0 32)) (_ bv0 5)) (<= (abs {coefficient}) {MaxCoefficient}) " +
            $"(= ({field}_sum p) (* {coefficient} {Unit})))))\n";
    }));
}
