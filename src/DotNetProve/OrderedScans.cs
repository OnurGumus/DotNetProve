using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // Use the relation from a branch to propose facts about a prefix,
    // a selected element, or the edges of a shrinking interval. ProveLoop
    // executes the original arithmetic, tests, returns and stores.
    sealed record ElementOrder(int Array, string Op, bool Reversed, bool Negated, int Selected = -1,
        int Threshold = -1, (string Op, int Value)? Bits = null, bool CompareIndex = false);

    Inference? OrderInference(Frame f, Loop loop, List<Instruction> code, int t, int b)
    {
        if (f.LocalSlots.Any(s => s != ScalarSlot("Int32")) ||
            code[b].Code is not (Blt or Blt_s)) return null;
        int low = code[t].Local;
        bool window = b - t == 6 && code[t + 4].Code == Ldc_i4_1 && code[t + 5].Code is Sub or Sub_ovf;
        bool prefix = (b - t == 4 || window) && code[t + 1].Argument >= 0 &&
            code[t + 2].Code == Ldlen && code[t + 3].Code == Conv_i4;
        if (!prefix && (b - t != 2 || !code[t + 1].LoadsLocal)) return null;
        int high = prefix ? -1 : code[t + 1].Local;
        if (low == high || !prefix && !loop.Modified.Contains((false, high))) return null;
        int lengthArray = prefix ? code[t + 1].Argument : -1;
        var order = ElementComparison(loop.Body, low, high);
        if (order == null || (uint)order.Array >= f.ArgSlots.Length ||
            f.ArgSlots[order.Array].Elem != "Int32" || high < 0 && lengthArray != order.Array) return null;

        // Either adjacent comparison can skip the early return.
        // Their disjunction is only a candidate for completed windows.
        var following = window ? ElementComparison(loop.Body, low, high, leftOffset: 0) : null;
        if (window && (following == null || following.Array != order.Array ||
            order.Selected >= 0 || following.Selected >= 0)) return null;
        if (order.CompareIndex && _prefixPredicates.Count == 0) return null;

        // A caller's quantified predicate is a hint to try a partition.
        // Its truth and its relation to the comparison are never assumed.
        if (order.Threshold >= 0 && ((uint)order.Threshold >= f.ArgSlots.Length ||
            f.ArgSlots[order.Threshold] != ScalarSlot("Int32") || _prefixPredicates.Count == 0)) return null;

        bool Applicable(State st) =>
            ProofRules.LoopContext(st.Stack.Count, _quiet, _constructing, _indices.Count, !_cctorOf.IsNil) &&
            st.Locals[low].K == (high < 0 ? 1UL : 0UL) &&
            st.Args[order.Array] is { Span: { ElemBytes: 4, Length.K: null } } a &&
            WholeArray(a) != null && Smt.NullOf(a).K == false &&
            !BoundedScan(st, a.Span.Length);

        return new(facts => OrderFacts(order, following, low, high, facts), Applicable: Applicable);
    }

    // UpTo and Assume constrain the path while the length stays symbolic.
    // Prefer exact execution when the length fits the interpreter's visit
    // limit, including the final test. This probe never narrows the path.
    bool BoundedScan(State st, Val length) =>
        st.Path.K != true &&
        Answer(_s.And(st.Path, _s.Compare("bvuge", length, Smt.Const(Limit, 32))), limitMs: 150) == "unsat";

    static ElementOrder? ElementComparison(List<Instruction> body, int low, int high, int leftOffset = -1)
    {
        // Read the two indices backwards from a comparison. Normalize the
        // relation to (left element, right element), regardless of load order.
        (int Array, int Slot, int Offset)? Read(ref int p)
        {
            if (p < 3 || body[--p].Code != Ldelem_i4) return null;
            int offset = 0;
            if (p >= 4 && body[p - 2].Code == Ldc_i4_1 &&
                body[p - 1].Code is Add or Add_ovf or Sub or Sub_ovf)
            {
                offset = body[p - 1].Code is Add or Add_ovf ? 1 : -1;
                p -= 2;
            }
            if (!body[--p].LoadsLocal) return null;
            int slot = body[p].Local;
            return (body[--p].Argument, slot, offset);
        }

        for (int i = 0; i < body.Count; i++)
        {
            var branch = body[i];
            bool truth = ExecutionRules.TruthBranch((int)branch.Code);
            if (!truth && branch.Code is not (>= Beq_s and <= Blt_un_s or >= Beq and <= Blt_un)) continue;
            // brtrue takes the branch on nonzero, brfalse on zero.
            bool invert = truth != InstructionSemantics.NegatesTest((int)branch.Code);
            string op = truth ? "=" : InstructionSemantics.BranchOperator((int)branch.Code);
            var fallthrough = body.Skip(i + 1).TakeWhile(j => j.Pc < branch.Target);
            if (high >= 0 && fallthrough.Any(j => j.StoresLocal && j.Local == low)) invert = !invert;
            int p = i;
            // A bitwise operation combines two adjacent reads before a
            // zero test or a comparison with a literal. Recover the branch
            // that skips the early return, including its signedness.
            (string Op, int Value)? bits = null;
            int? literal = truth ? 0 : p > 0 ? IntLiteral(body[p - 1]) : null;
            if (literal is int value)
            {
                if (!truth) p--;
                if (high >= 0 || p == 0 || body[p - 1].Code is not (And or Or or Xor)) continue;
                bits = (InstructionSemantics.BinaryOperator((int)body[--p].Code), value);
            }
            if (high >= 0 && p > 0 && body[p - 1].Argument is >= 0 and var arg)
            {
                p--;
                if (Read(ref p) is { Array: >= 0 } element)
                    return new(element.Array, op, false, invert, Threshold: arg);
                continue;
            }
            if (high >= 0 && p > 0 && body[p - 1].LoadsLocal)
            {
                int index = body[--p].Local;
                if (Read(ref p) is { Array: >= 0, Offset: 0 } item && item.Slot == index)
                    return new(item.Array, op, false, invert, CompareIndex: true);
                continue;
            }
            if (Read(ref p) is not { } y) continue;
            if (high >= 0 && p > 0 && body[p - 1].Argument is >= 0 and var key)
                return new(y.Array, op, true, invert, Threshold: key);
            if (Read(ref p) is not { } x || x.Array != y.Array || x.Array < 0) continue;
            if (x.Slot != y.Slot)
            {
                // Compare each element to an earlier selection. The branch
                // bypassing the update defines when the existing index wins.
                int selected = x.Slot == low ? y.Slot : x.Slot;
                if (bits != null || high >= 0 || x.Offset != 0 || y.Offset != 0 || op == "=" ||
                    x.Slot != low && y.Slot != low ||
                    !fallthrough.Any(j => j.StoresLocal && j.Local == selected)) continue;
                return new(x.Array, op, x.Slot == selected, invert, selected);
            }
            if (Math.Abs(x.Offset - y.Offset) != 1) continue;
            if (high < 0 && (x.Slot != low || Math.Min(x.Offset, y.Offset) != leftOffset ||
                !fallthrough.Any(j => j.Code == Ret))) continue;
            return new(x.Array, op, x.Offset > y.Offset, invert, Bits: bits);
        }
        return null;
    }

    readonly HashSet<string> _inferredOrderState = new();

    Val OrderFacts(ElementOrder order, ElementOrder? following, int low, int high, LoopFacts facts)
    {
        var head = facts.Head;
        var a = head.Args[order.Array].Span!;
        Val lo = head.Locals[low], one = Smt.Const(1, 32);
        Val Minus(Val x, Val y) => _s.Binary("bvsub", x, y);
        Cond Compare(ElementOrder comparison, Val x, Val y)
        {
            if (comparison.Reversed) (x, y) = (y, x);
            if (comparison.Bits is { } bits)
            {
                x = _s.Binary(bits.Op, x, y);
                y = Smt.Const(unchecked((uint)bits.Value), 32);
            }
            Cond test = _s.Compare(comparison.Op, x, y);
            return comparison.Negated ? _s.Not(test) : test;
        }
        Cond Pair(Val i, Val j) => Compare(order, facts.At(head, a, i), facts.At(head, a, j));
        if (order.Threshold >= 0 || order.CompareIndex)
        {
            Val end = head.Locals[high];
            facts.Partition(lo, end, a.Length, i => Compare(order, facts.At(head, a, i),
                order.CompareIndex ? i : head.Args[order.Threshold]));
            return _s.Resize(Minus(end, lo), 64, true);
        }
        if (order.Selected >= 0)
        {
            Val best = head.Locals[order.Selected];
            facts.Add(_s.Compare("bvule", lo, a.Length));
            facts.Add(_s.Compare("bvult", best, lo));
            // Preserve tie direction. Earlier elements lost to the selection,
            // later elements failed to replace it. The winner can be itself.
            facts.Add(facts.All(Smt.Const(0, 32), lo, k =>
                _s.Or(_s.Compare("=", k, best), _s.Or(
                    _s.And(_s.Compare("bvult", k, best), _s.Not(Pair(best, k))),
                    _s.And(_s.Compare("bvugt", k, best), Pair(k, best))))));
            return _s.Resize(Minus(a.Length, lo), 64, true);
        }
        if (high < 0)
        {
            facts.Add(_s.Compare("bvsge", lo, one));
            facts.Add(_s.Or(_s.Compare("=", lo, one), _s.Compare(following == null ? "bvsle" : "bvslt", lo, a.Length)));
            facts.Add(facts.All(one, lo, k =>
            {
                var left = Pair(Minus(k, one), k);
                if (following == null) return left;
                return _s.Or(left, Compare(following, facts.At(head, a, k), facts.At(head, a, _s.Binary("bvadd", k, one))));
            }));
            return _s.Resize(Minus(a.Length, lo), 64, true);
        }
        Val hi = head.Locals[high], next = _s.Binary("bvadd", hi, one);
        facts.Add(_s.Compare("bvule", lo, hi));
        facts.Add(_s.Compare("bvult", hi, a.Length));
        facts.Add(_s.Or(_s.Not(_s.NonZero(lo)), Pair(Minus(lo, one), lo)));
        facts.Add(_s.Or(_s.Compare("=", next, a.Length), _s.Not(Pair(hi, next))));
        return _s.Resize(Minus(hi, lo), 64, true);
    }
}
