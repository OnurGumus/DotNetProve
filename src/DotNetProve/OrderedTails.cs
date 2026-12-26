using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A forward search with two thresholds can summarize the best
    // endpoints of singletons and ordered pairs. The same argument works
    // in either direction. Derive candidates only, then run the real IL.
    Inference? OrderedTails(Frame f, Loop loop, List<Instruction> code, int t, int b)
    {
        if (b != t + 4 || code[t + 1].Argument < 0 || code[t + 2].Code != Ldlen ||
            code[t + 3].Code != Conv_i4 || !CountedLoop(f, code, code.IndexOf(loop.Measure), code[b], out int down) ||
            down >= 0 || loop.Body is not [var input, { LoadsLocal: true } cursor, { Code: Ldelem_i4 }, ..] ||
            input.Argument != code[t + 1].Argument || f.ArgSlots[input.Argument].Elem != "Int32" ||
            cursor.Local != code[t].Local) return null;
        return TailThresholds(loop, input, cursor);
    }

    Inference? TailThresholds(Loop loop, Instruction input, Instruction cursor)
    {

        // The compiler can keep the current element in a local or
        // load it again for each comparison and assignment.
        var body = loop.Body;
        int p = 0, item = -1;
        if (body[3].StoresLocal)
        {
            item = body[3].Local;
            p = 4;
        }
        bool ReadItem()
        {
            if (item >= 0) return p < body.Count && body[p].LoadsLocal && body[p++].Local == item;
            if (p + 2 >= body.Count || body[p].Argument != input.Argument || !body[p + 1].LoadsLocal ||
                body[p + 1].Local != cursor.Local || body[p + 2].Code != Ldelem_i4) return false;
            p += 3;
            return true;
        }
        (int Slot, bool Up)? Threshold()
        {
            if (!ReadItem() || p + 1 >= body.Count || !body[p].LoadsLocal) return null;
            int slot = body[p++].Local;
            bool? up = body[p++].Code switch
            {
                Bgt or Bgt_s or Bge or Bge_s => true,
                Blt or Blt_s or Ble or Ble_s => false,
                _ => null
            };
            if (up == null || !ReadItem() || p + 1 >= body.Count ||
                !body[p].StoresLocal || body[p].Local != slot || body[p + 1].Code is not (Br or Br_s)) return null;
            p += 2;
            return (slot, up.Value);
        }
        if (Threshold() is not (int single, bool up) || Threshold() is not (int pair, bool same) ||
            up != same || p + 6 != body.Count ||
            (loop.GuardSlot < 0 ? body[p + 1].Code != Ret :
                !body[p + 1].StoresLocal || body[p + 1].Local != loop.GuardSlot) ||
            loop.Modified.Count != (item >= 0 ? 4 : 3) + (loop.GuardSlot >= 0 ? 1 : 0)) return null;

        bool Applicable(State st) => WholeArray(st.Args[input.Argument]) != null &&
            Smt.NullOf(st.Args[input.Argument]).K == false && st.Locals[cursor.Local].K == 0;

        (Val Single, Val First, Val Last)? prior = null;
        Val Generate(LoopFacts facts)
        {
            var head = facts.Head;
            var source = head.Args[input.Argument].Span!;
            Val end = head.Locals[cursor.Local], first = head.Locals[single], second = head.Locals[pair];
            Val remaining = CounterFacts(facts, end, source.Length, -1);
            var order = new ScoreOrder(_s, Minimum: up);
            Val empty = Smt.Const(up ? int.MaxValue : 0x80000000u, 32);
            Val At(Val k) => facts.At(head, source, k);
            Cond Before(Val i, Val j) => _s.Compare("bvult", i, j);
            Cond Extends(Val i, Val j) => _s.Compare(up ? "bvslt" : "bvsgt", At(i), At(j));
            Cond Single(Val i) => _s.And(Before(i, end), _s.Compare("=", At(i), first));
            Cond Pair(Val i, Val j) => _s.And(Before(i, j), _s.And(Before(j, end),
                _s.And(Extends(i, j), _s.Compare("=", At(j), second))));

            // Each non-sentinel endpoint must have real positions. A new
            // singleton cannot replace the earlier partner of a saved pair.
            Cond hasSingle = _s.Compare("=", first, empty), hasPair = _s.Compare("=", second, empty);
            if (facts.Assuming)
            {
                Val Position()
                {
                    var p = _s.Fresh($"tailIndex{_tailIndices++}", 32);
                    _inferredOrderState.Add(p.Smt);
                    return p;
                }
                Val at = Position(), a = Position(), j = Position();
                prior = (at, a, j);
                _pairIndices.Add((j.Smt, a.Smt));
                _pairIndices.Add((j.Smt, end.Smt));
                hasSingle = _s.Or(hasSingle, Single(at));
                hasPair = _s.Or(hasPair, Pair(a, j));
            }
            else if (prior is { } old)
            {
                Val last = _s.Binary("bvsub", end, OneIndex);
                hasSingle = _s.Or(hasSingle, _s.Or(Single(old.Single), Single(last)));
                hasPair = _s.Or(hasPair, _s.Or(Pair(old.First, old.Last), Pair(old.Single, last)));
            }
            facts.Add(hasSingle);
            facts.Add(hasPair);

            // Every middle position with an earlier partner is covered
            // by the pair threshold. It cannot already have a successor,
            // since that iteration would have returned.
            facts.Add(facts.All(ZeroIndex, end, j => order.Covers(first, At(j))));
            facts.Add(facts.All(ZeroIndex, end, j =>
            {
                Cond partner = facts.Any(ZeroIndex, j, i => Extends(i, j));
                Cond successor = facts.Any(_s.Binary("bvadd", j, OneIndex), end, k => Extends(j, k));
                return _s.Or(_s.Not(partner), _s.And(order.Covers(second, At(j)), _s.Not(successor)));
            }));
            return remaining;
        }
        return new(Generate, Applicable: Applicable, ReadOnly: true);
    }

    int _tailIndices;
}
