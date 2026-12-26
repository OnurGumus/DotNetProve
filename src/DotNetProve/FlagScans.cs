using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A constant translation maps a key to a slot, or a slot back to a
    // key. The real load, arithmetic and store still run under Step.
    static int? SlotOffset(List<Instruction> body, int start, int length)
    {
        if (length == 0) return 0;
        if (length != 2 || IntLiteral(body[start]) is not int n) return null;
        return body[start + 1].Code switch
        {
            Add or Add_ovf => n,
            Sub or Sub_ovf when n != int.MinValue => -n,
            _ => null
        };
    }

    // seen[input[i] + offset] = true. An occurrence query in the caller
    // supplies the key to track. Repeated hits leave its flag set.
    Inference? PresenceScan(Frame f, int i, List<Instruction> body, List<Instruction> test)
    {
        if (_fullCounts.Count == 0 || body is not [{ LoadsLocal: true } dest, var input,
                { LoadsLocal: true } cursor, { Code: Ldelem_i4 }, .., { Code: Ldc_i4_1 }, { Code: Stelem_i1 }] ||
            cursor.Local != i || input.Argument < 0 || f.LocalSlots[dest.Local].Elem != "Boolean" ||
            test is not [var source, { Code: Ldlen }, { Code: Conv_i4 }] || source.Argument != input.Argument ||
            SlotOffset(body, 4, body.Count - 6) is not int offset) return null;

        IEnumerable<Val> Keys(State entry) => _fullCounts.Where(p =>
            p.Source == entry.Args[input.Argument].Span && p.Memory == MemoryVersion(entry.Mem, p.Source.Mem))
            .Select(p => p.Key).DistinctBy(v => v.Smt);
        bool Applicable(State entry) => entry.Locals[i].K == 0 && Keys(entry).Any() &&
            WholeArray(entry.Locals[dest.Local]) is int dst &&
            MemoryVersion(entry.Mem, dst) == ZeroMem() && Smt.NullOf(entry.Args[input.Argument]).K == false;

        Val Generate(LoopFacts facts)
        {
            var head = facts.Head;
            var src = head.Args[input.Argument].Span!;
            var flags = head.Locals[dest.Local].Span!;
            Val index = head.Locals[i];
            Val remaining = CounterFacts(facts, index, src.Length, -1);
            foreach (Val key in Keys(facts.Entry))
            {
                Val at = _s.Binary("bvadd", key, Smt.Const(unchecked((uint)offset), 32));
                Val hits = OccurrenceStep(facts, head, src, index, key);
                Val flag = _s.Resize(_s.FromCond(_s.NonZero(hits)), 8, false);
                facts.Add(_s.Or(_s.Compare("bvuge", at, flags.Length),
                    _s.Compare("=", facts.At(head, flags, at), flag)));
            }
            return remaining;
        }
        return new(Generate, dest.Local, Applicable, LocalDestination: true);
    }

    // Append a translated index when a conjunction of flag tests passes.
    // Each branch that skips the store contributes its opposite condition.
    Inference? FlagFilter(Frame f, Loop loop, int i, List<Instruction> body, List<Instruction> test)
    {
        if (_fullCounts.Count == 0 || test is not [var limit] || IntLiteral(limit) is not int size || size < 0 ||
            body.Count < 4) return null;
        bool separate = body is [.., { Code: Stelem_i4 }, { LoadsLocal: true }, { Code: Ldc_i4_1 },
            { Code: Add or Add_ovf }, { StoresLocal: true }];
        if (!separate && body[^1].Code != Stelem_i4) return null;
        int pos = 0;
        var tests = new List<(int Argument, bool Required)>();
        while (pos + 3 < body.Count && body[pos].Argument >= 0 && body[pos + 1].LoadsLocal &&
            body[pos + 1].Local == i && body[pos + 2].Code == Ldelem_u1)
        {
            bool negate = pos + 5 < body.Count && body[pos + 3].Code == Ldc_i4_0 && body[pos + 4].Code == Ceq;
            var skip = body[pos + (negate ? 5 : 3)];
            if (skip.Code is not (Brtrue or Brtrue_s or Brfalse or Brfalse_s) ||
                skip.Target < body[^1].End || skip.Target > loop.Test) return null;
            int arg = body[pos].Argument;
            if (f.ArgSlots[arg].Elem != "Boolean") return null;
            tests.Add((arg, negate != (skip.Code is Brfalse or Brfalse_s)));
            pos += negate ? 6 : 4;
        }
        int at = pos + (separate ? 2 : 6);
        if (pos == 0 || body.Count - pos < 8 ||
            body[pos] is not { LoadsLocal: true } dest || body[pos + 1] is not { LoadsLocal: true } count ||
            (separate ? body[^4].Local != count.Local || body[^1].Local != count.Local :
                body[pos + 2].Code != Dup || body[pos + 3].Code != Ldc_i4_1 ||
                body[pos + 4].Code is not (Add or Add_ovf) || !body[pos + 5].StoresLocal || body[pos + 5].Local != count.Local) ||
            count.Local == i || !body[at].LoadsLocal || body[at].Local != i ||
            f.LocalSlots[dest.Local].Elem != "Int32" ||
            SlotOffset(body, at + 1, body.Count - pos - 8) is not int first ||
            (long)first + size > int.MaxValue) return null;

        loop.Modified.Add((false, count.Local));
        var values = _fullCounts.Select(p => p.Key).DistinctBy(v => v.Smt).ToArray();
        Val origin = Smt.Const(unchecked((uint)first), 32), length = Smt.Const((uint)size, 32);
        bool Applicable(State entry) => entry.Locals[i].K == 0 &&
            WholeArray(entry.Locals[dest.Local]) != null &&
            tests.All(t => entry.Args[t.Argument].Span?.Length.K == (ulong)size &&
                Smt.NullOf(entry.Args[t.Argument]).K == false);

        Val Generate(LoopFacts facts)
        {
            var head = facts.Head;
            Val index = head.Locals[i], used = head.Locals[count.Local];
            Val remaining = CounterFacts(facts, index, length, -1);
            facts.Add(_s.Compare("bvule", used, index));
            Val Item(Val at) => facts.At(head, head.Locals[dest.Local].Span!, at);
            foreach (Val value in values)
            {
                Val key = _s.Binary("bvsub", value, origin);
                Cond expected = _s.Compare("bvult", key, index);
                foreach (var (arg, required) in tests)
                {
                    Cond set = _s.NonZero(facts.At(head, head.Args[arg].Span!, key));
                    expected = _s.And(expected, required ? set : _s.Not(set));
                }
                Cond found = facts.Any(ZeroIndex, used, k => _s.Compare("=", Item(k), value));
                facts.Add(_s.Compare("=", _s.FromCond(found), _s.FromCond(expected)));
            }
            Val upper = _s.Binary("bvadd", origin, index);
            facts.Add(facts.All(ZeroIndex, used, k =>
            {
                Val item = Item(k);
                Cond range = _s.And(_s.Compare("bvsle", origin, item), _s.Compare("bvslt", item, upper));
                Cond ordered = _s.Or(_s.Compare("=", k, ZeroIndex),
                    _s.Compare("bvslt", Item(_s.Binary("bvsub", k, OneIndex)), item));
                return _s.And(range, ordered);
            }));
            return remaining;
        }
        // A short counterexample may still scan thousands of slots. After
        // two real iterations restrict the replay to inputs where the first
        // branch skips every remaining store. Its only other effect is i++.
        // Run the final loop test normally. This never contributes to proof.
        void Replay(LoopFacts facts)
        {
            var head = facts.Head;
            Val index = head.Locals[i];
            if (index.K != 2 || size <= 2) return;
            var (arg, required) = tests[0];
            var flags = head.Args[arg].Span!;
            head.Path = _s.And(head.Path, facts.All(index, length, k =>
            {
                Cond set = _s.NonZero(facts.At(head, flags, k));
                return required ? _s.Not(set) : set;
            }));
            head.Locals[i] = length;
        }
        return new(Generate, dest.Local, Applicable, LocalDestination: true, Replay: Replay);
    }
}
