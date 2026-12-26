using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    bool _hasVariableWindow;

    // Both scans grow a prefix by one element. A counter can slide a
    // record-width interval, or a saved position can delimit a new suffix.
    // The IL only suggests the locals. ProveLoop checks every actual path.
    Inference? VariableWindow(Frame f, Loop loop, int i, List<Instruction> body, List<Instruction> test)
    {
        if (_sliceCounts.Count == 0 || test is not [var input, { Code: Ldlen }, { Code: Conv_i4 }] ||
            input.Argument < 0 || f.ArgSlots[input.Argument].Elem != "Int32" ||
            body is not [var src, { LoadsLocal: true } cursor, { Code: Ldelem_i4 }, ..] ||
            src.Argument != input.Argument || cursor.Local != i) return null;

        int left, state, best = -1;
        bool storesWidth = false;
        Instruction? limit = null;
        var stores = body.Where(x => x.StoresLocal).ToArray();
        if (stores is [var inc, var dec, var shift] && inc.Local == dec.Local)
        {
            int p = body.IndexOf(inc);
            if (p + 3 >= body.Count || !body[p + 1].LoadsLocal || body[p + 1].Local != inc.Local ||
                !body[p + 3].Code.IsBranch()) return null;
            limit = body[p + 2];
            if (limit.Argument < 0 ? IntLiteral(limit) == null : f.ArgSlots[limit.Argument] != ScalarSlot("Int32"))
                return null;
            left = shift.Local;
            state = inc.Local;
        }
        else if (stores is [var move, var save, var record] &&
            body[body.IndexOf(save) - 1] is { LoadsLocal: true } position && position.Local == i)
        {
            left = move.Local;
            state = save.Local;
            best = record.Local;
            // The distance between inclusive endpoints is one less
            // than the width. Either representation can hold the record.
            int end = body.IndexOf(record);
            storesWidth = body[end - 1].Code is Add or Add_ovf && IntLiteral(body[end - 2]) == 1;
            int sub = storesWidth ? end - 3 : end - 1;
            if (sub < 2 || body[sub].Code is not (Sub or Sub_ovf) ||
                !body[sub - 1].LoadsLocal || body[sub - 1].Local != left ||
                !body[sub - 2].LoadsLocal || body[sub - 2].Local != i) return null;
        }
        else return null;

        if (left == state || best == left || best == state || stores.Any(x => x.Local == i)) return null;
        foreach (var x in body)
        {
            if (x.Code.IsBranch())
            {
                if (x.Target <= x.Pc || x.Target > loop.Test) return null;
            }
            else if (!x.LoadsLocal && !x.StoresLocal && x.Argument < 0 && IntLiteral(x) == null &&
                x.Code is not (Ldelem_i4 or Add or Add_ovf or Sub or Sub_ovf or Ceq)) return null;
        }
        foreach (var x in stores) loop.Modified.Add((false, x.Local));

        SliceCount? Observation(State entry) => _sliceCounts.FindLast(p =>
            p.Source == entry.Args[input.Argument].Span && p.Memory == MemoryVersion(entry.Mem, p.Source.Mem));
        (Val Start, Val Width)? winner = null;
        Val Generate(LoopFacts facts)
        {
            _hasVariableWindow = true;
            var head = facts.Head;
            var (array, _, key, a, b, cost) = Observation(facts.Entry)!;
            Val right = head.Locals[i], start = head.Locals[left], value = head.Locals[state];
            Val remaining = CounterFacts(facts, right, array.Length, -1);
            Val Add(Val x, Val y) => _s.Binary("bvadd", x, y);
            Val Sub(Val x, Val y) => _s.Binary("bvsub", x, y);
            Cond Le(Val x, Val y) => _s.Compare("bvule", x, y);
            Cond Lt(Val x, Val y) => _s.Compare("bvult", x, y);
            Cond Eq(Val x, Val y) => _s.Compare("=", x, y);
            Val Count(Val end) => CountAt(head, array, end, key);
            Val Step(Val end) => OccurrenceStep(facts, head, array, end, key);

            facts.Add(Le(start, right));
            Val total = Step(right), prior = Count(a);
            Val width, budget;
            if (limit != null)
            {
                budget = limit.Argument >= 0 ? head.Args[limit.Argument] :
                    Smt.Const(unchecked((uint)IntLiteral(limit)!.Value), 32);
                width = Sub(right, start);
                facts.Add(Eq(value, Sub(total, Step(start))));
                facts.Add(Le(value, right));
            }
            else
            {
                // The saved index starts at -1. Its successor is a prefix
                // boundary, and no further match has occurred since then.
                Val after = Add(value, OneIndex), record = head.Locals[best];
                facts.Add(Le(start, after));
                facts.Add(Le(after, right));
                facts.Add(Eq(total, Count(after)));
                facts.Add(Le(Sub(total, Count(start)), OneIndex));
                facts.Add(_s.Or(Le(after, a), Lt(prior, total)));
                facts.Add(Le(record, right));
                width = storesWidth ? record : _s.Ite(_s.NonZero(right), Add(record, OneIndex), ZeroIndex);
                budget = OneIndex;
            }

            // Once the left edge passes a, extending [a,right) cannot
            // restore affordability. At b the record beats every feasible
            // competitor, and subsequent iterations must preserve that.
            facts.Add(_s.Or(Lt(right, a), Le(Sub(total, prior), Sub(right, a))));
            facts.Add(_s.Or(Le(start, a), Lt(budget, Sub(total, prior))));
            facts.Add(Le(width, right));
            facts.Add(_s.Or(Lt(right, b), _s.Or(Lt(budget, cost), Le(Sub(b, a), width))));

            // At an arbitrary header, give the existential a fresh start.
            // On entry and each back edge prove a concrete choice. A slide
            // keeps the old start, and a longer record uses the new suffix.
            Cond Attained(Val k) => _s.And(Le(k, Sub(right, width)),
                Le(Sub(Count(Add(k, width)), Count(k)), budget));
            if (facts.Assuming)
            {
                Val at = _s.Fresh($"windowStart{_windowIndices++}", 32);
                winner = (at, width);
                _inferredOrderState.Add(at.Smt);
                _s.ExtremumIndices.Add(at.Smt);
                _s.NoteAccess(at.Smt);
                facts.Add(Attained(at));
            }
            else
            {
                Cond suffix = _s.And(Eq(width, Sub(right, start)), Le(Sub(total, Count(start)), budget));
                if (winner is { } old)
                {
                    Cond kept = Eq(width, old.Width);
                    facts.Add(_s.Or(kept, suffix));
                    facts.Add(_s.Or(_s.Not(kept), Attained(old.Start)));
                }
                else facts.Add(suffix);
            }
            return remaining;
        }
        return new(Generate, Applicable: entry => Observation(entry) != null, ReadOnly: true);
    }
}
