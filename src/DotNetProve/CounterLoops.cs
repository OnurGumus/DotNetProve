using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // An argument can choose the work or the length of a row. Neither
    // changes during the loop. Use the actual arguments at entry, since
    // earlier code in the method may have assigned to them.
    readonly record struct CounterGuard(int Argument, bool WhenTrue);
    sealed record CounterTerm(CounterGuard? Guard, long Change, CounterScan? Child = null);
    sealed record CounterScan(Loop Loop, int ExitIndex, Func<State, Val> Limit, Dictionary<int, List<CounterTerm>> Deltas);

    // Keep each flag outside the arithmetic. For example, selecting
    // between +3 and -2 gives (flag ? 3*i : -2*i), with constant scales.
    Val CounterOffset(State state, int slot, List<CounterTerm> terms, Val iterations)
    {
        int width = iterations.Width;
        Val zero = Smt.Const(0, width), total = zero;
        foreach (var term in terms)
        {
            Val change;
            if (term.Child is { } child)
            {
                Val limit = child.Limit(state);
                Val trips = _s.Ite(_s.Compare("bvslt", limit, ZeroIndex), ZeroIndex, limit);
                Val count = _s.Binary("bvmul", iterations, _s.Resize(trips, width, true));
                change = CounterOffset(state, slot, child.Deltas[slot], count);
            }
            else change = _s.Binary("bvmul", iterations, Smt.Const(unchecked((ulong)term.Change), width));
            if (term.Guard is { } guard)
            {
                Cond enabled = _s.NonZero(state.Args[guard.Argument]);
                change = _s.Ite(guard.WhenTrue ? enabled : _s.Not(enabled), change, zero);
            }
            total = _s.Binary("bvadd", total, change);
        }
        return total;
    }

    Dictionary<int, Loop>? CounterLoops(Frame f, List<Instruction> code, List<int> edges)
    {
        if (f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0)) return null;

        // Each child's back edge precedes its parent's. Index by the
        // child's zero initialization, so a parent can consume it as a unit.
        var scans = new Dictionary<int, CounterScan>();
        foreach (int b in edges)
        {
            var back = code[b];
            int h = code.FindIndex(x => x.Pc == back.Target);
            if (h < 3 || b - h < 6 || back.Code is not (Blt or Blt_s) ||
                code[h - 1].Code is not (Br or Br_s) || code[h - 1].Target != code[b - 2].Pc ||
                !CountedLoop(f, code, h - 1, back, out int down) || down >= 0) return null;
            int index = code[b - 2].Local;
            if (IntLiteral(code[h - 3]) != 0 || !code[h - 2].StoresLocal || code[h - 2].Local != index ||
                code.Any(x => (x.Pc < code[h - 1].Pc || x.Pc >= back.End) &&
                    x.Target > code[h - 3].Pc && x.Target < back.End)) return null;
            int? bound = IntLiteral(code[b - 1]);
            int arg = code[b - 1].Argument;
            if (bound == null && ((uint)arg >= f.ArgSlots.Length || f.ArgSlots[arg] != ScalarSlot("Int32"))) return null;
            var loop = new Loop(back.Target, code[h - 1], code[b - 2].Pc, back.End, -1);
            var resets = new HashSet<int>();
            var deltas = new Dictionary<int, List<CounterTerm>>();
            loop.Modified.Add((false, index));

            void Add(int slot, CounterTerm term)
            {
                if (!deltas.TryGetValue(slot, out var entries)) deltas.Add(slot, entries = []);
                entries.Add(term);
                loop.Modified.Add((false, slot));
            }

            bool Updates(int start, int end, CounterGuard? guard)
            {
                for (int p = start; p < end;)
                {
                    if (scans.Remove(p, out var child))
                    {
                        if (child.ExitIndex > end || child.Loop.Modified.Any(x => x.Slot == index)) return false;
                        foreach (var (_, slot) in child.Loop.Modified)
                        {
                            if (child.Deltas.ContainsKey(slot))
                            {
                                if (resets.Contains(slot)) return false;
                                Add(slot, new(guard, 0, child));
                            }
                            else
                            {
                                if (deltas.ContainsKey(slot)) return false;
                                resets.Add(slot);
                            }
                        }
                        loop.Children.Add(child.Loop.Cut, child.Loop);
                        loop.Modified.UnionWith(child.Loop.Modified);
                        p = child.ExitIndex;
                        continue;
                    }
                    if (code[p].Code == Nop || code[p].Target == code[p].End && code[p].Code is Br or Br_s)
                    {
                        p++;
                        continue;
                    }
                    // A forward test on a fixed flag guards whole updates.
                    // Split at the optional jump around the other arm.
                    int flag = code[p].Argument;
                    if (guard == null && (uint)flag < f.ArgSlots.Length && f.ArgSlots[flag].Type == "Boolean" &&
                        p + 1 < end && code[p + 1].Code is Brfalse or Brfalse_s or Brtrue or Brtrue_s)
                    {
                        var branch = code[p + 1];
                        bool positive = branch.Code is Brfalse or Brfalse_s;
                        int other = code.FindIndex(x => x.Pc == branch.Target);
                        if (other <= p + 2 || other > end) return false;
                        var jump = code[other - 1];
                        int join = jump.Code is Br or Br_s ? code.FindIndex(x => x.Pc == jump.Target) : other;
                        if (join < other || join > end ||
                            !Updates(p + 2, join > other ? other - 1 : other, new(flag, positive)) ||
                            !Updates(other, join, new(flag, !positive))) return false;
                        p = join;
                        continue;
                    }
                    if (!CounterUpdate(f, code, ref p, end, out int local, out long deltaValue) ||
                        local == index || resets.Contains(local)) return false;
                    Add(local, new(guard, deltaValue));
                }
                return true;
            }
            if (!Updates(h, b - 6, null)) return null; // exclude i++, guard and back edge
            // The child index is reset, not accumulated. Don't infer a
            // relation for it if the parent or caller also uses that slot.
            if (resets.Count > 0 && code.Skip(b + 1).Any(x => x.LoadsLocal && resets.Contains(x.Local)))
                return null;

            Val Limit(State state) => bound is int n ? Smt.Const(unchecked((uint)n), 32) : state.Args[arg];

            Val Generate(LoopFacts facts)
            {
                Val i = facts.Head.Locals[index];
                Val remaining = CounterFacts(facts, i, Limit(facts.Head), -1);
                // The offset is linear in the number of iterations. Each
                // multiplier and guard reads only an unmodified argument or
                // a literal. Check the unit step in the real body, avoiding
                // a second symbolic product at i+1. Widen before adding so
                // a wrapping index cannot justify a 64-bit increment.
                if (facts.BeforeStep is { } before)
                    facts.Add(_s.Compare("=", _s.Resize(i, 64, true),
                        _s.Binary("bvadd", _s.Resize(before[index], 64, true), Smt.Const(1, 64))));
                foreach (var (slot, terms) in deltas)
                {
                    Val start = (facts.BeforeStep ?? facts.Entry.Locals)[slot];
                    Val iterations = facts.BeforeStep == null ? _s.Resize(i, start.Width, true) : Smt.Const(1, start.Width);
                    Val offset = CounterOffset(facts.Entry, slot, terms, iterations);
                    facts.Add(_s.Compare("=", facts.Head.Locals[slot], _s.Binary("bvadd", start, offset)));
                }
                return remaining;
            }
            loop = loop with { Inferred = new(Generate, ReadOnly: true) };
            scans.Add(h - 3, new(loop, b + 1, Limit, deltas));
        }
        if (scans.Count == 0) return null;
        _nestedLoops |= scans.Values.Any(s => s.Loop.Children.Count != 0);
        return scans.Values.ToDictionary(s => s.Loop.Cut, s => s.Loop);
    }

    bool CounterUpdate(Frame f, List<Instruction> code, ref int p, int end, out int local, out long deltaValue)
    {
        local = -1;
        deltaValue = 0;
        // x <- x +/- literal, with the actual machine width of x.
        if (p + 4 > end || !code[p].LoadsLocal) return false;
        local = code[p++].Local;
        if ((uint)local >= f.LocalSlots.Length) return false;
        var slotType = f.LocalSlots[local];
        if (IntLiteral(code[p]) is int small)
        {
            deltaValue = small;
            p++;
            if (slotType == ScalarSlot("Int64") && code[p].Code == Conv_i8) p++;
            else if (slotType != ScalarSlot("Int32")) return false;
        }
        else if (slotType == ScalarSlot("Int64") && code[p].Code == Ldc_i8)
            deltaValue = code[p++].RawOperand;
        else return false;
        if (p + 2 > end || code[p].Code is not (Add or Add_ovf or Sub or Sub_ovf) ||
            !code[p + 1].StoresLocal || code[p + 1].Local != local) return false;
        if (code[p].Code is Sub or Sub_ovf) deltaValue = unchecked(-deltaValue);
        p += 2;
        return true;
    }
}
