using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A counter advances once per iteration. Every other carried scalar
    // changes by a fixed amount, possibly in a constant-trip child loop.
    // These deltas only propose invariants. ProveLoop checks the actual IL
    // on entry and every back edge, including overflow and termination.
    sealed record CounterScan(Loop Loop, int ExitIndex, int? Trips, Dictionary<int, long> Deltas);

    Dictionary<int, Loop>? CounterLoops(Frame f)
    {
        if (Bound != null || f.LocalSlots.Length == 0 || f.LocalRegion.Any(r => r >= 0) ||
            f.ArgRegion.Any(r => r >= 0) || Instructions(f, false) is not { } code) return null;

        // Each child's back edge precedes its parent's. Index by the
        // child's zero initialization, so a parent can consume it as a unit.
        var scans = new Dictionary<int, CounterScan>();
        for (int b = 0; b < code.Count; b++)
        {
            var back = code[b];
            if (back.Target < 0 || back.Target >= back.Pc) continue;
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
            var deltas = new Dictionary<int, long>();
            loop.Modified.Add((false, index));
            int end = b - 6; // exclude i++, the guard operands and the back edge
            for (int p = h; p < end;)
            {
                if (scans.Remove(p, out var child))
                {
                    if (child.Trips is not int trips || child.ExitIndex > end ||
                        child.Loop.Modified.Any(x => x.Slot == index)) return null;
                    foreach (var (_, slot) in child.Loop.Modified)
                    {
                        if (child.Deltas.ContainsKey(slot))
                        {
                            if (resets.Contains(slot)) return null;
                        }
                        else
                        {
                            if (deltas.ContainsKey(slot)) return null;
                            resets.Add(slot);
                        }
                    }
                    loop.Children.Add(child.Loop.Cut, child.Loop);
                    loop.Modified.UnionWith(child.Loop.Modified);
                    foreach (var (slot, delta) in child.Deltas)
                        deltas[slot] = unchecked(deltas.GetValueOrDefault(slot) + trips * delta);
                    p = child.ExitIndex;
                    continue;
                }
                if (code[p].Code == Nop || code[p].Target == code[p].End && code[p].Code is Br or Br_s)
                {
                    p++;
                    continue;
                }
                if (!CounterUpdate(f, code, ref p, end, out int local, out long deltaValue) ||
                    local == index || resets.Contains(local)) return null;
                deltas[local] = unchecked(deltas.GetValueOrDefault(local) + deltaValue);
                loop.Modified.Add((false, local));
            }
            // The child index is reset, not accumulated. Don't infer a
            // relation for it if the parent or caller also uses that slot.
            if (resets.Count > 0 && code.Skip(b + 1).Any(x => x.LoadsLocal && resets.Contains(x.Local)))
                return null;

            Val Generate(LoopFacts facts)
            {
                Val i = facts.Head.Locals[index];
                Val limit = bound is int n ? Smt.Const(unchecked((uint)n), 32) : facts.Head.Args[arg];
                Val remaining = CounterFacts(facts, i, limit, -1);
                foreach (var (slot, step) in deltas)
                {
                    Val start = facts.Entry.Locals[slot];
                    Val offset = _s.Binary("bvmul", _s.Resize(i, start.Width, true),
                        Smt.Const(unchecked((ulong)step), start.Width));
                    facts.Add(_s.Compare("=", facts.Head.Locals[slot], _s.Binary("bvadd", start, offset)));
                }
                return remaining;
            }
            loop = loop with { Inferred = new(Generate, ReadOnly: true) };
            scans.Add(h - 3, new(loop, b + 1, bound is int count ? Math.Max(0, count) : null, deltas));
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
