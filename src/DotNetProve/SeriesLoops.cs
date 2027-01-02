using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // for (int i = c; i < n; i++) or i <= n, adding linear expressions in i
    // to scalar locals. After the iterations c..i-1, an update x += a*i + b
    // has added a*T + b*(i - c), where T is the sum of those indices.
    Loop? SeriesLoop(Frame f, List<Instruction> code, int b)
    {
        var back = code[b];
        int h = code.FindIndex(x => x.Pc == back.Target);
        if (h < 3 || b - h < 9 || back.Code is not (Blt or Blt_s or Ble or Ble_s) || code[h - 1].Code is not (Br or Br_s) ||
            code[h - 1].Target != code[b - 2].Pc || !code[b - 2].LoadsLocal ||
            f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0)) return null;
        bool inclusive = back.Code is Ble or Ble_s;
        int index = code[b - 2].Local, t = b - 2;
        if (f.LocalSlots[index] != ScalarSlot("Int32") || IntLiteral(code[h - 3]) is not (>= 0 and var first) ||
            !code[h - 2].StoresLocal || code[h - 2].Local != index ||
            !code[t - 4].LoadsLocal || code[t - 4].Local != index || IntLiteral(code[t - 3]) != 1 ||
            code[t - 2].Code is not (Add or Add_ovf) || !code[t - 1].StoresLocal || code[t - 1].Local != index ||
            code.Any(x => x != back && x != code[h - 1] && x.Target > code[h - 3].Pc && x.Target < back.End)) return null;
        int? bound = IntLiteral(code[b - 1]);
        int arg = code[b - 1].Argument;
        if (bound == null && ((uint)arg >= f.ArgSlots.Length || f.ArgSlots[arg] != ScalarSlot("Int32"))) return null;
        if (LinearUpdates(f, code.GetRange(h, t - 4 - h), index) is not { } updates ||
            updates.Values.All(u => u.Scale == 0)) return null;

        Val Wide(ulong k) => Smt.Const(k, 64);
        Val Bound(State state) => _s.Resize(bound is int k ? Smt.Const(unchecked((uint)k), 32) : state.Args[arg], 64, true);
        // The sum of the indices from the first one up to next - 1. Both
        // factors have 32 bits, so the product is exact and even.
        Val Total(Val next, Val last) => _s.Binary("bvsub",
            _s.Binary("bvlshr", _s.Binary("bvmul", last, next), Wide(1)), Wide((ulong)first * ((ulong)Math.Max(first, 1) - 1) / 2));
        Val Added(Val total, Val trips, long scale, long step) => _s.Binary("bvadd",
            _s.Binary("bvmul", total, Wide(unchecked((ulong)scale))), _s.Binary("bvmul", trips, Wide(unchecked((ulong)step))));
        Val Generate(LoopFacts facts)
        {
            Val i = _s.Resize(facts.Head.Locals[index], 64, true);
            Val written = Bound(facts.Head), end = inclusive ? _s.Binary("bvadd", written, Wide(1)) : written;
            Val limit = end;
            limit = _s.Ite(_s.Compare("bvslt", limit, Wide((ulong)first)), Wide((ulong)first), limit);
            facts.Add(_s.And(_s.Compare("bvsge", i, Wide((ulong)first)), _s.Compare("bvsle", i, limit)));
            Val trips, total;
            if (facts.BeforeStep is { } before)
            {
                // The closed form grows by exactly the index at each step,
                // so compare one real step instead of two products.
                trips = Wide(1);
                total = _s.Resize(before[index], 64, true);
                facts.Add(_s.Compare("=", i, _s.Binary("bvadd", total, trips)));
            }
            else
            {
                trips = _s.Binary("bvsub", i, Wide((ulong)first));
                total = Total(i, _s.Binary("bvsub", i, Wide(1)));
            }
            foreach (var (slot, (scale, step)) in updates)
            {
                Val start = (facts.BeforeStep ?? facts.Entry.Locals)[slot];
                Val value = facts.Head.Locals[slot];
                facts.Add(_s.Compare("=", value, _s.Binary("bvadd", start, _s.Resize(Added(total, trips, scale, step), start.Width, false))));
                if (!facts.Assuming || end.K != null) continue;
                // At the end i equals the written limit. Repeat the same sum
                // in the limit's own terms, as the spec is likely to. This
                // follows from the checked fact above, so it is only assumed.
                Val last = inclusive ? written : _s.Binary("bvsub", written, Wide(1));
                Val product = _s.Binary("bvmul", last, end);
                Val sum = Added(Total(end, last), _s.Binary("bvsub", end, Wide((ulong)first)), scale, step);
                facts.Add(_s.Or(_s.Not(_s.Compare("=", i, end)), _s.And(_s.Compare("bvule", product, Wide(1UL << 62)),
                    _s.Compare("=", value, _s.Binary("bvadd", start, _s.Resize(sum, start.Width, false))))));
            }
            return _s.Binary("bvsub", limit, i);
        }
        var loop = new Loop(back.Target, code[h - 1], code[t].Pc, back.End, -1);
        loop.Modified.Add((false, index));
        foreach (int slot in updates.Keys) loop.Modified.Add((false, slot));
        return InferReadOnly(loop, new(Generate, Applicable: st => Bound(st).K is not (<= 64), ReadOnly: true));
    }

    // Run a straight-line body on linear forms of the index. Each updated
    // local must end as itself plus Scale * index + Step.
    Dictionary<int, (long Scale, long Step)>? LinearUpdates(Frame f, List<Instruction> body, int index)
    {
        var updates = new Dictionary<int, (long Scale, long Step)>();
        // Slot is the accumulator a value started from, or -1.
        var stack = new Stack<(int Slot, long Scale, long Step, int Bits)>();
        foreach (var x in body)
        {
            if (x.Code == Nop) continue;
            if (IntLiteral(x) is int small) { stack.Push((-1, 0, small, 32)); continue; }
            if (x.Code == Ldc_i8) { stack.Push((-1, 0, x.RawOperand, 64)); continue; }
            if (x.LoadsLocal)
            {
                if (x.Local == index) { stack.Push((-1, 1, 0, 32)); continue; }
                var slot = f.LocalSlots[x.Local];
                if (slot != ScalarSlot("Int32") && slot != ScalarSlot("Int64")) return null;
                var (scale, step) = updates.GetValueOrDefault(x.Local);
                stack.Push((x.Local, scale, step, slot.Bits));
                continue;
            }
            if (x.StoresLocal)
            {
                if (x.Local == index || !stack.TryPop(out var value) || value.Slot != x.Local ||
                    value.Bits != f.LocalSlots[x.Local].Bits) return null;
                updates[x.Local] = (value.Scale, value.Step);
                continue;
            }
            if (x.Code == Conv_i8)
            {
                // Only the index and literals are known not to wrap first.
                if (!stack.TryPop(out var narrow) || narrow.Slot >= 0 || narrow is not ({ Scale: 0 } or { Scale: 1, Step: 0 })) return null;
                stack.Push(narrow with { Bits = 64 });
                continue;
            }
            if (x.Code is not (Add or Add_ovf or Sub or Sub_ovf or Mul or Mul_ovf) ||
                !stack.TryPop(out var right) || !stack.TryPop(out var left) || left.Bits != right.Bits) return null;
            unchecked
            {
                if (x.Code is Mul or Mul_ovf)
                {
                    if (left.Slot >= 0 || right.Slot >= 0) return null;
                    if (left.Scale != 0) (left, right) = (right, left);
                    if (left.Scale != 0) return null;
                    stack.Push((-1, left.Step * right.Scale, left.Step * right.Step, left.Bits));
                }
                else if (x.Code is Add or Add_ovf)
                {
                    if (left.Slot >= 0 && right.Slot >= 0) return null;
                    stack.Push((Math.Max(left.Slot, right.Slot), left.Scale + right.Scale, left.Step + right.Step, left.Bits));
                }
                else
                {
                    if (right.Slot >= 0) return null;
                    stack.Push((left.Slot, left.Scale - right.Scale, left.Step - right.Step, left.Bits));
                }
            }
        }
        return stack.Count == 0 ? updates : null;
    }
}
