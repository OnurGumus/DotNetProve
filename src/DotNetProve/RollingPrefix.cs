using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A table built in the proof can describe the locals of a later
    // constant-space implementation. Keep the association only as a hint.
    // All equalities must hold on entry and after the original loop body.
    sealed record PrefixTable(SpanV Source, SpanV Table, string SourceMemory, string TableMemory);
    readonly List<PrefixTable> _prefixTables = [];
    bool _hasRollingPrefix;

    void RememberPrefixTable(Val input, Return result)
    {
        if (WholeArray(input) is not int src || result.Value is not { } output ||
            WholeArray(output) is not int dst || src == dst || _regions[dst].PreExisting ||
            _regions[src].ArrayOf != "UInt32" || _regions[dst].ArrayOf != "UInt32" ||
            !result.Mem.TryGetValue(dst, out var table)) return;
        _prefixTables.Add(new(input.Span!, output.Span!, MemoryVersion(result.Mem, src), table));
    }

    PrefixTable? UnchangedPrefix(State entry, SpanV? source) =>
        _prefixTables.FindLast(p => p.Source == source &&
            entry.Mem.GetValueOrDefault(p.Table.Mem) == p.TableMemory &&
            MemoryVersion(entry.Mem, p.Source.Mem) == p.SourceMemory);

    Dictionary<int, Loop>? RollingPrefix(Frame f, Val[] args)
    {
        if (_prefixTables.Count == 0 || Bound != null || !args.Any(x => _prefixTables.Any(p => p.Source == x.Span)) ||
            f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0) ||
            Instructions(f, true, forwardSwitches: true) is not { } code || code.Any(x => x.SwitchTargets != null) ||
            ReadOnlyScan(code, x => IntegerArithmetic(x) || x.Code is Ceq or Cgt or Clt or ILOpCode.Pop) is not { } scan) return null;
        var (loop, t, b) = scan;
        if (!CountedLoop(f, code, code.IndexOf(loop.Measure), code[b], out int down) || down >= 0 ||
            b != t + 4 || code[t + 1].Argument < 0 || code[t + 2].Code != Ldlen || code[t + 3].Code != Conv_i4 ||
            args[code[t + 1].Argument].Span is not { } src ||
            loop.Body.Count < 5) return null;
        var body = loop.Body.GetRange(0, loop.Body.Count - 4);
        TrimFallthrough(body, loop.Body[^4].Pc);
        if (body is not [.., var update]) return null;
        foreach (var call in loop.Body.Where(x => x.Code == ILOpCode.Call))
            RequireFrameworkMember(world.Resolve(f.Method.M, MetadataTokens.EntityHandle(call.Operand)));

        int i = code[t].Local;
        // An unused decision can compile to pop instead of a Boolean
        // store. Keep checking the counter against the same table.
        if (update.Code == ILOpCode.Pop)
            return PrefixRise(f, loop, src, i, null);
        if (!update.StoresLocal || (uint)update.Local >= f.LocalSlots.Length) return null;
        foreach (var (arg, slot) in loop.Modified)
            if (!arg && (uint)slot < f.LocalSlots.Length && f.LocalSlots[slot] == SlotOf("Boolean"))
                return PrefixRise(f, loop, src, i, slot);
        if (!WritesOnlyInt32Locals(f, loop) ||
            code.Skip(b + 1).ToArray() is not [{ LoadsLocal: true } result, { Code: Ret }] ||
            update.Local != result.Local) return null;

        // Walk the copies backwards from the returned local. For example,
        // prior = current, current = next maps to slots i and i + 1.
        var slots = new List<int> { result.Local };
        // F# keeps the next total in a temporary until the older
        // values have shifted. Still forget and execute its store.
        int extra = 0;
        if (body.Count >= 2 && body[^2] is { LoadsLocal: true } temp && loop.Body.Any(x =>
            x.StoresLocal && x.Local == temp.Local) && temp.Local != result.Local && temp.Local != i)
            extra = 1;
        for (int j = body.Count - 2 - extra; j > 0 && body[j].StoresLocal &&
            body[j - 1].LoadsLocal && body[j - 1].Local == slots[^1]; j -= 2)
            slots.Add(body[j].Local);
        if (slots.Contains(i) || slots.Distinct().Count() != slots.Count || loop.Modified.Count != slots.Count + 1 + extra)
            return null;
        slots.Reverse();

        Val Generate(LoopFacts facts)
        {
            _hasRollingPrefix = true;
            var model = UnchangedPrefix(facts.Entry, src)!;
            var head = facts.Head;
            Val index = head.Locals[i];
            Val remaining = CounterFacts(facts, index, src.Length, -1);
            // Use the prefix boundary as an instantiation point. The
            // shifted reads are not separate input positions.
            if (facts.Assuming) _s.NoteAccess(index.Smt);
            Val at = index;
            foreach (int slot in slots)
            {
                facts.Add(_s.Compare("bvult", at, model.Table.Length));
                facts.Add(_s.Compare("=", head.Locals[slot], ElementOf(head, model.Table, at)));
                at = _s.Binary("bvadd", at, OneIndex);
            }
            return remaining;
        }

        return new() { [loop.Cut] = InferReadOnly(loop, new(Generate,
            Applicable: entry => UnchangedPrefix(entry, src) != null, ReadOnly: true)) };
    }

    // A running count may keep just one bit of the preceding total:
    // did the last iteration increase it? The table still describes
    // both prefixes. Check that this bit and the count agree with them.
    Dictionary<int, Loop>? PrefixRise(Frame f, Loop loop, SpanV src, int cursor, int? flag)
    {
        if (loop.Modified.Count != (flag == null ? 2 : 3) ||
            loop.Modified.Any(x => x.Arg || (uint)x.Slot >= f.LocalSlots.Length ||
                x.Slot != flag && f.LocalSlots[x.Slot] != ScalarSlot("Int32"))) return null;
        int counter = loop.Modified.Single(x => x.Slot != cursor && x.Slot != flag).Slot;

        Val Generate(LoopFacts facts)
        {
            _hasRollingPrefix = true;
            var table = UnchangedPrefix(facts.Entry, src)!.Table;
            var head = facts.Head;
            Val i = head.Locals[cursor], count = head.Locals[counter];
            Val remaining = CounterFacts(facts, i, src.Length, -1);
            if (facts.Assuming) _s.NoteAccess(i.Smt);
            Val next = _s.Binary("bvadd", i, OneIndex);
            facts.Add(_s.Compare("bvult", next, table.Length));
            facts.Add(_s.Compare("bvule", count, i));
            facts.Add(_s.Compare("=", count, ElementOf(head, table, next)));
            if (flag is int previous)
            {
                Cond rose = _s.Compare("bvslt", ElementOf(head, table, i), count);
                facts.Add(_s.Compare("=", head.Locals[previous], _s.FromCond(rose)));
            }
            return remaining;
        }

        return new() { [loop.Cut] = InferReadOnly(loop, new(Generate,
            Applicable: entry => UnchangedPrefix(entry, src) != null, ReadOnly: true)) };
    }
}
