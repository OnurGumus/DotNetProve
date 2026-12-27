using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A second scan may consume the collection into a destination array.
    // Execute both loops, including the code that allocates the destination
    // between them. Let the actual guard determine when the drain stops.
    Loop? QueueDrain(Frame f, List<Instruction> code, int fillEnd, int back, QueueModel model)
    {
        int h = code.FindIndex(x => x.Pc == code[back].Target);
        if (h <= fillEnd + 3 || code[h - 1].Code is not (Br or Br_s)) return null;
        int t = code.FindIndex(x => x.Pc == code[h - 1].Target);
        if (t - h is not (9 or 10) || t >= back ||
            ReadLoopLoad(f, code, h) is not (var dest, { Type: "array", Elem: { } element }) ||
            h + dest.Size != t - 8 || (dest.Local ? f.LocalRegion : f.ArgRegion)[dest.Index] >= 0 ||
            !code[t - 8].LoadsLocal || !code[t - 7].LoadsLocal || code[t - 6].Code != Callvirt ||
            code[t - 5].Code is not (Stelem_i4 or Stelem_i8)) return null;
        int i = code[t - 8].Local, queue = code[t - 7].Local;
        if (f.LocalRegion[i] >= 0 || f.LocalRegion[queue] >= 0 || f.LocalSlots[i] != ScalarSlot("Int32") ||
            QueueModel.ForType(f.LocalSlots[queue].Type) != model ||
            !code[t - 4].LoadsLocal || code[t - 4].Local != i || IntLiteral(code[t - 3]) != 1 ||
            code[t - 2].Code is not (Add or Add_ovf) || !code[t - 1].StoresLocal || code[t - 1].Local != i)
            return null;
        var remove = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(code[t - 6].Operand));
        if (remove.Key != model.Methods + model.Remove || remove.TypeArgs.Length != (model.Keyed ? 2 : 1) ||
            remove.TypeArgs[0] != element || !QueueModel.Integer(element) ||
            (code[t - 5].Code == Stelem_i8) != (ScalarSlot(element).Bits == 64)) return null;
        RequireFrameworkMember(remove);
        if (code[back].Code is Bgt or Bgt_s)
        {
            if (back != t + 3 || !code[t].LoadsLocal || code[t].Local != queue ||
                code[t + 1].Code != Callvirt || IntLiteral(code[t + 2]) != 0) return null;
            var count = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(code[t + 1].Operand));
            if (count.Key != model.Methods + "get_Count()Int32") return null;
            RequireFrameworkMember(count);
        }
        else if (code[back].Code is not (Blt or Blt_s) || back != t + 3 + dest.Size ||
            !code[t].LoadsLocal || code[t].Local != i || ReadLoopLoad(f, code, t + 1)?.Load != dest ||
            code[back - 2].Code != Ldlen || code[back - 1].Code != Conv_i4) return null;

        var loop = new Loop(code[h].Pc, code[h - 1], code[t].Pc, code[back].End, -1);
        if (code.Any(x => x != code[back] && x.Code.IsBranch() &&
            ControlFlow.EntersLoop(x.Target, loop.Header, loop.Test, loop.Exit))) return null;
        loop.Modified.Add((false, i));
        loop.Body.AddRange(code.GetRange(h, t - h));

        bool Applicable(State st) =>
            st.Locals[i].K == 0 && WholeArray(dest.Read(st)) != null &&
            st.Locals[queue].Table is { Region: var region } && st.Mem.TryGetValue(region, out var key) &&
            _queues.TryGetValue(key, out var version) && version.Model == model &&
            (_loopPrefixSites != null || version is { Prefix: not null, Entries.IsEmpty: true });

        DrainOrder? order = null;
        Val Generate(LoopFacts facts)
        {
            var head = facts.Head;
            var output = dest.Read(head).Span!;
            int region = facts.Entry.Locals[queue].Table!.Region;
            var source = _queues[facts.Entry.Mem[region]].Prefix!;
            Val written = head.Locals[i];
            // A successful step consumes one item and writes one cell.
            // Keep both bounds so an extra read or store reaches its
            // original exception check even when the lengths disagree.
            Val measure = CounterFacts(facts, written, source.Count, -1);
            facts.Add(_s.Compare("bvule", written, output.Length));
            Val left = _s.Binary("bvsub", source.Count, written);
            if (facts.Assuming)
            {
                var remaining = source with { Count = left };
                if (model.Keyed)
                {
                    var initial = FreshDrainOrder();
                    order = initial;
                    remaining = remaining with { At = k => PendingEntry(source, initial, k) };
                }
                head.Mem = head.Mem.SetItem(region, QueueState(model, [], left, prefix: remaining));
            }
            var current = _queues[head.Mem[region]];
            if (current.Prefix is not { } prefix || !current.Entries.IsEmpty)
                throw new Unsupported("a collection drain with additional insertions");
            facts.Add(_s.Compare("=", current.Count, left));
            facts.Add(_s.Compare("=", prefix.Count, left));
            if (model.Keyed)
            {
                // On entry no slot is written and every original live
                // entry is pending. The reverse map is empty everywhere.
                var positions = new DrainOrder(k => k, _ => PrefixPosition);
                if (facts.Assuming) positions = order!;
                else if (facts.BeforeStep is { } before)
                {
                    if (order == null || prefix.Removed == null)
                        throw new Unsupported("a priority drain without a recorded removal");
                    positions = AppendRemoval(order, before[i], prefix.Removed);
                }
                PriorityDrainFacts(facts, source, prefix, positions, output, written, SlotOf(remove.TypeArgs[1]));
            }
            else
            {
                facts.Add(facts.All(ZeroIndex, written, k =>
                {
                    Val position = model == QueueModel.Fifo
                        ? _s.Binary("bvadd", _s.Binary("bvsub", source.Length, source.Count), k)
                        : _s.Binary("bvsub", _s.Binary("bvsub", source.Count, OneIndex), k);
                    return _s.Compare("=", facts.At(head, output, k), source.At(position).Element);
                }));
            }
            return measure;
        }
        return TrackScan(loop, new Inference(Generate, Applicable: Applicable, CollectionDestination: queue) { Output = dest });
    }

    // Origin maps an output slot to the original insertion. The reverse
    // map makes the slots distinct even when keys or payloads coincide.
    sealed record DrainOrder(Func<Val, Val> Origin, Func<Val, Val> Slot);

    DrainOrder FreshDrainOrder() =>
        new(QueueIndexMap($"drain{_queues.Count}_origin"), QueueIndexMap($"drain{_queues.Count}_slot"));

    QueueEntry PendingEntry(QueuePrefix source, DrainOrder order, Val k)
    {
        var entry = source.At(k);
        return entry with { Live = _s.And(entry.Live, _s.Compare("=", order.Slot(k), PrefixPosition)) };
    }

    DrainOrder AppendRemoval(DrainOrder order, Val slot, Val origin) =>
        new(k => _s.Ite(_s.Compare("=", k, slot), origin, order.Origin(k)),
            k => _s.Ite(_s.Compare("=", k, origin), slot, order.Slot(k)));

    void PriorityDrainFacts(LoopFacts facts, QueuePrefix source, QueuePrefix remaining,
        DrainOrder order, SpanV output, Val written, Slot priority)
    {
        string le = priority.Signed ? "bvsle" : "bvule";
        Val PreviousKey(Val end) => source.At(order.Origin(_s.Binary("bvsub", end, OneIndex))).Priority;
        facts.Add(facts.All(ZeroIndex, written, k =>
        {
            var origin = order.Origin(k);
            var entry = source.At(origin);
            var valid = _s.And(_s.Compare("bvult", origin, source.Length), entry.Live);
            var matches = _s.And(_s.Compare("=", order.Slot(origin), k),
                _s.Compare("=", facts.At(facts.Head, output, k), entry.Element));
            var sorted = _s.Or(_s.Not(_s.NonZero(k)), _s.Compare(le, PreviousKey(k), entry.Priority));
            return _s.And(valid, _s.And(matches, sorted));
        }));
        // Every live entry is at least as large as the last emitted key.
        // An entry that left the queue has an actual slot in the output.
        Val last = PreviousKey(written);
        facts.Add(facts.All(ZeroIndex, source.Length, k =>
        {
            var entry = source.At(k);
            var slot = order.Slot(k);
            var emitted = _s.And(_s.Compare("bvult", slot, written), _s.Compare("=", order.Origin(slot), k));
            var pending = _s.And(_s.Compare("=", slot, PrefixPosition),
                _s.Or(_s.Not(_s.NonZero(written)), _s.Compare(le, last, entry.Priority)));
            var live = remaining.At(k).Live;
            return _s.Or(_s.Not(entry.Live), _s.Or(_s.And(live, pending), _s.And(_s.Not(live), emitted)));
        }));
    }
}
