using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // All values with a given prefix form a contiguous block in ordinal
    // order. Its endpoints are unknown functions of the prefix length.
    // The empty prefix covers the input. Represent a missing extension by
    // the empty interval at the end of its parent block.
    sealed record PrefixOrder(StringSequence Input, SpanV Prefix, Val? Limit,
        Func<Val, Val> Low, Func<Val, Val> High);
    readonly List<PrefixOrder> _prefixOrders = [];
    sealed record OrdinalStep(PrefixOrder Order, SpanV Text, Val Depth, Val Low, Val High, Val NextLow, Val NextHigh);
    OrdinalStep? _prefixStep;
    int _ordinalReads;

    (Val Low, Val High) PrefixBlock(PrefixOrder order, Val depth)
    {
        var n = order.Input.Length!;
        var low = order.Low(depth);
        var high = order.High(depth);
        SortFact(Cond.True, _s.And(_s.Compare("bvule", low, high), _s.Compare("bvule", high, n)));
        SortFact(_s.Not(_s.NonZero(depth)), _s.And(_s.Not(_s.NonZero(low)), _s.Compare("=", high, n)));
        return (low, high);
    }

    OrdinalSlice PrefixSlice(PrefixOrder order, Val depth)
    {
        var (low, high) = PrefixBlock(order, depth);
        return CappedSlice(order.Input, low, high, order.Limit);
    }

    OrdinalSlice CappedSlice(StringSequence source, Val low, Val high, Val? limit)
    {
        var size = _s.Binary("bvsub", high, low);
        return new(source, low, limit == null ? size : _s.Ite(_s.Compare("bvult", size, limit), size, limit));
    }

    Cond SameSlice(OrdinalSlice a, OrdinalSlice b) =>
        _s.And(_s.Compare("=", a.Count, b.Count), _s.Or(_s.Not(_s.NonZero(a.Count)),
            ReferenceEquals(a.Input, b.Input) ? _s.Compare("=", a.Start, b.Start) : Cond.False));

    // An arbitrary read in the parent block has at least depth characters.
    // The next character selects exactly the child block. Execute the real
    // bounds and character tests so a different index or comparison fails.
    void ReadOrdinal(State st, Frame f, int pc, OrdinalSlice slice, Val index)
    {
        if (index.Width != 32 || _indices.Count != 0)
            throw new Unsupported("an ordered string read outside a prefix scan");
        NumericGuard(st, _s.Compare("bvult", index, slice.Count), "reads an ordered string out of range", f, pc);
        var position = _s.Binary("bvadd", slice.Start, index);
        if (_ordinalTrial)
        {
            Val selected = ZeroIndex;
            for (int j = 0; j < OrdinalSample.Length; j++)
                selected = _s.Ite(_s.Compare("=", position, Smt.Const((ulong)j, 32)),
                    StringIdOf(LiteralString(OrdinalSample[j]))!, selected);
            st.Stack.Add(StringOf(selected));
            return;
        }
        if (_prefixStep is not { } step || !ReferenceEquals(step.Order.Input, slice.Input))
            throw new Unsupported("an ordered string read outside a prefix scan");
        var id = _s.Fresh("ordinalItem" + _ordinalReads++, 32);
        _inferredOrderState.Add(id.Smt);
        var item = StringOf(id);
        st.Path = _s.And(st.Path, _s.NonZero(id));
        Cond Inside(Val a, Val b) => _s.And(_s.Compare("bvule", a, position), _s.Compare("bvult", position, b));
        var i = step.Depth;
        var text = item.Span!;
        var extends = _s.And(_s.Compare("bvult", i, text.Length),
            _s.Compare("=", ElementOf(st, text, i), ElementOf(st, step.Text, i)));
        var valid = _s.And(_s.Compare("bvult", i, step.Text.Length), Inside(step.Low, step.High));
        var property = _s.And(_s.Compare("bvule", i, text.Length),
            _s.Compare("=", _s.FromCond(extends), _s.FromCond(Inside(step.NextLow, step.NextHigh))));
        st.Path = _s.And(st.Path, _s.Or(_s.Not(valid), property));
        st.Stack.Add(item);
    }

    Dictionary<int, Loop>? OrdinalScans(Frame f, Val[] args)
    {
        if (_prefixOrders.Count == 0 || Bound != null || f.LocalSlots.Length == 0 ||
            f.LocalRegion.Any(x => x >= 0) || f.ArgRegion.Any(x => x >= 0) ||
            Instructions(f, false) is not { } code) return null;
        int b = code.FindIndex(x => x.Code.IsBranch() && x.Target < x.Pc);
        if (b < 0) return null;
        int h = code.FindIndex(x => x.Pc == code[b].Target);
        if (h < 1 || code[h - 1].Code is not (Br or Br_s)) return null;
        int t = code.FindIndex(x => x.Pc == code[h - 1].Target);
        if (t <= h || t >= b) return null;
        var loop = new Loop(code[h].Pc, code[h - 1], code[t].Pc, code[b].End, -1);
        foreach (var x in code)
        {
            if (x.Pc < loop.Header || x.Pc >= loop.Exit)
            {
                if (x != code[h - 1] && x.Code.IsBranch() &&
                    ControlFlow.EntersLoop(x.Target, loop.Header, loop.Test, loop.Exit)) return null;
                continue;
            }
            if (x != code[b] && x.Code.IsBranch() && (x.Target <= x.Pc || x.Target > loop.Exit) ||
                x.Code is Starg or Starg_s or Ldarga or Ldarga_s or Ldloca or Ldloca_s or Ret or Throw) return null;
            if (x.StoresLocal)
            {
                if (x.Pc >= loop.Test || !BlockRules.LocalSlot(x.Local, f.LocalSlots.Length) ||
                    f.LocalSlots[x.Local] != ScalarSlot("Int32")) return null;
                loop.Modified.Add((false, x.Local));
            }
        }
        loop.Body.AddRange(code.GetRange(h, t - h));
        if (_ordinalTrial && loop.Modified.Count == 1 && args.Any(x => x.Strings?.Slice != null))
            return new() { [loop.Cut] = TrackScan(loop, new(_ => throw new Unsupported("expected a short replay"), ReadOnly: true)) };
        if (loop.Modified.Count == 1 && _prefixStep is { } step &&
            args.Any(x => x.Strings?.Slice?.Input == step.Order.Input) && code[h].LoadsLocal &&
            loop.Modified.Contains((false, code[h].Local)) && h + 3 < t && IntLiteral(code[h + 1]) is > 0 &&
            code[h + 2].Code is Add or Add_ovf or Sub or Sub_ovf && code[h + 3].StoresLocal &&
            code[h + 3].Local == code[h].Local)
        {
            bool up = code[h + 2].Code is Add or Add_ovf;
            Val Progress(LoopFacts facts)
            {
                var cursor = facts.Head.Locals[code[h].Local];
                facts.Add(_s.Compare("bvule", up ? step.Low : step.NextHigh, cursor));
                facts.Add(_s.Compare("bvule", cursor, up ? step.NextLow : step.High));
                return _s.Resize(up ? _s.Binary("bvsub", step.NextLow, cursor) : cursor, 64, false);
            }
            return new() { [loop.Cut] = TrackScan(loop, new(Progress, ReadOnly: true)) };
        }
        if (loop.Modified.Count != 3 || b != t + 3 || code[b].Code is not (Blt or Blt_s) ||
            !code[t].LoadsLocal || !loop.Modified.Contains((false, code[t].Local)) ||
            ReadLoopLoad(f, code, t + 1) is not ({ Local: false, Field: null } word, { Kind: 't' }) ||
            args[word.Index].Span is not { } text || code[t + 2].Code is not (Call or Callvirt) ||
            world.Resolve(f.Method.M, MetadataTokens.EntityHandle(code[t + 2].Operand)).Key != "System.String::get_Length()Int32")
            return null;
        int rowList = Array.FindIndex(f.LocalSlots, slot => slot.Type == StringRows);
        if (rowList < 0 || _prefixOrders.LastOrDefault(p => p.Prefix.Mem == text.Mem &&
            p.Prefix.Start.Smt == text.Start.Smt) is not { } order) return null;
        int counter = code[t].Local;
        var edges = loop.Modified.Select(x => x.Slot).Where(i => i != counter).Order().ToArray();
        var rows = new LoopLoad(rowList, true);
        bool Ready(State s) => rows.Read(s).Table is { Region: >= 0 } list &&
            _sliceRows.ContainsKey(s.Mem[list.Region]);
        Val Generate(LoopFacts facts) => PrefixRowFacts(facts, order, text, counter, edges[0], edges[1],
            rows.Read(facts.Entry).Table!.Region);
        return new() { [loop.Cut] = TrackScan(loop, new(Generate, Applicable: Ready, CollectionDestinations: [rows])) };
    }

    Val PrefixRowFacts(LoopFacts facts, PrefixOrder order, SpanV text, int counter, int left, int right, int region)
    {
        var s = facts.Head;
        var depth = s.Locals[counter];
        var remaining = CounterFacts(facts, depth, text.Length, -1);
        var (low, high) = PrefixBlock(order, depth);
        facts.Add(_s.Compare("=", s.Locals[left], low));
        facts.Add(_s.Compare("=", s.Locals[right], high));
        if (facts.Assuming)
        {
            var (a, b) = PrefixBlock(order, _s.Binary("bvadd", depth, OneIndex));
            var more = _s.Compare("bvult", depth, text.Length);
            SortFact(more, _s.And(_s.Compare("bvule", low, a), _s.Compare("bvule", b, high)));
            SortFact(_s.And(more, _s.Compare("=", a, b)), _s.Compare("=", a, high));
            _prefixStep = new(order, text, depth, low, high, a, b);
            // The history is read-only. Each Add creates a fresh version.
            s.Mem = s.Mem.SetItem(region, SaveRows(new(depth, order)));
        }
        else
        {
            var rows = _sliceRows[s.Mem[region]];
            facts.Add(_s.Compare("=", rows.Count, depth));
            if (facts.BeforeStep is not { } before) facts.Add(_s.Compare("=", depth, ZeroIndex));
            else
            {
                facts.Add(_s.Compare("=", depth, _s.Binary("bvadd", before[counter], OneIndex)));
                facts.Add(rows.Last is { } last && ReferenceEquals(rows.History, order)
                    ? SameSlice(last, CappedSlice(order.Input, low, high, order.Limit)) : Cond.False);
            }
        }
        return remaining;
    }
}
