using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // Repeat is lazy. Keep its element and count until Concat consumes it.
    readonly Dictionary<string, (Val Item, Val Count)> _textRepeats = [];

    bool RepeatedTextMember(Callee c, string[] methods, State st, Frame f, int pc)
    {
        if (c.HasThis) return false;
        if (c.Key == Linq + "Repeat(!!0,Int32)" + LinqSource + "`1" && methods is ["String"] &&
            c.ReferencedAssembly == "System.Linq" && DefinedBy(c, "System.Linq") && !UsesZeroCore())
        {
            if (f.NoAlloc) throw new Unsupported("allocation checks on Enumerable.Repeat");
            var count = PopNumber(st);
            var item = PopNumber(st);
            NumericGuard(st, _s.Compare("bvsge", count, ZeroIndex), "repeats an element a negative number of times",
                f, pc, "System.ArgumentOutOfRangeException");
            string name = "textRepeat" + _textRepeats.Count;
            _textRepeats.Add(name, (item, count));
            st.Stack.Add(MakeTable(name, false, ref st.Mem));
            return true;
        }
        if (c.Key != "System.String::Concat(System.Collections.Generic.IEnumerable`1<String>)String" ||
            st.Stack[^1].Table is not { } values || !_textRepeats.TryGetValue(values.Version, out var repeat))
            return false;
        RequireFrameworkMember(c);
        if (f.NoAlloc) throw new Unsupported("allocation checks on repeated string concatenation");
        PopNumber(st);
        var (value, times) = repeat;
        if (value.IsNullLiteral || times.K == 0) st.Stack.Add(LiteralString(""));
        else
        {
            var text = Text(value, "repetition");
            Val length = _s.Ite(Smt.NullOf(value), ZeroIndex, text.Length);
            Val size = RepeatSize(times, length);
            StringThrows(st, _s.Compare("bvule", size, Smt.Const(StorageLimits.ConcatLimit(nativeWidth), 64)),
                "makes a string longer than .NET allows", f, pc);
            st.Stack.Add(StringFromBytes("repeated text", _s.Resize(size, 32, false), _s.MemFn(PeriodicByte(text, "a"))));
        }
        return true;
    }

    Val RepeatSize(Val count, Val width) =>
        _s.Binary("bvmul", _s.Resize(count, 64, false), _s.Resize(width, 64, false));

    // Positions are byte offsets, including the high byte of each code unit.
    // For an empty block no byte is in range and the remainder is never used.
    string PeriodicByte(SpanV text, string offset) =>
        $"({_constantMem[text.Mem]} (bvadd {text.Start.Smt} (bvurem {offset} {ScaledBytes(text.Length, 2).Smt})))";

    // The ordinary memory interpreter records an unconditional CopyTo from
    // immutable text. A later store or a merged path changes the version.
    sealed record TextCopy(string Previous, SpanV From, SpanV To);
    readonly Dictionary<string, TextCopy> _textCopies = [];
    readonly HashSet<int> _copyDestinations = [];
    bool _repeatedCopy;

    // Infer a counted loop carrying a write cursor. Argument order, helper
    // name and body are immaterial. Execution must produce exactly one copy
    // from the chosen source into the prior version at the prior cursor.
    Loop? RepeatedCopy(Frame f, List<Instruction> code, int b)
    {
        if (!f.LocalSlots.Any(x => x is { Type: "array", Elem: "Char" }) ||
            f.LocalRegion.Any(x => x >= 0) || f.ArgRegion.Any(x => x >= 0)) return null;
        int h = code.FindIndex(x => x.Pc == code[b].Target);
        if (h < 3 || code[h - 1].Code is not (Br or Br_s) ||
            !CountedLoop(f, code, h - 1, code[b], out int down) || down >= 0) return null;
        int t = code.FindIndex(x => x.Pc == code[h - 1].Target);
        if (t + 2 != b || ReadLoopLoad(f, code, t + 1) is not ({ Field: null } bound, var type) ||
            type != ScalarSlot("Int32")) return null;
        int i = code[t].Local;
        var loop = new Loop(code[h].Pc, code[h - 1], code[t].Pc, code[b].End, -1);
        if (code.Any(x => x != code[b] && x != code[h - 1] && x.Code.IsBranch() &&
            ControlFlow.EntersLoop(x.Target, loop.Header, loop.Test, loop.Exit))) return null;
        int buffer = -1;
        LoopLoad? source = null;
        for (int j = h; j < t - 4; j++)
        {
            var x = code[j];
            if (x.StoresLocal)
            {
                if (!BlockRules.LocalSlot(x.Local, f.LocalSlots.Length) ||
                    f.LocalSlots[x.Local] != ScalarSlot("Int32") || x.Local == i) return null;
                loop.Modified.Add((false, x.Local));
            }
            else if (ReadLoopLoad(f, code, j) is ({ Field: null } load, var slot))
            {
                if (slot is { Type: "array", Elem: "Char" } && load.Local) buffer = load.Index;
                else if (slot.Kind == 't') source = load;
            }
            else if (x.Code is not (Call or Callvirt or Nop)) return null;
        }
        if (buffer < 0 || source is not { } block || loop.Modified.Count != 1) return null;
        int cursor = loop.Modified.Single().Slot;
        loop.Modified.Add((false, i));
        if (bound.Local && loop.Modified.Contains((false, bound.Index))) return null;
        loop.Body.AddRange(code.GetRange(h, t - h));

        bool Ready(State s)
        {
            if (bound.Read(s).K is <= 8 || WholeArray(s.Locals[buffer]) is not int region ||
                _regions[region].ArrayOf != "Char" || block.Read(s).Span is not { ElemBytes: 2 } text ||
                !_stringMem.Contains(text.Mem)) return false;
            _repeatedCopy = true;
            return true;
        }
        string? headMemory = null;
        Val Generate(LoopFacts facts)
        {
            var entry = facts.Entry;
            var s = facts.Head;
            var dest = entry.Locals[buffer].Span!;
            var input = block.Read(entry);
            var text = input.Span!;
            var count = bound.Read(entry);
            var start = entry.Locals[cursor];
            var index = s.Locals[i];
            var written = s.Locals[cursor];
            Val Wide(Val x) => _s.Resize(x, 64, false);
            Val Add(Val a, Val b) => _s.Binary("bvadd", a, b);
            Cond Eq(Val a, Val b) => _s.Compare("=", a, b);
            Cond Le(Val a, Val b) => _s.Compare("bvule", a, b);
            var measure = CounterFacts(facts, index, count, -1);
            var end = Add(Wide(start), RepeatSize(count, text.Length));
            if (facts.Assuming)
            {
                // Invariant: cursor = start + index * width in mathematical
                // integers. Entry proves the fixed capacity bound. Every
                // prefix fits, including the next copy while index < count.
                facts.Add(Eq(Wide(written), Add(Wide(start), RepeatSize(index, text.Length))));
                facts.Add(Le(start, written));
                facts.Add(Le(written, dest.Length));
                facts.Add(_s.Or(_s.Not(Eq(index, count)), Eq(Wide(written), end)));
                facts.Add(_s.Or(Eq(index, count), Le(text.Length, _s.Binary("bvsub", dest.Length, written))));
                Val lo = ScaledBytes(start, 2), hi = ScaledBytes(written, 2);
                var old = MemoryVersion(entry.Mem, dest.Mem);
                string at = PeriodicByte(text, $"(bvsub a {lo.Smt})");
                headMemory = _s.MemFn($"(ite (and (bvule {lo.Smt} a) (bvult a {hi.Smt})) {at} ({old} a))");
                s.Mem = s.Mem.SetItem(dest.Mem, headMemory);
                _copyDestinations.Add(dest.Mem);
            }
            else if (facts.BeforeStep is not { } previous)
            {
                facts.Add(Eq(index, ZeroIndex));
                facts.Add(_s.Not(Smt.NullOf(input)));
                facts.Add(_s.Not(Smt.NullOf(entry.Locals[buffer])));
                facts.Add(_s.Compare("bvsge", count, ZeroIndex));
                facts.Add(Le(end, Wide(dest.Length)));
            }
            else
            {
                // These two recurrences establish the cursor invariant by
                // distributivity. A single aligned block extends the periodic
                // interval by exactly its period, leaving both sides intact.
                var before = previous[cursor];
                facts.Add(Eq(index, Add(previous[i], OneIndex)));
                facts.Add(Eq(Wide(written), Add(Wide(before), Wide(text.Length))));
                var after = MemoryVersion(s.Mem, dest.Mem);
                if (after == headMemory) facts.Add(Eq(text.Length, ZeroIndex));
                else if (_textCopies.TryGetValue(after, out var copy) && copy.Previous == headMemory &&
                    copy.From.Mem == text.Mem && copy.To.Mem == dest.Mem)
                {
                    facts.Add(Eq(copy.From.Start, text.Start));
                    facts.Add(Eq(copy.From.Length, text.Length));
                    facts.Add(Eq(copy.To.Start, ScaledBytes(before, 2)));
                }
                else throw new Unsupported("expected a single span copy at the write cursor");
            }
            return measure;
        }
        return TrackScan(loop, new(Generate, buffer, Ready, LocalDestination: true));
    }
}
