using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record Word(Val Start, Val End, Val Position, Cond Valid);
    sealed record Words(SpanV Text, Val Separator, Word Selected);
    Words? _words;
    sealed record LeftBoundary(SpanV Text, Val Separator, Val Position, Val Start, Cond Search);
    LeftBoundary? _leftBoundary;

    // A pair of ordinary character searches can identify a maximal run.
    // Keep both search conditions in the guard. The instructions may have
    // executed on different paths, and the selected character may be a separator.
    void ObserveSearch(SpanV text, Val separator, Val position, bool backward, Val boundary, Cond search, State st)
    {
        if (_words != null) return;
        if (backward)
        {
            _leftBoundary = new(text, separator, position, boundary, search);
            return;
        }
        if (_leftBoundary is not { } left || left.Text != text || left.Separator.Smt != separator.Smt ||
            left.Position.Smt != position.Smt) return;
        Cond inside = _s.And(_s.Compare("bvult", position, text.Length),
            _s.Not(_s.Compare("=", ElementOf(st, text, position), separator)));
        Cond bounds = _s.And(_s.Compare("bvule", left.Start, position), _s.Compare("bvult", position, boundary));
        Cond valid = _s.And(bounds, _s.And(inside, _s.And(left.Search, search)));
        _words = new(text, separator, new(left.Start, boundary, position, valid));
        if (_loopPrefixSites != null)
        {
            st.Path = _s.And(st.Path, _s.Compare("bvule", text.Length, Smt.Const(2, 32)));
            return;
        }
        // A nonempty run needs a separator before the next run, so the
        // suffix score is at most text.Length + 1, fitting in 31 bits.
        _s.Defs.Append("(declare-fun word_slots ((_ BitVec 32)) (_ BitVec 31))\n");
        _inferredOrderState.Add("word_slots");
    }

    // Score characters independently of the span copy. A non-separator
    // contributes one extra slot exactly when it starts a word.
    Val WordCost(State st, Words words, Val k)
    {
        Cond Separator(Val index) => _s.Compare("=", ElementOf(st, words.Text, index), words.Separator);
        var first = _s.Or(_s.Compare("=", k, ZeroIndex), Separator(_s.Binary("bvsub", k, OneIndex)));
        return _s.Ite(Separator(k), ZeroIndex, _s.Ite(first, Smt.Const(2, 32), OneIndex));
    }

    Val SuffixSlots(State st, Words words, Val from)
    {
        // Evaluate short known strings directly, including the two-character
        // retry. Neither case uses an abstract count as a witness.
        if (_loopPrefixSites != null || words.Text.Length.K <= 8)
        {
            Val total = ZeroIndex;
            for (ulong j = 0; j < (_loopPrefixSites != null ? 2UL : words.Text.Length.K!.Value); j++)
            {
                Val k = Smt.Const(j, 32);
                Cond inside = _s.And(_s.Compare("bvule", from, k), _s.Compare("bvult", k, words.Text.Length));
                total = _s.Binary("bvadd", total, _s.Ite(inside, WordCost(st, words, k), ZeroIndex));
            }
            return total;
        }
        return _s.Ite(_s.Compare("=", from, words.Text.Length), ZeroIndex,
            _s.Name($"((_ zero_extend 1) (word_slots {from.Smt}))", 32));
    }

    // A forward count from an arbitrary boundary can supply the offset
    // of a later copy. Check the accumulator against the same suffix sum
    // as the backwards scan. No method name or helper result is trusted.
    Dictionary<int, Loop>? SuffixCountScan(Frame f, Val[] args, List<Instruction> code, Words words)
    {
        if (ReadOnlyScan(code, x => x.Call is "System.String::get_Length()Int32" or
                "System.String::get_Chars(Int32)Char" && PureAnnotation(f.Method.M, x)) is not { } scan)
            return null;
        var (loop, t, b) = scan;
        int jump = code.IndexOf(loop.Measure), i = code[t].Local;
        if (jump < 2 || code[jump - 2].Argument < 0 || !code[jump - 1].StoresLocal ||
            code[jump - 1].Local != i || b != t + 3 || code[b].Code is not (Blt or Blt_s) ||
            code[t + 1].Argument < 0 || args[code[t + 1].Argument].Span != words.Text ||
            code[t + 2].Call != "System.String::get_Length()Int32" ||
            code.Skip(b + 1).ToArray() is not [{ LoadsLocal: true } result, { Code: Ret }] ||
            result.Local == i || loop.Modified.Count != 2 || !loop.Modified.Contains((false, result.Local)) ||
            !WritesOnlyInt32Locals(f, loop)) return null;

        Val Generate(LoopFacts facts)
        {
            var head = facts.Head;
            Val from = facts.Entry.Locals[i], k = head.Locals[i], count = head.Locals[result.Local];
            Val remaining = CounterFacts(facts, k, words.Text.Length, -1);
            Val Add(Val x, Val y) => _s.Binary("bvadd", x, y);
            Val Slots(Val at) => SuffixSlots(head, words, at);
            facts.Add(_s.Compare("bvule", from, k));
            Val processed = _s.Binary("bvsub", k, from);
            facts.Add(_s.Compare("bvule", count, Add(processed, processed)));
            facts.Add(_s.Compare("=", Add(count, Slots(k)), Slots(from)));
            if (facts.Assuming)
                facts.Add(_s.Or(_s.Compare("=", k, words.Text.Length),
                    _s.Compare("=", Slots(k), Add(Slots(Add(k, OneIndex)), WordCost(head, words, k)))));
            return remaining;
        }
        return new() { [loop.Cut] = InferReadOnly(loop, new(Generate, ReadOnly: true)) };
    }

    // A backwards scan maintains a pending run ending at end, and writes
    // completed runs to a char buffer starting at written. Identify the
    // locals by their uses, then check the real control flow and all stores.
    Dictionary<int, Loop>? WordScan(Frame f, Val[] args)
    {
        if (_words is not { Selected: { } word } words || Bound != null ||
            !args.Any(a => a.Span == words.Text) || f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0) ||
            Instructions(f, true, forwardSwitches: true) is not { } code || code.Any(x => x.SwitchTargets != null))
            return null;
        int b = code.FindIndex(x => x.Target >= 0 && x.Target <= x.Pc);
        if (b < 3) return null;
        if (code[b].Code is Blt or Blt_s) return SuffixCountScan(f, args, code, words);
        if (code[b].Code is not (Bgt or Bgt_s)) return null;
        int h = code.FindIndex(x => x.Pc == code[b].Target), t = b - 2;
        if (h < 1 || t <= h || code[h - 1] is not { Code: Br or Br_s } enter ||
            enter.Target != code[t].Pc || !CountedLoop(f, code, h - 1, code[b], out int i) || i < 0) return null;
        var loop = new Loop(enter.End, enter, enter.Target, code[b].End, -1);
        if (code.Any(x => x.Code.IsBranch() && x != code[b] && (x.Target <= x.Pc ||
            (x.Pc < loop.Header || x.Pc >= loop.Exit) && ControlFlow.EntersLoop(x.Target, loop.Header, loop.Test, loop.Exit))))
            return null;

        var temps = TemporaryRefs(f, code);
        loop.Body.AddRange(code.GetRange(h, t - h));
        int end = -1, written = -1, buffer = -1;
        for (int j = h; j < t; j++)
        {
            var x = code[j];
            if (x.StoresLocal)
            {
                if (!temps.Contains(x.Local)) loop.Modified.Add((false, x.Local));
                if (code[j - 1].LoadsLocal && code[j - 1].Local == i) end = x.Local;
            }
            else if (x.LoadsLocal && f.LocalSlots[x.Local] is { Type: "array", Elem: "Char" } &&
                code[j + 1].LoadsLocal)
                (buffer, written) = (x.Local, code[j + 1].Local);
            else if (x.Code.IsBranch())
            {
                if (x.Target > loop.Test) return null;
            }
            else if (x.Code is Ldloca or Ldloca_s)
            {
                if (!temps.Contains(x.Local)) return null;
            }
            else if (x.Code is ILOpCode.Call or Callvirt)
            {
                // In particular, never treat a span constructor writing
                // through a local address as a read of a temporary.
                if (x.Call is not ("System.String::get_Chars(Int32)Char" or ArrayAsSpanTail) &&
                    x.Call?.StartsWith("System.MemoryExtensions::AsSpan(String,", StringComparison.Ordinal) != true &&
                    x.Call?.StartsWith("System.ReadOnlySpan`1::CopyTo(", StringComparison.Ordinal) != true)
                    return null;
            }
            else if (!x.LoadsLocal && x.Argument < 0 && IntLiteral(x) == null &&
                x.Code is not (Add or Sub or Add_ovf or Sub_ovf or Dup or Stelem_i2 or Nop))
                return null;
        }
        if (buffer < 0 || !WritesOnlyInt32Locals(f, loop) || !loop.Modified.Contains((false, i)) ||
            !loop.Modified.Contains((false, end)) || !loop.Modified.Contains((false, written))) return null;
        bool Applicable(State st) => WholeArray(st.Locals[buffer]) != null;
        // Retain only the previous destination cursor for the byte-offset
        // lemma, and only across the step of the same induction.
        State? entry = null;
        Val? before = null;
        Val Generate(LoopFacts facts)
        {
            if (facts.Assuming)
            {
                entry = facts.Entry;
                before = facts.Head.Locals[written];
            }
            return WordFacts(facts, words, word, i, end, written, buffer,
                !facts.Assuming && ReferenceEquals(entry, facts.Entry) ? before : null);
        }
        return new() { [loop.Cut] = InferReadOnly(loop, new(Generate, buffer, Applicable, LocalDestination: true)) };
    }

    Val WordFacts(LoopFacts facts, Words words, Word word, int cursor, int limit, int output, int destination, Val? before)
    {
        State head = facts.Head;
        Val i = head.Locals[cursor], end = head.Locals[limit], written = head.Locals[output];
        var buffer = head.Locals[destination].Span!;
        var text = words.Text;
        Val Add(Val a, Val b) => _s.Binary("bvadd", a, b);
        Val Sub(Val a, Val b) => _s.Binary("bvsub", a, b);
        Val Prev(Val k) => Sub(k, OneIndex);
        Cond Eq(Val a, Val b) => _s.Compare("=", a, b);
        Cond Le(Val a, Val b) => _s.Compare("bvule", a, b);
        Cond Space(SpanV s, Val k) => Eq(facts.At(head, s, k), words.Separator);
        Val Slots(Val k) => SuffixSlots(head, words, k);

        Val measure = CounterFacts(facts, i, text.Length, cursor);
        facts.Add(_s.And(Le(i, end), Le(end, text.Length)));
        Cond boundary = _s.Or(Eq(i, ZeroIndex), Space(text, Prev(i)));
        facts.Add(_s.Or(Eq(i, end), _s.Not(boundary)));
        Val extra = _s.FromCond(_s.And(Eq(i, end), boundary));
        facts.Add(Le(written, Add(Sub(text.Length, end), extra)));
        facts.Add(Eq(Slots(i), Add(written, Sub(end, i))));
        facts.Add(_s.Or(Eq(written, ZeroIndex), Space(buffer, Prev(written))));

        // While crossing this word, its output start stays fixed. After
        // the copy, later writes must preserve its separator and character.
        Val offset = Slots(word.End), at = Add(offset, Sub(word.Position, word.Start));
        void When(Cond reached, Cond fact) => facts.Add(_s.Or(_s.Not(_s.And(word.Valid, reached)), fact));
        When(Le(i, word.End), Le(offset, written));
        When(_s.And(Le(i, word.End), _s.Not(Le(i, word.Start))), _s.And(Eq(end, word.End), Eq(written, offset)));
        if (before != null)
        {
            // Separate the iteration that copies the selected run from
            // subsequent appends. A later append cannot shrink the prefix.
            When(Eq(i, word.Start), Eq(offset, before));
            When(Eq(i, word.Start), Eq(written, Add(Add(offset, Sub(word.End, word.Start)), OneIndex)));
            When(_s.Compare("bvult", i, word.Start), Le(before, written));
        }
        When(Le(i, word.Start), _s.Compare("bvult", Add(at, OneIndex), written));
        When(Le(i, word.Start), _s.Or(Eq(offset, ZeroIndex), Space(buffer, Prev(offset))));
        if (before != null)
        {
            // Span.CopyTo uses byte offsets. Prove the address calculation
            // separately from the equality of the two character reads.
            Val Bytes(Val index) => ScaledBytes(index, 2);
            Val relative = Sub(Bytes(at), Bytes(before));
            When(Eq(i, word.Start), Eq(Add(Bytes(i), relative), Bytes(word.Position)));
        }
        When(Le(i, word.Start), Eq(facts.At(head, buffer, at), facts.At(head, text, word.Position)));

        if (facts.Assuming)
        {
            Val k = Prev(i);
            // Instantiate the selected word's universal non-separator
            // predicate at the only two positions read by this step.
            foreach (Val pos in new[] { k, Prev(k) })
            {
                Cond inside = _s.And(Le(word.Start, pos), _s.Not(Le(word.End, pos)));
                head.Path = _s.And(head.Path, _s.Or(_s.Not(_s.And(word.Valid, inside)), _s.Not(Space(text, pos))));
            }
            // The independent suffix definition has a base at text.Length
            // and only one step is needed on the nonempty path.
            head.Path = _s.And(head.Path, _s.Or(Eq(i, ZeroIndex),
                Eq(Slots(k), Add(Slots(i), WordCost(head, words, k)))));
        }
        return measure;
    }
}
