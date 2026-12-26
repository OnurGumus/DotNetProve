sealed partial class Proof
{
    const string ReadOnlySpanCountAny =
        "System.MemoryExtensions::CountAny(System.ReadOnlySpan`1<!!0>,System.ReadOnlySpan`1<!!0>)Int32`1";

    // Count matching positions once, even if the set repeats a character.
    Func<Val, Val> CharacterWeight(string set)
    {
        char[] letters = set.Distinct().ToArray();
        return c =>
        {
            Cond match = Cond.False;
            foreach (char letter in letters)
                match = _s.Or(match, _s.Compare("=", c, Smt.Const(letter, 16)));
            return _s.FromCond(match);
        };
    }

    readonly Dictionary<SpanV, (SpanV Text, Val Start, bool Tail)> _textSlices = new();
    sealed record CharacterCount(SpanV Text, string Memory, string Name, Func<Val, Val> Weight);
    readonly Dictionary<(SpanV, string, string), CharacterCount> _characterCounts = new();
    sealed record CharacterObservation(CharacterCount Counts, Val Boundary, Val Count);
    CharacterObservation? _prefixHits, _suffixHits;

    Val ExactCharacterCount(State st, SpanV text, Func<Val, Val> weight, Val end, ulong limit)
    {
        Val total = ZeroIndex;
        for (ulong j = 0; j < limit; j++)
        {
            Val k = Smt.Const(j, 32);
            Val hit = weight(ElementOf(st, text, k));
            total = _s.Binary("bvadd", total, _s.Ite(_s.Compare("bvult", k, end), hit, ZeroIndex));
        }
        return total;
    }

    // P(k) counts hits strictly before k. Bound the abstract value by k,
    // which also fixes P(0). A concrete retry evaluates every position.
    Val CharacterPrefix(State st, CharacterCount counts, Val end)
    {
        if (counts.Text.Length.K is <= ExactItems and ulong n)
            return ExactCharacterCount(st, counts.Text, counts.Weight, end, n);
        if (_loopPrefixSites != null)
            return ExactCharacterCount(st, counts.Text, counts.Weight, end, 2);
        Val raw = _s.Name($"({counts.Name} {end.Smt})", 32);
        return _s.Ite(_s.Compare("bvule", raw, end), raw, ZeroIndex);
    }

    Val CountCharacters(State st, Val input, Val values, Frame f, int pc)
    {
        if (input.Span is not { ElemBytes: 2 } span || values.Span is not { ElemBytes: 2 } set ||
            LiteralText(values) is not string letters || MemoryVersion(st.Mem, set.Mem) != Initial(set.Mem))
            throw new Unsupported("CountAny requires a literal character set");
        UseSpan(st, span, f.Method, pc);
        UseSpan(st, set, f.Method, pc);
        if (letters.Length == 0) return ZeroIndex;
        if (span.Length.K is <= ExactItems and ulong n)
            return ExactCharacterCount(st, span, CharacterWeight(letters), span.Length, n);

        bool sliced = _textSlices.TryGetValue(span, out var slice);
        SpanV text = sliced ? slice.Text : span;
        Val start = sliced ? slice.Start : ZeroIndex;
        Val end = sliced && slice.Tail ? text.Length : _s.Binary("bvadd", start, span.Length);
        // A symbolic offset inside a quantified predicate can vary with
        // its index. Only share P when the offset is part of the query.
        if (_indices.Count != 0 && text.Start.K == null)
            throw new Unsupported("CountAny on a quantified span with a variable origin");
        string memory = MemoryVersion(st.Mem, text.Mem);
        string alphabet = new(letters.Distinct().Order().ToArray());
        if (!_characterCounts.TryGetValue((text, memory, alphabet), out var counts))
        {
            string name = "char_count_" + _characterCounts.Count;
            counts = new(text, memory, name, CharacterWeight(alphabet));
            _characterCounts.Add((text, memory, alphabet), counts);
            if (_loopPrefixSites == null && text.Length.K is not <= ExactItems)
            {
                RequireExactWitness("character counts");
                _s.Defs.Append($"(declare-fun {name} ((_ BitVec 32)) (_ BitVec 32))\n");
                _inferredOrderState.Add(name);
            }
        }
        // The retry can only refute a claim. Restrict every path reaching
        // this count, even if a different path already registered P.
        if (_loopPrefixSites != null && text.Length.K is not <= ExactItems)
            st.Path = _s.And(st.Path, _s.Compare("bvule", text.Length, Smt.Const(2, 32)));
        Val result = CharacterPrefix(st, counts, end);
        if (start.K != 0)
        {
            Val delta = _s.Binary("bvsub", result, CharacterPrefix(st, counts, start));
            result = _s.Ite(_s.Compare("bvule", delta, span.Length), delta, ZeroIndex);
        }
        if (sliced && _indices.Count == 0 && f.Method == _self)
        {
            if (slice.Tail) _suffixHits = new(counts, start, result);
            else if (start.K == 0) _prefixHits = new(counts, end, result);
        }
        return result;
    }
}
