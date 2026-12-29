sealed partial class Proof
{
    Val SearchIndex(SpanV source, SpanV? set, Val[] needles, bool backward, bool except, State st, Frame f, int pc)
    {
        if (_indices.Count != 0 || _mapping != 0)
            throw new Unsupported("a span search inside a repeated predicate");
        UseSpan(st, source, f.Method, pc);
        if (set != null) UseSpan(st, set, f.Method, pc);
        Cond Matches(Val i)
        {
            var item = ElementOf(st, source, i);
            Cond match = Cond.False;
            if (set != null)
                match = _s.Not(EachChar(set, ZeroIndex, set.Length, st, f, x => _s.Not(_s.Compare("=", x, item))));
            else
                foreach (var needle in needles)
                    match = _s.Or(match, _s.Compare("=", item, _s.Resize(needle, item.Width, false)));
            return except ? _s.Not(match) : match;
        }

        var result = _s.Fresh($"search_index{_sameSpans++}", 32);
        var missing = _s.Compare("=", result, Smt.Const(uint.MaxValue, 32));
        var hit = _s.And(_s.Compare("bvult", result, source.Length), Matches(result));
        // On a miss, -1 + 1 wraps to zero and both directions exclude the entire span.
        var lo = backward ? _s.Binary("bvadd", result, OneIndex) : ZeroIndex;
        var hi = backward ? source.Length : _s.Ite(missing, source.Length, result);
        var nearest = Quantify(lo, hi, st, f, false, false, (i, _) => _s.Not(Matches(i)));
        st.Path = _s.And(st.Path, _s.And(_s.Or(missing, hit), nearest));
        return result;
    }
}
