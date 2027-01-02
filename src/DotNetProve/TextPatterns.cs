using System.Collections.Immutable;
using System.Text.RegularExpressions;

// A run of Min to Max (-1: no limit) characters, each from Set.
sealed record PatternRun((int From, int To)[] Set, int Min, int Max)
{
    public bool Fixed => Min == Max;
}

sealed record TextPattern(ImmutableArray<PatternRun> Runs, bool AtStart, bool AtEnd, bool BeforeNewline);

sealed partial class Proof
{
    const string PatternMatch = "System.Text.RegularExpressions.Regex::IsMatch(String,String)Boolean";
    const string PatternMatchWith = "System.Text.RegularExpressions.Regex::IsMatch(String,String,System.Text.RegularExpressions.RegexOptions)Boolean";
    const int MaxPatternCharacters = 64;
    readonly Dictionary<string, string> _characterSets = new();

    bool MatchesPattern(Callee call, State st, Frame f, int pc)
    {
        var stack = st.Stack;
        if (_indices.Count != 0 || _mapping != 0 || _constructing != 0 || f.NoAlloc)
            throw new Unsupported("Regex.IsMatch in a repeated predicate, constructor or allocation check");
        Val Pop() { var v = stack[^1]; stack.RemoveAt(stack.Count - 1); return v; }
        var options = RegexOptions.None;
        if (call.Key == PatternMatchWith)
        {
            const RegexOptions allowed = RegexOptions.CultureInvariant | RegexOptions.IgnoreCase | RegexOptions.Singleline |
                RegexOptions.ExplicitCapture | RegexOptions.Compiled;
            if (Pop().K is not ulong flags || (flags & ~(ulong)allowed) != 0) throw new Unsupported("unsupported Regex.IsMatch options");
            options = (RegexOptions)flags;
            if (options.HasFlag(RegexOptions.IgnoreCase) && !options.HasFlag(RegexOptions.CultureInvariant))
                throw new Unsupported("Regex.IsMatch with IgnoreCase needs RegexOptions.CultureInvariant");
        }
        Val written = Pop(), input = Pop();
        // .NET reads the pattern before it looks at the input.
        if (written.IsNullLiteral)
        {
            StringThrows(st, Cond.False, "null pattern in Regex.IsMatch", f, pc, "System.ArgumentNullException");
            return true;
        }
        string text = LiteralText(written) ?? throw new Unsupported("Regex.IsMatch requires a literal pattern");
        TextPattern pattern;
        try { pattern = ReadPattern(text, options); }
        catch (RegexParseException e)
        {
            StringThrows(st, Cond.False, "invalid pattern in Regex.IsMatch", f, pc, e.GetType().FullName!);
            return true;
        }
        StringThrows(st, _s.Not(Smt.NullOf(input)), "Regex.IsMatch with null input", f, pc, "System.ArgumentNullException");
        if (Smt.NullOf(input).K == true) return true;
        RuntimeContract(f, st, pc, "regex", "Regex.IsMatch contract", "Assumes the match finishes within the configured timeout.");
        var source = Text(input, "Regex.IsMatch");
        Val end = source.Length;
        Cond found;
        if (pattern.AtEnd && pattern.BeforeNewline)
        {
            // $ also matches just before one final newline. When no run
            // accepts a newline, a final one can only be that one.
            Val shorter = _s.Binary("bvsub", end, OneIndex);
            Cond newline = _s.And(_s.NonZero(end), _s.Compare("=", CharacterAt(st, source, shorter), Smt.Const('\n', 32)));
            found = pattern.Runs.All(r => !r.Set.Any(s => s.From <= '\n' && s.To >= '\n'))
                ? MatchUpTo(pattern, source, _s.Ite(newline, shorter, end), st, f)
                : _s.Or(MatchUpTo(pattern, source, end, st, f), _s.And(newline, MatchUpTo(pattern, source, shorter, st, f)));
        }
        else found = MatchUpTo(pattern, source, end, st, f);
        stack.Add(_s.FromCond(found));
        return true;
    }

    Val CharacterAt(State st, SpanV text, Val index) => _s.Resize(ElementOf(st, text, index), 32, false);

    // Whether the pattern matches text[0..end), with its anchors at the ends.
    Cond MatchUpTo(TextPattern pattern, SpanV text, Val end, State st, Frame f)
    {
        var runs = pattern.Runs.ToList();
        // A run at an open end can always stop at its shortest match.
        if (!pattern.AtEnd)
            for (int k = runs.Count - 1; k >= 0 && !runs[k].Fixed; k--)
            {
                runs[k] = runs[k] with { Max = runs[k].Min };
                if (runs[k].Min != 0) break;
            }
        if (!pattern.AtStart)
            for (int k = 0; k < runs.Count && !runs[k].Fixed; k++)
            {
                runs[k] = runs[k] with { Max = runs[k].Min };
                if (runs[k].Min != 0) break;
            }
        foreach (var used in runs)
            if (used.Set.Length != 0) SetName(used.Set);
        int open = runs.FindIndex(r => !r.Fixed);
        if (open >= 0 && (runs.FindLastIndex(r => !r.Fixed) != open || !pattern.AtStart || !pattern.AtEnd))
            throw new Unsupported("Regex.IsMatch with more than one repetition of unknown length, or one in the middle of an unanchored pattern");
        static List<(int From, int To)[]> Spread(IEnumerable<PatternRun> fixedRuns) =>
            fixedRuns.SelectMany(r => Enumerable.Repeat(r.Set, r.Min)).ToList();
        var before = Spread(open < 0 ? runs : runs.Take(open));
        var after = Spread(open < 0 ? [] : runs.Skip(open + 1));
        if (before.Count + after.Count > MaxPatternCharacters) throw new Unsupported("a long pattern in Regex.IsMatch");
        Val Count(int n) => Smt.Const((ulong)n, 32);
        // Z3 finds example texts far more often from "not empty" than from
        // a signed comparison with one.
        Cond AtLeast(int n) => n == 0 ? Cond.True : n == 1 ? _s.NonZero(end) : _s.Compare("bvsge", end, Count(n));
        Cond Here(List<(int From, int To)[]> sets, Val start)
        {
            Cond all = Cond.True;
            for (int k = 0; k < sets.Count; k++)
                all = _s.And(all, InSet(CharacterAt(st, text, _s.Binary("bvadd", start, Count(k))), sets[k]));
            return all;
        }
        if (open < 0)
        {
            Cond enough = AtLeast(before.Count);
            if (pattern.AtStart)
                return _s.And(pattern.AtEnd ? _s.Compare("=", end, Count(before.Count)) : enough, Here(before, ZeroIndex));
            Val last = _s.Binary("bvsub", end, Count(before.Count));
            if (pattern.AtEnd) return _s.And(enough, Here(before, last));
            if (before.Count == 0) return Cond.True;
            return _s.And(enough, Quantify(ZeroIndex, _s.Binary("bvadd", last, OneIndex), st, f, true, false, (i, _) => Here(before, i)));
        }
        var run = runs[open];
        int outside = before.Count + after.Count;
        Val tail = after.Count == 0 ? end : _s.Binary("bvsub", end, Count(after.Count));
        Cond length = AtLeast(outside + run.Min);
        if (run.Max >= 0) length = _s.And(length, _s.Compare("bvsle", end, Count(outside + run.Max)));
        Cond middle = Quantify(Count(before.Count), tail, st, f, false, false, (i, _) => InSet(CharacterAt(st, text, i), run.Set));
        return _s.And(_s.And(length, _s.And(Here(before, ZeroIndex), Here(after, tail))), middle);
    }

    Cond InSet(Val c, (int From, int To)[] set) =>
        set.Length == 0 ? Cond.False : new($"({SetName(set)} {c.Smt})", null);

    // Large sets such as \w have hundreds of ranges. Define each set once,
    // before any quantifier that tests it.
    string SetName((int From, int To)[] set)
    {
        string key = string.Join(",", set);
        if (_characterSets.TryGetValue(key, out string? name)) return name;
        _characterSets.Add(key, name = $"charSet{_characterSets.Count}");
        // Split by halves so each test descends instead of scanning.
        string Within(int lo, int hi)
        {
            if (hi - lo == 1)
                return $"(and (bvuge c (_ bv{set[lo].From} 32)) (bvule c (_ bv{set[lo].To} 32)))";
            int mid = (lo + hi) / 2;
            return $"(ite (bvult c (_ bv{set[mid].From} 32)) {Within(lo, mid)} {Within(mid, hi)})";
        }
        _s.Defs.Append($"(define-fun {name} ((c (_ BitVec 32))) Bool {Within(0, set.Length)})\n");
        return name;
    }

    // Literal characters, classes and escapes, each with an optional count,
    // between optional anchors. Everything else is left unmodelled.
    static TextPattern ReadPattern(string text, RegexOptions options)
    {
        // Reject what .NET rejects, before looking at the structure.
        _ = new Regex(text, options & ~RegexOptions.Compiled, Regex.InfiniteMatchTimeout);
        static Unsupported No(string what) => new($"{what} in a Regex.IsMatch pattern");
        int at = 0;
        bool start = false, end = false, newline = false;
        if (text.StartsWith('^')) (start, at) = (true, 1);
        else if (text.StartsWith(@"\A", StringComparison.Ordinal)) (start, at) = (true, 2);
        var runs = new List<PatternRun>();
        while (at < text.Length)
        {
            string rest = text[at..];
            if (rest is "$" or @"\Z") { (end, newline, at) = (true, true, text.Length); break; }
            if (rest == @"\z") { (end, at) = (true, text.Length); break; }
            int from = at;
            char c = text[at++];
            if (c == '\\')
            {
                char e = at < text.Length ? text[at++] : throw No("an unfinished escape");
                // Only single characters and the common classes.
                if (!"dDwWsStnrfv0".Contains(e) && char.IsAsciiLetterOrDigit(e) || e == '0') throw No($@"\{e}");
            }
            else if (c == '[')
            {
                if (at < text.Length && text[at] == '^') at++;
                if (at < text.Length && text[at] == ']') at++;
                while (at < text.Length && text[at] != ']')
                {
                    if (text[at] == '[') throw No("a nested class");
                    at += text[at] == '\\' ? 2 : 1;
                }
                at++;
            }
            else if ("(|)".Contains(c)) throw No("a group or alternative");
            else if ("^$*+?{".Contains(c)) throw No($"'{c}' at this place");
            string one = text[from..at];
            int min = 1, max = 1;
            if (at < text.Length)
            {
                var count = Regex.Match(text[at..], @"\A(?:([*+?])|\{([0-9]{1,4})(?:(,)([0-9]{1,4})?)?\})\??");
                if (count.Success)
                {
                    at += count.Length;
                    if (count.Groups[1].Success)
                        (min, max) = count.Value[0] switch { '*' => (0, -1), '+' => (1, -1), _ => (0, 1) };
                    else
                    {
                        min = int.Parse(count.Groups[2].Value, System.Globalization.CultureInfo.InvariantCulture);
                        max = count.Groups[4].Success ? int.Parse(count.Groups[4].Value, System.Globalization.CultureInfo.InvariantCulture)
                            : count.Groups[3].Success ? -1 : min;
                    }
                }
                else if (text[at] == '{') throw No("'{'");
            }
            runs.Add(new(Characters(one, options), min, max));
        }
        return new([.. runs], start, end, newline);
    }

    static readonly System.Collections.Concurrent.ConcurrentDictionary<(string, RegexOptions), (int From, int To)[]> s_characters = new();

    // Ask .NET itself which UTF-16 units one piece of a pattern accepts.
    static (int From, int To)[] Characters(string one, RegexOptions options) =>
        s_characters.GetOrAdd((one, options), key =>
        {
            var test = new Regex($@"\A(?:{key.Item1})\z", key.Item2 & ~RegexOptions.Compiled, Regex.InfiniteMatchTimeout);
            var ranges = new List<(int From, int To)>();
            Span<char> unit = stackalloc char[1];
            for (int c = 0; c <= char.MaxValue; c++)
            {
                unit[0] = (char)c;
                if (!test.IsMatch(unit)) continue;
                if (ranges.Count > 0 && ranges[^1].To == c - 1) ranges[^1] = (ranges[^1].From, c);
                else ranges.Add((c, c));
            }
            return [.. ranges];
        });
}
