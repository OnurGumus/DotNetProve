sealed partial class Smt
{
    // Fixed-width integer sums form an additive group even on overflow.
    // Give the bit-blaster sufficient conditions for equality by cancelling
    // identical terms. Every substitution carries its own equality guard:
    // an earlier comparison is not necessarily true on this path.
    readonly Dictionary<string, string> _wordNames = new();
    readonly Dictionary<(string Memory, ulong Offset, int Width), string> _words = new();
    readonly Dictionary<string, (string Left, string Right, int Sign)> _sums = new();
    readonly Dictionary<string, List<(string Guard, string Value)>> _wordChoices = new();
    readonly Dictionary<string, (string Test, string Yes, string No)> _wordJoins = new();

    // Match a load to a full-width store in exactly this memory version.
    // Keep the equality as a guard so the byte model checks the substitution.
    readonly Dictionary<(string Memory, ulong Offset, int Width), string> _storedWords = new();
    public void StoreWord(string memory, ulong offset, Val bits) =>
        _storedWords[(memory, offset, bits.Width)] = bits.Smt;

    readonly HashSet<string> _originalWords = [];
    readonly HashSet<(int Region, ulong Offset, int Width)> _firstReads = [];

    public void JoinWords(string merged, Cond test, string left, string right)
        => _wordJoins[merged] = (test.Smt, left, right);

    // At a constant offset and width the same memory version always
    // supplies identical bytes. On a join the corresponding guard selects
    // those bytes, including a predecessor with no writes.
    public void RememberWord(string memory, ulong offset, Val read, int region)
    {
        var key = (memory, offset, read.Width);
        if (_words.TryGetValue(key, out string? earlier))
        {
            _wordNames[read.Smt] = earlier;
            return;
        }
        _words[key] = _wordNames[read.Smt] = read.Smt;
        // Prefer substituting a new field value in terms of older reads.
        // Never substitute away the first read of a field.
        if (_firstReads.Add((region, offset, read.Width))) _originalWords.Add(read.Smt);
        if (_storedWords.TryGetValue(key, out var stored))
            Choice(read.Smt, $"(= {read.Smt} {stored})", Word(stored));
        if (!_wordJoins.TryGetValue(memory, out var join)) return;
        if (_words.TryGetValue((join.Yes, offset, read.Width), out var yes))
            Choice(read.Smt, join.Test, yes);
        if (_words.TryGetValue((join.No, offset, read.Width), out var no))
            Choice(read.Smt, $"(not {join.Test})", no);
    }

    string Word(string term) => _wordNames.GetValueOrDefault(term, term);

    void Choice(string field, string guard, string value)
    {
        if (field == value || _originalWords.Contains(field)) return;
        if (!_wordChoices.TryGetValue(field, out var choices)) _wordChoices[field] = choices = [];
        if (choices.Count < 8 && !choices.Any(pair => pair.Value == value)) choices.Add((guard, value));
    }

    Cond FieldEquality(Val a, Val b, Cond exact)
    {
        if (_wordNames.TryGetValue(a.Smt, out var field))
            Choice(field, exact.Smt, Word(b.Smt));
        if (!_sums.ContainsKey(a.Smt) || !_sums.ContainsKey(b.Smt) || _wordChoices.Count == 0)
            return exact;

        var alternatives = new List<string>();
        // A search cutoff just leaves the original equality in place.
        int fuel = 4096;
        void Search(List<(string Name, int Sign)> terms, List<string> guards)
        {
            if (--fuel < 0 || alternatives.Count >= 64) return;
            // Normalize both sides on the same work list. Never use a
            // partial expansion if the size limit interrupts cancellation.
            var rest = new List<(string Name, int Sign)>();
            while (terms.Count > 0)
            {
                if (--fuel < 0) return;
                var (name, sign) = terms[^1];
                terms.RemoveAt(terms.Count - 1);
                if (_sums.TryGetValue(name, out var sum))
                {
                    terms.Add((sum.Left, sign));
                    terms.Add((sum.Right, sum.Sign * sign));
                }
                else if (!rest.Remove((Word(name), -sign))) rest.Add((Word(name), sign));
            }
            if (guards.Count != 0 && rest.Count <= 1)
            {
                if (rest.Count == 1)
                    guards = [.. guards, $"(= {rest[0].Name} (_ bv0 {a.Width}))"];
                alternatives.Add($"(and {string.Join(" ", guards)})");
                return;
            }
            if (guards.Count >= 10) return;
            for (int i = 0; i < rest.Count; i++)
            {
                var (name, sign) = rest[i];
                if (!_wordChoices.TryGetValue(name, out var choices)) continue;
                rest.RemoveAt(i);
                foreach (var (guard, value) in choices)
                    if (!guards.Contains(guard))
                        Search([.. rest, (value, sign)], [.. guards, guard]);
                return;
            }
        }
        Search([(b.Smt, -1), (a.Smt, 1)], []);
        return alternatives.Count == 0 ? exact : Name($"(or {exact.Smt} {string.Join(" ", alternatives)})");
    }
}
