using System.Text;

// A null Length denotes a list, whose Count lives at offset zero.
// An array of unknown origin can alias other inputs. Only its immutable
// length is available, and its Region is -1.
sealed record StringSequence(int Region, Val? Length, OrdinalSlice? Slice = null);
sealed record OrdinalSlice(StringSequence Input, Val Start, Val Count);

sealed partial class Proof
{
    const string StringList = ListPrefix + "String>";
    const int StringIdBytes = sizeof(int);
    int StringStride => StorageLayout.SequenceStride(nativeWidth, 't', StringIdBytes);

    // Every slot after the count holds a string id, as in a field. Keeping
    // the same offsets lets ToArray snapshot the current memory function
    // in a separate region. Later stores change only one of the two.
    Val NewStrings(State st, Val? length, string memory)
    {
        int region = _regions.Count;
        if (length is not null) StartArray(st, region, length, StringStride);
        Val size = length is null ? Smt.Const(4 + StringIdBytes * MaxArrayLength, 64) : StringOffset(length);
        _regions.Add(new(length is null ? "new List<string>" : "new string[]", size, Logical: true));
        st.Mem = st.Mem.SetItem(region, memory);
        return new Val("strings", 0, null) { Strings = new(region, length) };
    }

    Val StringOffset(Val index) => _s.Binary("bvadd", Smt.Const(4, 64),
        _s.Binary("bvmul", _s.Resize(index, 64, false), Smt.Const(StringIdBytes, 64)));

    Val UnknownStringArray(string name, Cond? nil)
    {
        Val length = _s.Fresh(name + "_len", 32);
        BoundArrayLength(length, StringStride);
        return new Val("strings", 0, null, Null: nil) { Strings = new(-1, length) };
    }

    sealed record SplitResult(Val Input, Val Separator, Val Length, string Memory, Cond Path, string? FirstMemory)
    {
        public string Dependencies => $"{Input.Span!.Id?.Smt} {Separator.Smt} {Path.Smt}";
    }
    readonly Dictionary<int, SplitResult> _splits = new();
    readonly Dictionary<Val, Val> _splitSeparators = new();
    int _splitFacts;

    Val SplitText(Val input, SpanV text, Val argument, State st, Frame f, int pc)
    {
        if (_indices.Count != 0 || _mapping != 0 || _constructing != 0 || _rules != null || _machine != null)
            throw new Unsupported("String.Split in a repeated predicate, constructor, decision table or state machine");
        Allocates(st, "calls System.String::Split", f, pc, Cond.False);
        // Narrowing a symbolic IL argument creates a fresh SMT name.
        // Reuse it so repeated calls recognise the same separator.
        if (!_splitSeparators.TryGetValue(argument, out var separator))
            _splitSeparators.Add(argument, separator = _s.Resize(argument, 16, false));
        if (separator.K is ulong ch && LiteralText(input) is { Length: <= 64 } literal)
        {
            string[] parts = literal.Split((char)ch);
            var array = NewStrings(st, Smt.Const((ulong)parts.Length, 32), ZeroMem());
            for (int i = 0; i < parts.Length; i++)
                StringElement(st, f, pc, array, Smt.Const((ulong)i, 32), ComputedLiteral(parts[i]));
            return array;
        }

        // With empty entries retained there is one more part than separators.
        // The largest .NET string plus one fits in a 32-bit unsigned length.
        StringFns();
        string name = $"split{_splits.Count}";
        // Repeat the partition, never the mutable array. Compare text
        // classes at reads so this does not equate string identities.
        var prior = _splits.Values.FirstOrDefault(s => s.Input.Span == text && s.Separator == separator);
        Val length = _s.Fresh(name + "_len", 32);
        if (prior != null)
            _s.Defs.Append($"(assert (= {length.Smt} {prior.Length.Smt}))\n");
        else
            _s.Defs.Append($"(assert (and (bvugt {length.Smt} #x00000000) (bvule (bvsub {length.Smt} #x00000001) {text.Length.Smt})))\n");
        Cond path = st.Path;
        // Avoid making every later path depend on the split count when
        // even the longest string of separators fits in one array.
        if ((StorageLimits.MaxStringLength + 1) * (ulong)StringStride > MaxPayload())
            CheckPayload(st, length, StringStride, f.Method, pc);
        string memory = _s.FreshMem(name + "_mem");
        _transformIds.Add(memory);
        var result = NewStrings(st, length, memory);
        var split = new SplitResult(input, separator, length, memory, path, prior?.FirstMemory ?? prior?.Memory);
        _splits.Add(result.Strings!.Region, split);
        return result;
    }

    // A guard can fix the text before or after the split. Wait until
    // interpretation has collected literals from both sides of the call.
    void ConstrainSplitLiterals()
    {
        foreach (var split in _splits.Values)
        {
            if (split.Separator.K is not ulong c || SplitSource(split) is not string source) continue;
            foreach (string value in SplitLiterals())
            {
                _s.Defs.Append($"(assert (=> (and {split.Path.Smt}");
                ExactText(_s.Defs, source, value);
                _s.Defs.Append(')');
                ExactPartition(_s.Defs, split, value, (char)c);
                _s.Defs.Append("))\n");
            }
        }
    }

    IEnumerable<string> SplitLiterals() => _strings.Keys.Where(t => t.Length <= 64).Take(16);

    string? SplitSource(SplitResult split) =>
        split.Input.Span?.Id?.Smt is string source && _stringsOf.TryGetValue(source, out var original)
            && original.Span == split.Input.Span ? source : null;

    // Pin the initial slots, even after a store to the array.
    static void ExactPartition(StringBuilder facts, SplitResult split, string text, char separator)
    {
        string[] parts = text.Split(separator);
        facts.Append($" (and (= {split.Length.Smt} (_ bv{parts.Length} 32))");
        for (int i = 0; i < parts.Length; i++)
        {
            string bytes = string.Join(" ", Enumerable.Range(0, StringIdBytes).Reverse()
                .Select(b => $"({split.Memory} (_ bv{4 + StringIdBytes * i + b} 64))"));
            string id = $"(concat {bytes})";
            facts.Append($" (not (= {id} #x00000000))");
            ExactText(facts, id, parts[i]);
        }
        facts.Append(')');
    }

    // A split count and the initial memory are fresh symbols. Follow the
    // input and separator back through earlier splits too, even when a
    // read of slot zero needed no bounds check.
    IEnumerable<SplitResult> RelevantSplits(string quantified, string question)
    {
        foreach (var split in _splits.Values.Reverse())
            if (ExpressionReach(quantified, [split.Length.Smt, split.Memory], includeAssertions: false)(question))
            {
                yield return split;
                question += " " + split.Dependencies;
            }
    }

    // Each implication holds for every execution. Requiring one of the
    // inputs to match is a separate restriction, valid only for witnesses.
    string SplitSamples(SplitResult split, StringBuilder facts, List<string> examples)
    {
        var choices = new StringBuilder($"(or (not {split.Path.Smt})");
        string? literal = LiteralText(split.Input);
        string? source = SplitSource(split);
        if (literal is { Length: > 64 } || literal == null && source == null)
            return $"(not {split.Path.Smt})";

        char separator = (char)(split.Separator.K ?? '.');
        var samples = new HashSet<string> { "", "a", $"{separator}", $"a{separator}b", $"a{separator}{separator}b" };
        foreach (var other in _splits.Values.Take(8))
            if (other.Separator.K is ulong c) samples.Add($"a{(char)c}b");
        // Include the domain selected by guards such as s == "X.Y".
        samples.UnionWith(SplitLiterals());
        if (literal != null) samples = [literal];
        foreach (string text in samples)
        {
            IEnumerable<char> separators = split.Separator.K == null
                ? text.Prepend(separator).Distinct().Take(8) : [separator];
            foreach (char ch in separators)
            {
                if (examples.Count >= 64) return choices.Append(')').ToString();
                int n = examples.Count;
                examples.Add(text);
                facts.Append($"(define-fun sample{n} () Bool (and {split.Path.Smt} (= {split.Separator.Smt} (_ bv{(int)ch} 16))");
                if (literal == null) ExactText(facts, source!, text);
                facts.Append($"))\n(define-fun sampleInput{n} () (_ BitVec 32) (ite sample{n} {source ?? "#x00000000"} #x00000000))\n");
                choices.Append($" sample{n}");

                facts.Append($"(assert (=> sample{n}");
                ExactPartition(facts, split, text, ch);
                facts.Append("))\n");
            }
        }
        return choices.Append(')').ToString();
    }

    // Instantiate the summary at the index actually read. After a store it
    // still describes the initial slot, never the replacement string.
    void SplitFacts(SplitResult split, Val original, RefV at, State st, Frame f)
    {
        SpanV part = original.Span!;
        Val source = split.Input.Span!.Length;
        Cond clean = EachChar(part, ZeroIndex, part.Length, st, f,
            c => _s.Not(_s.Compare("=", c, split.Separator)));
        Cond valid = _s.And(_s.NonZero(original), _s.And(_s.Compare("bvule", part.Length, source), clean));
        if (split.FirstMemory != null)
        {
            Val first = LoadMem(st.Mem.SetItem(at.Mem, split.FirstMemory), at, StringIdBytes);
            valid = _s.And(valid, new($"(= (str_cls {part.Id!.Smt}) (str_cls {first.Smt}))", null));
        }
        string fact = $"(=> {st.Path.Smt} {valid.Smt})";
        if (_indices.Count == 0)
            _s.Defs.Append($"(assert {fact})\n");
        else
        {
            _s.Defs.Append($"(define-fun split_fact_{_splitFacts++} () Bool {fact})\n");
            _s.Nested = true;
        }
    }

    bool _quantifiedStringStore;
    readonly HashSet<string> _storedTextPredicates = [];

    // Cache literal slots by the exact memory version. An unknown index,
    // an alias write or a join cannot reuse facts from an older version.
    readonly Dictionary<string, System.Collections.Immutable.ImmutableDictionary<ulong, string>> _literalSlots = new();

    // Preserve the text of a slice or concatenation stored in a field or
    // collection. StringIdToStore already handles short constant lengths. For
    // other lengths relate the bytes only on this store's non-null path.
    Val SequenceStringId(Val value, State st, Frame f)
    {
        Val id = StringIdToStore(value, st.Path);
        if (value.Span is { } source && source.Length.K is not (<= 64)
            && _madeIds.TryGetValue(source, out var made))
        {
            _quantifiedStringStore = true;
            SpanV stored = StringOf(made.Id).Span ?? throw new Unsupported("missing stored string");
            Cond same = Quantify(Smt.Const(0, 32), source.Length, st, f, false, false,
                (i, _) => _s.Compare("=", ElementOf(st, stored, i), ElementOf(st, source, i)));
            if (_compareMutation) _storedTextPredicates.Add(same.Smt);
            st.Path = _s.And(st.Path, _s.Or(Smt.NullOf(value), same));
        }
        return id;
    }

    void StringElement(State st, Frame f, int pc, Val array, Val index, Val? value)
    {
        if (value == null && array.Strings?.Slice is { } slice)
        {
            ReadOrdinal(st, f, pc, slice, index);
            return;
        }
        if (array.Strings is not { Length: { } length, Region: >= 0 } seq)
            throw new Unsupported("reference element access outside a fresh string array");
        if (index.Width is not (32 or 64))
            throw new Unsupported("a non-integer array index");
        // Split with empty entries retained always has a first slot. A
        // redundant bounds predicate would make every later failure depend
        // on its abstract count, even when the element is discarded.
        if (index.K != 0 || !_splits.ContainsKey(seq.Region))
        {
            Cond ok = _s.Compare("bvult", index, _s.Resize(length, index.Width, false));
            Oblige(st, ok, value is null ? "reads a string array out of range" : "writes a string array out of range", f.Method, pc);
            st.Path = _s.And(st.Path, ok);
        }
        Val offset = StringOffset(index);
        if (value is null)
        {
            var mem = f.OldSites?.Contains(pc) == true ? f.LambdaEntry ?? throw new Unsupported("missing entry memory") : st.Mem;
            var at = new RefV(seq.Region, offset);
            Val item = StringOf(LoadMem(mem, at, StringIdBytes));
            if (_splits.TryGetValue(seq.Region, out var split))
            {
                var original = mem[seq.Region] == split.Memory ? item :
                    StringOf(LoadMem(mem.SetItem(seq.Region, split.Memory), at, StringIdBytes));
                SplitFacts(split, original, at, st, f);
            }
            st.Stack.Add(item);
        }
        else
        {
            CheckWrite(st, seq.Region, offset, _s.Binary("bvadd", offset, Smt.Const(StringIdBytes, 64)), f.Method, pc);
            string before = st.Mem[seq.Region];
            st.Mem = StoreMem(st.Mem, seq.Region, offset, SequenceStringId(value, st, f), StringIdBytes);
            if (index.K is ulong position && LiteralText(value) is { } text && Smt.NullOf(value).K == false)
            {
                var slots = _literalSlots.GetValueOrDefault(before) ??
                    System.Collections.Immutable.ImmutableDictionary<ulong, string>.Empty;
                _literalSlots[st.Mem[seq.Region]] = slots.SetItem(position, text);
                if (value.Response != null)
                    SaveResponse(before, st.Mem[seq.Region], position, value.Response);
            }
        }
    }
}
