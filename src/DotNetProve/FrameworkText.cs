using System.Reflection.Metadata;

// String and character members whose framework code uses tables, pointers
// or vector instructions. Each rule states exactly what .NET returns.
sealed partial class Proof
{
    // Reading position i after removing a range can require the original
    // predicate at i or i + count. Compose these candidate offsets across
    // slices and concatenations. They only select quantifier instances.
    // A cap bounds the work when many cuts could double the set each time.
    const int MaxTextOffsets = 8;
    readonly Dictionary<int, HashSet<uint>> _textOffsets = new();
    bool HasTextIndices => _textOffsets.Count != 0 || _textCalls.Count != 0;
    readonly HashSet<string> _textReads = new();
    readonly HashSet<(string, uint)> _shiftedReads = new();

    void TextOffsets(int region, SpanV source, uint from, uint removed = 0)
    {
        if (source.Start.K is not ulong start) return;
        if (!_textOffsets.TryGetValue(region, out var offsets))
            _textOffsets[region] = offsets = new();
        uint shift = unchecked((uint)(start / 2) - from);
        void Add(uint offset)
        {
            if (offsets.Count < MaxTextOffsets) offsets.Add(unchecked(shift + offset));
            if (offsets.Count < MaxTextOffsets) offsets.Add(unchecked(shift + offset + removed));
        }
        if (_textOffsets.TryGetValue(source.Mem, out var previous))
            foreach (var offset in previous) Add(offset);
        else Add(0);
    }

    void TextRead(SpanV text, Val index)
    {
        if (_indices.Count == 0)
        {
            if (text.Id == null || HasTextIndices) _s.NoteAccess(index.Smt);
            else if (_textReads.Count < Smt.MaxAccessIndices) _textReads.Add(index.Smt);
        }
        else if (_indices.Count == 1 && text.Start.K is ulong start &&
            _textOffsets.TryGetValue(text.Mem, out var offsets))
        {
            foreach (uint offset in offsets)
            {
                uint shift = unchecked((uint)(start / 2) + offset);
                if (shift != 0 && _shiftedReads.Add((index.Smt, shift)))
                    _predicateIndices.Add(_s.Binary("bvadd", index, Smt.Const(shift, 32)).Smt);
            }
        }
    }

    // A slice can begin in the middle of its source. Read each branch at
    // its own offset and select length and bytes with the same condition.
    Val JoinStringText(Cond chooseLeft, SpanV left, SpanV right)
    {
        if (!_stringMem.Contains(left.Mem) || !_stringMem.Contains(right.Mem))
            throw new Unsupported("joining text outside immutable string storage");
        string Read(SpanV text) => $"({_constantMem[text.Mem]} (bvadd {text.Start.Smt} a))";
        string bytes = _s.MemFn($"(ite {chooseLeft.Smt} {Read(left)} {Read(right)})");
        return StringFromBytes("a string chosen by a branch", _s.Ite(chooseLeft, left.Length, right.Length), bytes);
    }

    // Each memory version is an immutable SMT function. Capture the current
    // version in a separate string region so later stores through any alias
    // of the array cannot change the text.
    Val StringFromChars(Val array, Val? start, Val? requested, State st, Frame f, int pc)
    {
        Cond isNull = Smt.NullOf(array);
        // Zero allocates even for an empty span (including a null char[]).
        if (UsesZeroCore()) Allocates(st, "new System.String", f, pc);
        // Only the single-argument constructor accepts a null array.
        if (start != null)
            StringThrows(st, _s.Not(isNull), "copies a string from a null character array", f, pc,
                "System.ArgumentNullException");
        if (isNull.K == true) return EmptyCharacterCopy();
        if (WholeArray(array) is not int region || _regions[region].ArrayOf != "Char")
            throw new Unsupported("String(char[]) requires a character array");
        if (_inInvariant > 0)
            throw new Unsupported("reading array contents in an object invariant");
        Val count = ReadArrayLength(st, array, f, pc, isNull);
        Val length = requested ?? _s.Ite(isNull, Smt.Const(0, 32), count);
        if (start != null)
        {
            // Check the remainder instead of adding two potentially large indices.
            Cond fits = _s.And(_s.Compare("bvule", start, count),
                _s.Compare("bvule", length, _s.Binary("bvsub", count, start)));
            StringThrows(st, fits, "copies a string outside the character array", f, pc,
                "System.ArgumentOutOfRangeException");
        }
        if (length.K == 0) return EmptyCharacterCopy();
        if (!UsesZeroCore()) Allocates(st, "new System.String", f, pc, _s.Not(_s.NonZero(length)));
        StringThrows(st, _s.Compare("bvule", length, Smt.Const(StorageLimits.ConcatLimit(nativeWidth), 32)),
            "makes a string longer than .NET allows", f, pc);
        string bytes = MemoryVersion(st.Mem, region);
        if (start != null && start.K != 0)
            bytes = _s.MemFn($"({bytes} (bvadd {ScaledBytes(start, 2).Smt} a))");
        return StringFromBytes("a string copied from a character array", length, bytes);
    }

    // Zero's FromChars always allocates. Share the empty literal's text
    // class, but give each copy its own region and reference identity.
    readonly List<Val> _emptyCharacterCopies = new();

    Val EmptyCharacterCopy()
    {
        Val empty = LiteralString("");
        if (!UsesZeroCore()) return empty;

        Val literal = StringIdOf(empty)!;
        Val id = _s.Fresh("emptyCopy" + _emptyCharacterCopies.Count, 32);
        _s.Defs.Append($"(assert (and (not (= {id.Smt} (_ bv0 32))) (not (= {id.Smt} {literal.Smt}))))\n");
        _s.Defs.Append($"(assert (= (str_cls {id.Smt}) (str_cls {literal.Smt})))\n");
        foreach (Val previous in _emptyCharacterCopies)
            _s.Defs.Append($"(assert (not (= {id.Smt} {previous.Smt})))\n");
        _emptyCharacterCopies.Add(id);
        return StringFromBytes("an empty character array copy", ZeroIndex, ZeroMem(), id);
    }

    Val StringFromBytes(string description, Val length, string bytes, Val? id = null)
    {
        int region = _regions.Count;
        _regions.Add(new(description, ScaledBytes(length, 2)));
        _constantMem[region] = bytes;
        _stringMem.Add(region);
        return new("string", 0, null, Span: new(region, Smt.Const(0, 64), length, 2, id));
    }

    // Char.IsWhiteSpace, and the first of each ten digits Char.IsDigit
    // accepts. Neither set has changed since .NET Core 3.0.
    static readonly (int From, int To)[] WhiteSpace =
    [
        (0x09, 0x0D), (0x20, 0x20), (0x85, 0x85), (0xA0, 0xA0), (0x1680, 0x1680), (0x2000, 0x200A),
        (0x2028, 0x2029), (0x202F, 0x202F), (0x205F, 0x205F), (0x3000, 0x3000)
    ];
    static readonly (int From, int To)[] Digits = new[]
    {
        0x0030, 0x0660, 0x06F0, 0x07C0, 0x0966, 0x09E6, 0x0A66, 0x0AE6, 0x0B66, 0x0BE6, 0x0C66, 0x0CE6, 0x0D66,
        0x0DE6, 0x0E50, 0x0ED0, 0x0F20, 0x1040, 0x1090, 0x17E0, 0x1810, 0x1946, 0x19D0, 0x1A80, 0x1A90, 0x1B50,
        0x1BB0, 0x1C40, 0x1C50, 0xA620, 0xA8D0, 0xA900, 0xA9D0, 0xA9F0, 0xAA50, 0xABF0, 0xFF10
    }.Select(zero => (zero, zero + 9)).ToArray();

    const string RuneCategory = "System.Text.Rune::GetUnicodeCategory(System.Text.Rune)System.Globalization.UnicodeCategory";
    const string XmlChar = "System.Xml.XmlConvert::IsXmlChar(Char)Boolean";
    const string XmlPair = "System.Xml.XmlConvert::IsXmlSurrogatePair(Char,Char)Boolean";

    bool XmlCharacterMember(Callee c) => c.Key is XmlChar or XmlPair && !UsesZeroCore() &&
        !c.HasThis && c.ReferencedAssembly is "System.Xml.ReaderWriter" or "System.Xml" or "netstandard"
        && c.Def == null && c.LocalOwner == null;

    static bool TextKey(string key) => key is RuneCategory or
        "System.Char::IsAsciiDigit(Char)Boolean" or "System.Char::ToString(Char)String" or
        "System.Char::GetUnicodeCategory(Char)System.Globalization.UnicodeCategory" or
        "System.Char::IsWhiteSpace(Char)Boolean" or "System.Char::IsDigit(Char)Boolean"
        or "System.String::IsNullOrWhiteSpace(String)Boolean"
        or "System.String::Split(Char,System.StringSplitOptions)String[]"
        or "System.String::ToCharArray()Char[]" or "System.String::Remove(Int32,Int32)String"
        or "System.String::StartsWith(Char)Boolean" or "System.String::EndsWith(Char)Boolean" or "System.String::Contains(Char)Boolean"
        or "System.String::Contains(String)Boolean" or "System.String::Contains(String,System.StringComparison)Boolean"
        or "System.String::StartsWith(String,System.StringComparison)Boolean" or "System.String::EndsWith(String,System.StringComparison)Boolean"
        or "System.String::Equals(String,System.StringComparison)Boolean" or "System.String::Equals(String,String,System.StringComparison)Boolean"
        or "System.String::Trim()String" or "System.String::TrimStart()String" or "System.String::TrimEnd()String"
        or "System.String::Trim(Char)String" or "System.String::TrimStart(Char)String" or "System.String::TrimEnd(Char)String"
        or "System.String::CompareOrdinal(String,String)Int32";

    // Compress the host runtime's category table into runs, then binary-search
    // the run boundaries. Char classifies a single UTF-16 unit, including
    // surrogate halves. No arbitrary framework initializer is executed.
    static readonly Lazy<string> CategoryTable = new(() => BuildCategoryTable(false));
    static readonly Lazy<string> ScalarCategories = new(() => BuildCategoryTable(true));

    static int Category(int i, bool rune) => rune && i > char.MaxValue
        ? (int)System.Text.Rune.GetUnicodeCategory(new System.Text.Rune(i)) : (int)char.GetUnicodeCategory((char)i);

    static string BuildCategoryTable(bool rune)
    {
        var runs = new List<(int Start, int Category)>();
        for (int i = 0; i <= (rune ? 0x10ffff : char.MaxValue); i++)
        {
            int category = Category(i, rune);
            if (i == 0 || runs[^1].Category != category) runs.Add((i, category));
        }
        string Tree(int lo, int end)
        {
            if (end == lo + 1) return $"#x{runs[lo].Category:x2}";
            int mid = (lo + end) / 2;
            string bound = runs[mid].Start.ToString(rune ? "x8" : "x4");
            return $"(ite (bvult c #x{bound}) {Tree(lo, mid)} {Tree(mid, end)})";
        }
        return Tree(0, runs.Count);
    }

    bool _hasCategoryTable, _hasScalarTable;
    Val CharacterCategory(Val value, bool rune = false)
    {
        if (value.K is ulong k) return Smt.Const((ulong)Category((int)k, rune), 32);
        int width = rune ? 32 : 16;
        string name = rune ? "runeCategory" : "charCategory";
        ref bool defined = ref (rune ? ref _hasScalarTable : ref _hasCategoryTable);
        if (!defined)
        {
            string table = (rune ? ScalarCategories : CategoryTable).Value;
            _s.Defs.AppendLine($"(define-fun {name} ((c (_ BitVec {width}))) (_ BitVec 8) {table})");
            defined = true;
        }
        return _s.Resize(_s.Name($"({name} {_s.Resize(value, width, false)})", 8), 32, false);
    }

    Cond NullOrWhiteSpace(Val text, State st, Frame f)
    {
        Cond isNull = Smt.NullOf(text);
        if (isNull.K == true) return isNull;
        SpanV value = Text(text, "IsNullOrWhiteSpace");
        return _s.Or(isNull, EachChar(value, ZeroIndex, value.Length, st, f, c => InRanges(c, WhiteSpace)));
    }

    Cond InRanges(Val character, (int From, int To)[] ranges)
    {
        Val c = _s.Resize(character, 16, false);
        Cond any = Cond.False;
        foreach (var (from, to) in ranges)
            any = _s.Or(any, from == to ? _s.Compare("=", c, Smt.Const((ulong)from, 16))
                : _s.And(_s.Compare("bvuge", c, Smt.Const((ulong)from, 16)), _s.Compare("bvule", c, Smt.Const((ulong)to, 16))));
        return any;
    }

    // The text of a whole literal, for an answer without any formula.
    string? LiteralText(Val v) => v.Span is { } s && _texts.TryGetValue(s.Mem, out string? text)
        && s.Start.K == 0 && s.Length.K == (ulong)text.Length ? text : null;

    // Search a half-open interval. LastIndexOf includes its starting
    // character and returns -1 on empty strings even for an invalid start.
    Val CharacterIndex(SpanV text, Val needle, Val? start, bool backward, State st, Frame f, int pc)
    {
        Val lo = ZeroIndex, hi = text.Length;
        if (start != null)
        {
            Cond empty = _s.Not(_s.NonZero(text.Length));
            Cond valid = backward ? _s.Or(empty, _s.Compare("bvult", start, text.Length)) :
                _s.Compare("bvule", start, text.Length);
            StringThrows(st, valid, backward ? "starts LastIndexOf out of range" : "starts IndexOf out of range",
                f, pc, "System.ArgumentOutOfRangeException");
            if (backward) hi = _s.Ite(empty, ZeroIndex, _s.Binary("bvadd", start, OneIndex));
            else lo = start;
        }

        int site = _sameSpans++;
        Val result;
        if (_indices.TryPeek(out var index))
        {
            _s.Defs.Append($"(declare-fun char_at_{site} ((_ BitVec 32)) (_ BitVec 32))\n");
            result = new($"(char_at_{site} {index})", 32, null);
        }
        else result = _s.Fresh($"char_index{site}", 32);
        Cond missing = _s.Compare("=", result, Smt.Const(uint.MaxValue, 32));
        Cond Matches(Val i) => _s.Compare("=", ElementOf(st, text, i), needle);
        Cond hit = _s.And(_s.Compare("bvule", lo, result),
            _s.And(_s.Compare("bvult", result, hi), Matches(result)));
        // On a miss both directions exclude a match in the entire interval.
        if (backward) lo = _s.Binary("bvadd", result, OneIndex);
        else hi = _s.Ite(missing, text.Length, result);
        Cond nearest = Quantify(lo, hi, st, f, false, false, (i, _) => _s.Not(Matches(i)));
        Cond search = _s.And(_s.Or(missing, hit), nearest);
        if (index != null)
        {
            // Lift the constraint along with its input index. Conjoining
            // this only to the predicate path would permit a false miss.
            _s.Defs.Append($"(define-fun search_fact_{site} () Bool (=> {st.Path.Smt} {search.Smt}))\n");
            _s.Nested = true;
        }
        else st.Path = _s.And(st.Path, search);
        if (start != null && f.Method == _self && _constructing == 0)
            ObserveSearch(text, needle, start, backward, backward ? lo : hi, search, st);
        return result;
    }

    // Does every character from lo up to hi pass? One by one when the
    // range is known and short, otherwise with a quantifier.
    Cond EachChar(SpanV text, Val lo, Val hi, State st, Frame f, Func<Val, Cond> test)
    {
        if (lo.K is ulong from && hi.K is ulong to && to <= 64)
        {
            Cond all = Cond.True;
            for (ulong i = from; i < to && all.K != false; i++)
                all = _s.And(all, test(ElementOf(st, text, Smt.Const(i, 32))));
            return all;
        }
        return Quantify(lo, hi, st, f, false, false, (i, _) => test(ElementOf(st, text, i)),
            exactText: _machine?.Aggregate != null);
    }

    // Does value's text stand in `text` at this offset? The caller knows that it fits.
    Cond TextAt(SpanV text, Val offset, SpanV value, State st, Frame f)
    {
        Cond Same(Val i) => _s.Compare("=", ElementOf(st, text, _s.Binary("bvadd", offset, i)), ElementOf(st, value, i));
        if (value.Length.K is ulong n && n <= 64)
        {
            Cond all = Cond.True;
            for (ulong i = 0; i < n && all.K != false; i++)
                all = _s.And(all, Same(Smt.Const(i, 32)));
            return all;
        }
        return Quantify(ZeroIndex, value.Length, st, f, false, false, (i, _) => Same(i));
    }

    // Returns false for a member it doesn't model.
    bool TextMember(Callee callee, State st, Frame f, int pc, out bool dies)
    {
        dies = false;
        string key = callee.Key;
        var stack = st.Stack;
        Val Pop() { Val v = stack[^1]; stack.RemoveAt(stack.Count - 1); return v; }
        if (XmlCharacterMember(callee))
        {
            // The framework takes the low surrogate first.
            Cond valid = key == XmlPair
                ? _s.And(InRanges(Pop(), [(0xd800, 0xdbff)]), InRanges(Pop(), [(0xdc00, 0xdfff)]))
                : InRanges(Pop(), [(9, 10), (13, 13), (0x20, 0xd7ff), (0xe000, 0xfffd)]);
            stack.Add(_s.FromCond(valid));
            return true;
        }
        if (!TextKey(key))
        {
            // The two most common near misses have a direct replacement.
            if (key is "System.String::StartsWith(String)Boolean" or "System.String::EndsWith(String)Boolean")
                throw new Unsupported($"{Short(key)} without StringComparison.Ordinal, whose result depends on the current culture");
            return false;
        }
        RequireFrameworkMember(callee);
        if (key == RuneCategory)
        {
            if (!FrameworkRune("System.Text.Rune")) throw new Unsupported("unrecognized Rune type");
            stack.Add(CharacterCategory(DecodeRune(Pop()), rune: true));
            return true;
        }
        string name = MethodName(key);
        if (key.StartsWith("System.Char::", StringComparison.Ordinal))
        {
            if (name == "IsAsciiDigit")
            {
                Val c = Pop();
                stack.Add(_s.FromCond(_s.Compare("bvule", _s.Binary("bvsub", c, Smt.Const('0', 32)), Smt.Const(9, 32))));
                return true;
            }
            if (name == "ToString")
            {
                if (f.NoAlloc) throw new Unsupported("allocation checks on character conversion");
                Val c = Pop();
                var bytes = _s.MemFn($"(ite (= a (_ bv0 64)) ((_ extract 7 0) {c.Smt}) ((_ extract 15 8) {c.Smt}))");
                stack.Add(StringFromBytes("one character", OneIndex, bytes));
                return true;
            }
            stack.Add(name == "GetUnicodeCategory" ? CharacterCategory(Pop())
                : _s.FromCond(InRanges(Pop(), name == "IsDigit" ? Digits : WhiteSpace)));
            return true;
        }

        if (callee.Sig.ParameterTypes is [.., "System.StringComparison"] && Pop().K != (ulong)StringComparison.Ordinal)
            throw new Unsupported($"{Short(key)} with a comparison other than StringComparison.Ordinal");
        var args = new Val[callee.Sig.ParameterTypes.Count(t => t != "System.StringComparison")];
        for (int i = args.Length - 1; i >= 0; i--) args[i] = Pop();

        if (name == "IsNullOrWhiteSpace")
        {
            stack.Add(_s.FromCond(NullOrWhiteSpace(args[0], st, f)));
            return true;
        }
        if (name == "CompareOrdinal")
        {
            stack.Add(CompareOrdinal(args[0], args[1], st, f));
            return true;
        }
        if (!callee.HasThis)
        {
            stack.Add(_s.FromCond(StringsEqual(args[0], args[1], st.Mem, st.Path)));
            return true;
        }

        Val self = Pop();
        Cond noSelf = Smt.NullOf(self);
        if (noSelf.K != false)
        {
            StringThrows(st, _s.Not(noSelf), $"calls {name} of null", f, pc, "System.NullReferenceException");
            if (dies = noSelf.K == true) return true;
        }
        if (name == "Equals")
        {
            stack.Add(_s.FromCond(StringsEqual(self, args[0], st.Mem, st.Path)));
            return true;
        }
        SpanV text = Text(self, name);
        if (name == "Remove")
        {
            Val start = args[0], count = args[1];
            Cond valid = _s.And(_s.Compare("bvule", start, text.Length),
                _s.Compare("bvule", count, _s.Binary("bvsub", text.Length, start)));
            StringThrows(st, valid, "removes a range outside the string", f, pc, "System.ArgumentOutOfRangeException");
            var length = _s.Binary("bvsub", text.Length, count);
            if (count.K == 0) stack.Add(self with { Null = null });
            else if (length.K == 0) stack.Add(LiteralString(""));
            else
            {
                Allocates(st, "calls System.String::Remove", f, pc,
                    _s.Not(_s.And(_s.NonZero(count), _s.NonZero(length))));
                // Preserve both bytes of each UTF-16 code unit. The
                // receiver itself may start partway through a string.
                var cut = ScaledBytes(start, 2);
                var skip = ScaledBytes(count, 2);
                string offset = $"(ite (bvult a {cut.Smt}) a (bvadd a {skip.Smt}))";
                string bytes = _s.MemFn($"({MemoryVersion(st.Mem, text.Mem)} (bvadd {text.Start.Smt} {offset}))");
                var result = StringFromBytes("a string after removal", length, bytes);
                if (_indices.Count == 0 && count.K is ulong n)
                {
                    if (n == 1) _scheduleCuts.Add((text, start));
                    TextOffsets(result.Span!.Mem, text, 0, (uint)n);
                    foreach (var read in _textReads) _s.NoteAccess(read);
                    _textReads.Clear();
                    _s.NoteAccess(start.Smt);
                }
                stack.Add(result);
            }
            return true;
        }
        if (name == "Split")
        {
            if (args[1].K != 0) throw new Unsupported("String.Split requires StringSplitOptions.None");
            stack.Add(SplitText(self, text, args[0], st, f, pc));
            return true;
        }
        if (name == "ToCharArray")
        {
            // Strings fit within Array.MaxLength. Copy the selected UTF-16
            // range into separate mutable storage, including a slice's offset.
            Allocates(st, "calls System.String::ToCharArray", f, pc, _s.Not(_s.NonZero(text.Length)));
            CheckPayload(st, text.Length, text.ElemBytes, f.Method, pc);
            stack.Add(ArrayOfSpan(st, text, "Char"));
            return true;
        }
        if (name.StartsWith("Trim", StringComparison.Ordinal))
        {
            stack.Add(Trimmed(self, text, name, args is [var trim] ? _s.Resize(trim, 16, false) : null, st, f, pc));
            return true;
        }
        if (callee.Sig.ParameterTypes[0] == "Char")
        {
            Val c = _s.Resize(args[0], 16, false);
            Val last = _s.Binary("bvsub", text.Length, OneIndex);
            stack.Add(_s.FromCond(name == "Contains"
                ? _s.Not(EachChar(text, ZeroIndex, text.Length, st, f, x => _s.Not(_s.Compare("=", x, c))))
                : _s.And(_s.Compare("bvsgt", text.Length, ZeroIndex),
                    _s.Compare("=", ElementOf(st, text, name == "StartsWith" ? ZeroIndex : last), c))));
            return true;
        }

        Cond noValue = Smt.NullOf(args[0]);
        if (noValue.K != false)
        {
            StringThrows(st, _s.Not(noValue), $"calls {name} with null", f, pc, "System.ArgumentNullException");
            if (dies = noValue.K == true) return true;
        }
        SpanV part = Text(args[0], name);
        Cond fits = _s.Compare("bvsle", part.Length, text.Length);
        Val rest = _s.Binary("bvsub", text.Length, part.Length);
        if (name != "Contains")
        {
            // For an ordinal suffix, the last nonempty operand itself is
            // sufficient. The array form of Concat reloads its string ID.
            // A nullable operand contributes nothing on its null path.
            Cond suffix = Cond.False;
            if (name == "EndsWith" && _concatSuffix.TryGetValue(text, out var lastPart) &&
                lastPart.Span is { } lastSpan)
            {
                Cond same = ReferenceEquals(lastSpan, part) ? Cond.True
                    : lastSpan.Id is { } a && part.Id is { } b ? _s.Compare("=", a, b) : Cond.False;
                suffix = _s.And(_s.Not(Smt.NullOf(lastPart)), same);
            }
            if (suffix.K == true) stack.Add(_s.FromCond(suffix));
            else stack.Add(_s.FromCond(_s.Or(suffix, _s.And(fits,
                TextAt(text, name == "StartsWith" ? ZeroIndex : rest, part, st, f)))));
            return true;
        }
        if (LiteralText(self) is { } whole && LiteralText(args[0]) is { } sought)
        {
            stack.Add(_s.FromCond(whole.Contains(sought, StringComparison.Ordinal) ? Cond.True : Cond.False));
            return true;
        }
        // Text of unknown length would need a quantifier for its characters
        // inside the one for its position.
        if (part.Length.K is not <= 64)
            throw new Unsupported("String.Contains of text that isn't a constant of at most 64 characters");
        if (part.Length.K == 0)
            stack.Add(_s.FromCond(Cond.True));
        else
            stack.Add(_s.FromCond(_s.And(fits, _s.Not(Quantify(ZeroIndex, _s.Binary("bvadd", rest, OneIndex), st, f, false, false,
                (i, _) => _s.Not(TextAt(text, i, part, st, f)))))));
        return true;
    }

    // A string's characters never change, so its place names its text.
    string TextKeyOf(SpanV s, State st) => $"{s.Mem} {s.Start.Smt} {s.Length.Smt} {st.Mem.GetValueOrDefault(s.Mem)}";
    readonly Dictionary<(string Text, bool Start, string Dropped), (Val At, Cond Facts)> _trimEnds = new();
    readonly Dictionary<(string Text, string Dropped), (Val Self, SpanV Text, bool Head, bool Tail)> _trimmedFrom = new();
    readonly Dictionary<(string, string), (Val At, Val Order, Cond Facts)> _firstDifferences = new();
    bool _ordinalResultDeclared;
    readonly Dictionary<SpanV, Val> _ordinalLiterals = new(), _ordinalInputs = new();

    // Short literal equality compares characters directly. Link each literal
    // to the text class of matching inputs, whichever comparison comes first.
    // The ids themselves may differ even when all characters match.
    Val? OrdinalId(Val value, State st)
    {
        var text = Text(value, "CompareOrdinal");
        bool literal = LiteralText(value) != null;
        Val? id = literal ? IdOfText(text) : text.Id;
        // Keep localized resource text free of global assertions.
        if (id == null || _resourceIds.Contains(id.Smt)) return id;
        var (seen, others) = literal ? (_ordinalLiterals, _ordinalInputs) : (_ordinalInputs, _ordinalLiterals);
        if (!seen.TryAdd(text, id)) return id;
        foreach (var (other, otherId) in others)
        {
            Cond live = _s.NonZero(literal ? otherId : id);
            Cond equal = SameText(text, other, st.Mem, live, indexed: false);
            _s.Defs.Append($"(assert (=> (and {live.Smt} {equal.Smt}) (= (str_cls {id.Smt}) (str_cls {otherId.Smt}))))\n");
        }
        return id;
    }

    // The part between the first and last character to keep.
    Val Trimmed(Val self, SpanV text, string name, Val? trim, State st, Frame f, int pc)
    {
        if (LiteralText(self) is { } literal && (trim is null || trim.K is not null))
        {
            char[]? chars = trim?.K is ulong c ? [(char)c] : null;
            string kept = name == "Trim" ? literal.Trim(chars) : name == "TrimStart" ? literal.TrimStart(chars) : literal.TrimEnd(chars);
            if (kept.Length == literal.Length) return self with { Null = null };
            if (kept.Length == 0) return LiteralString("");
            if (f.NoAlloc) Allocates(st, "calls System.String::" + name, f, pc);
            // Reuse the bytes, never the identity of an interned literal.
            int first = name == "TrimEnd" ? 0 : literal.Length - literal.TrimStart(chars).Length;
            return new("string", 0, null, Span: new(text.Mem,
                Smt.Const(TextMemory.Offset(first, false), 64), Smt.Const((ulong)kept.Length, 32), 2));
        }
        // One fresh result cannot stand for every bound index.
        if (_indices.Count != 0)
            throw new Unsupported($"String.{name} inside a quantified predicate");
        Cond Drop(Val x) => trim is null ? InRanges(x, WhiteSpace) : _s.Compare("=", x, trim);
        bool head = name != "TrimEnd", tail = name != "TrimStart";
        string dropped = trim?.Smt ?? "";
        if (_trimmedFrom.TryGetValue((TextKeyOf(text, st), dropped), out var before))
        {
            // Trimmed text comes back as it is, and trimming its other end
            // gives what trimming both ends of the original does.
            if ((!head || before.Head) && (!tail || before.Tail)) return self with { Null = null };
            return Trimmed(before.Self, before.Text, "Trim", trim, st, f, pc);
        }
        Val from = ZeroIndex, to = text.Length;
        if (head) from = TrimEnd(true);
        if (tail) to = TrimEnd(false);
        if (head && tail)
        {
            // Both ends find nothing to keep together, or the first kept
            // character is no later than the last.
            Cond none = _s.Compare("=", to, ZeroIndex), all = _s.Compare("=", from, text.Length);
            st.Path = _s.And(st.Path, _s.Or(_s.And(none, all), _s.And(_s.Not(all), _s.Compare("bvslt", from, to))));
            from = _s.Ite(none, ZeroIndex, from);
        }

        // Where the kept text starts, or ends. The whole text is dropped at
        // its length, or at zero. Trimming the same text again finds the same place.
        Val TrimEnd(bool start)
        {
            var key = (TextKeyOf(text, st), start, dropped);
            if (!_trimEnds.TryGetValue(key, out var end))
            {
                Val at = _s.Fresh($"trim_{(start ? "from" : "to")}{_sameSpans++}", 32);
                Cond bounds = _s.And(_s.Compare("bvsle", ZeroIndex, at), _s.Compare("bvsle", at, text.Length));
                Cond none = _s.Compare("=", at, start ? text.Length : ZeroIndex);
                Cond kept = _s.Not(Drop(ElementOf(st, text, start ? at : _s.Binary("bvsub", at, OneIndex))));
                Cond rest = start ? EachChar(text, ZeroIndex, at, st, f, Drop) : EachChar(text, at, text.Length, st, f, Drop);
                if (start) _s.ArrayIndices.Add(at.Smt);
                _trimEnds.Add(key, end = (at, _s.And(bounds, _s.And(_s.Or(none, kept), rest))));
            }
            st.Path = _s.And(st.Path, end.Facts);
            return end.At;
        }
        Val length = _s.Binary("bvsub", to, from);
        if (f.NoAlloc)
            Allocates(st, "calls System.String::" + name, f, pc,
                _s.Or(_s.Not(_s.NonZero(length)), _s.Compare("=", length, text.Length)));
        var result = new SpanV(text.Mem,
            _s.Binary("bvadd", text.Start, _s.Binary("bvmul", _s.Resize(from, 64, false), Smt.Const(2, 64))), length, 2);
        _trimmedFrom[(TextKeyOf(result, st), dropped)] = (self with { Null = null }, text, head, tail);
        return new("string", 0, null, Span: result);
    }

    // F#'s <, >, <=, >= and compare order strings by CompareOrdinal.
    bool CompareStrings(Callee call, string[] args, State st, Frame f)
    {
        if (args is not ["String" or "System.String"] || UsesZeroCore() || call.HasThis || !FSharpMember(call)) return false;
        bool order = call.Key == "Microsoft.FSharp.Core.LanguagePrimitives/HashCompare::GenericComparisonIntrinsic(!!0,!!0)Int32`1";
        string? test = GenericComparison(call);
        if (!order && test is null or "=") return false;
        var stack = st.Stack;
        Val result = CompareOrdinal(stack[^2], stack[^1], st, f);
        stack.RemoveRange(stack.Count - 2, 2);
        stack.Add(order ? result : _s.FromCond(_s.Compare(test!, result, ZeroIndex)));
        return true;
    }

    // Null sorts first. Otherwise the first characters that differ decide,
    // by their difference. If there are none, the shorter text sorts first,
    // and the magnitude can differ between .NET versions.
    Val CompareOrdinal(Val a, Val b, State st, Frame f)
    {
        Cond noA = Smt.NullOf(a), noB = Smt.NullOf(b);
        Val less = Smt.Const(uint.MaxValue, 32);
        if (noA.K == true) return _s.Ite(noB, ZeroIndex, less);
        if (noB.K == true) return _s.Ite(noA, ZeroIndex, OneIndex);
        Val? literalPrefix = null;
        if (LiteralText(a) is { } left && LiteralText(b) is { } right && noA.K == false && noB.K == false)
        {
            var exact = Smt.Const((uint)string.CompareOrdinal(left, right), 32);
            if (left == right || !left.StartsWith(right, StringComparison.Ordinal) && !right.StartsWith(left, StringComparison.Ordinal))
                return exact;
            // Only use the host's prefix magnitude for the same CoreLib.
            // Keep the text-class link below so a symbolic pair equal to
            // these literals must give the same result in either order.
            if (world.Types.GetValueOrDefault("System.String")?.M is { } core &&
                core.R.GetGuid(core.R.GetModuleDefinition().Mvid) == typeof(string).Module.ModuleVersionId)
                literalPrefix = exact;
        }
        if (_indices.Count != 0)
            throw new Unsupported("String.CompareOrdinal inside a quantified predicate");
        SpanV x = Text(a, "CompareOrdinal"), y = Text(b, "CompareOrdinal");
        Cond live = _s.And(_s.Not(noA), _s.Not(noB));
        Val shorter = _s.Ite(_s.Compare("bvslt", x.Length, y.Length), x.Length, y.Length);
        Val CharOf(SpanV s, Val i) => _s.Resize(ElementOf(st, s, i), 32, false);
        // Both orders of the two texts first differ at the same place.
        var pair = (TextKeyOf(x, st), TextKeyOf(y, st));
        bool swapped = string.CompareOrdinal(pair.Item1, pair.Item2) > 0;
        if (swapped) pair = (pair.Item2, pair.Item1);
        if (!_firstDifferences.TryGetValue(pair, out var found))
        {
            Val index = _s.Fresh($"text_differs{_sameSpans++}", 32);
            Cond first = _s.Or(_s.Compare("=", index, shorter),
                _s.And(_s.And(_s.Compare("bvsle", ZeroIndex, index), _s.Compare("bvslt", index, shorter)),
                    _s.Not(_s.Compare("=", CharOf(x, index), CharOf(y, index)))));
            Cond before = Quantify(ZeroIndex, index, st, f, false, false, (i, _) => _s.Compare("=", ElementOf(st, x, i), ElementOf(st, y, i)));
            // Comparing three texts needs each pair's place in the others.
            _s.ArrayIndices.Add(index.Smt);
            // How a text compares with a longer one that starts with it.
            Val order = _s.Fresh($"text_order{_sameSpans++}", 32), most = Smt.Const(StorageLimits.MaxStringLength, 32);
            var (one, other) = swapped ? (y.Length, x.Length) : (x.Length, y.Length);
            Cond Alike(string op) => _s.Compare("=", _s.FromCond(_s.Compare(op, order, ZeroIndex)), _s.FromCond(_s.Compare(op, one, other)));
            Cond signs = _s.And(_s.And(Alike("bvslt"), Alike("bvsgt")),
                _s.And(_s.Compare("bvsle", order, most), _s.Compare("bvsle", _s.Binary("bvsub", ZeroIndex, most), order)));
            _firstDifferences.Add(pair, found = (index, order, _s.And(signs, _s.And(first, before))));
        }
        var (at, longer, facts) = found;
        Cond same = _s.Compare("=", at, shorter);
        st.Path = _s.And(st.Path, _s.Or(_s.Not(live), facts));
        if (swapped) longer = _s.Binary("bvsub", ZeroIndex, longer);
        Val decided = literalPrefix ?? _s.Ite(same, longer, _s.Binary("bvsub", CharOf(x, at), CharOf(y, at)));
        // Different symbolic indices may select the same two strings. Link
        // the result to their text classes, including the otherwise unknown
        // magnitude when one is a prefix. Reversing the pair negates it.
        if (OrdinalId(a, st) is { } aId && OrdinalId(b, st) is { } bId)
        {
            if (!_ordinalResultDeclared)
            {
                _s.Defs.Append("(declare-fun ordinal_value ((_ BitVec 32) (_ BitVec 32)) (_ BitVec 32))\n");
                _ordinalResultDeclared = true;
            }
            Val Order(Val i, Val j) => _s.Name($"(ordinal_value (str_cls {i.Smt}) (str_cls {j.Smt}))", 32);
            Val value = _s.Binary("bvsub", Order(aId, bId), Order(bId, aId));
            st.Path = _s.And(st.Path, _s.Or(_s.Not(live), _s.Compare("=", decided, value)));
            decided = value;
        }
        return _s.Ite(noA, _s.Ite(noB, ZeroIndex, less), _s.Ite(noB, OneIndex, decided));
    }
}
