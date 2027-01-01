using System.Buffers.Text;
using System.Reflection.Metadata;
using System.Text;

sealed partial class Proof
{
    const string EncodingText = "System.Text.Encoding::GetString(Byte[])String";
    const string EncodingCharCount = "System.Text.Encoding::GetCharCount(Byte[])Int32";
    const string UrlValid = "System.Buffers.Text.Base64Url::IsValid(System.ReadOnlySpan`1<Char>)Boolean";
    const string UrlBytes = "System.Buffers.Text.Base64Url::DecodeFromChars(System.ReadOnlySpan`1<Char>)Byte[]";
    const string EncodingBytes = "System.Text.Encoding::GetBytes(String)Byte[]";
    const string EncodingByteCount = "System.Text.Encoding::GetByteCount(String)Int32";
    const string EncodingByteSlice = "System.Text.Encoding::GetBytes(String,Int32,Int32)Byte[]";
    const string EncodingByteSliceCount = "System.Text.Encoding::GetByteCount(String,Int32,Int32)Int32";
    const string EncodingTextSlice = "System.Text.Encoding::GetString(Byte[],Int32,Int32)String";
    const string EncodingCharSliceCount = "System.Text.Encoding::GetCharCount(Byte[],Int32,Int32)Int32";
    const string EncodingTextSpan = "System.Text.Encoding::GetString(System.ReadOnlySpan`1<Byte>)String";
    const string EncodingCharSpanCount = "System.Text.Encoding::GetCharCount(System.ReadOnlySpan`1<Byte>)Int32";
    const string EncodingByteSpanCount = "System.Text.Encoding::GetByteCount(System.ReadOnlySpan`1<Char>)Int32";
    const string EncodingArrayCount = "System.Text.Encoding::GetByteCount(Char[])Int32";
    const string EncodingArraySliceCount = "System.Text.Encoding::GetByteCount(Char[],Int32,Int32)Int32";
    const string EncodingArrayBytes = "System.Text.Encoding::GetBytes(Char[])Byte[]";
    const string EncodingArraySlice = "System.Text.Encoding::GetBytes(Char[],Int32,Int32)Byte[]";
    const string UnicodeGetter = "System.Text.Encoding::get_Unicode()System.Text.Encoding";
    const string EncodingCodePage = "System.Text.Encoding::get_CodePage()Int32";
    const string EncodingReadOnly = "System.Text.Encoding::get_IsReadOnly()Boolean";
    const string EncodingSingleByte = "System.Text.Encoding::get_IsSingleByte()Boolean";
    const string EncodingPreamble = "System.Text.Encoding::GetPreamble()Byte[]";
    const string EncodingPreambleSpan = "System.Text.Encoding::get_Preamble()System.ReadOnlySpan`1<Byte>";
    const string Base64UrlText = "System.Buffers.Text.Base64Url::EncodeToString(System.ReadOnlySpan`1<Byte>)String";
    const ulong Utf8Page = 65001, UnicodePage = 1200;
    static readonly Val Utf8Instance = Smt.Mixed with { Null = Cond.False, SharedEncodingPage = Smt.Const(Utf8Page, 32) };
    static readonly Val UnicodeInstance = Smt.Mixed with { Null = Cond.False, SharedEncodingPage = Smt.Const(UnicodePage, 32) };
    sealed record EncodedBytes(SpanV Source, Val SourceId, string Bytes, Val Length, Cond Path);
    readonly List<EncodedBytes> _utf8Results = [];
    Val? _emptyBytes;

    // Array.Empty<byte>() has one identity across calls and branches.
    // It can also be an argument, so keep the shared-empty guard for
    // comparisons against an array whose identity is unknown.
    Val EmptyBytes(State st, MethodRef method, int pc)
    {
        if (_emptyBytes == null)
            _emptyBytes = NewArray(st, "Byte", ZeroIndex, method, pc, shareEmpty: true);
        else
            st.Mem = st.Mem.SetItem(_emptyBytes.Span!.Mem, ZeroMem());
        return _emptyBytes;
    }

    // Keyed by the complete immutable token span, never a prefix or slice.
    readonly Dictionary<SpanV, (Val Length, string Bytes)> _urlTokens = [];

    // The shared encoding exposes constant data as a span, while
    // GetPreamble returns a new, independently writable byte array.
    readonly Dictionary<string, Val> _preambles = [];
    Val Preamble(Val page, bool span, State st, Frame f, int pc)
    {
        if (span && _preambles.TryGetValue(page.Smt, out var known)) return known;
        Cond unicode = _s.Compare("=", page, UnicodeInstance.SharedEncodingPage!);
        Val length = _s.Ite(unicode, Smt.Const(2, 32), Smt.Const(3, 32));
        string Utf16() => LiteralBytes(Encoding.Unicode.GetPreamble());
        string Utf8() => LiteralBytes(Encoding.UTF8.GetPreamble());
        string memory = unicode.K switch
        {
            true => Utf16(),
            false => Utf8(),
            null => _s.MemFn($"(ite {unicode.Smt} ({Utf16()} a) ({Utf8()} a))")
        };
        if (!span)
        {
            var array = NewArray(st, "Byte", length, f.Method, pc);
            st.Mem = st.Mem.SetItem(array.Span!.Mem, memory);
            return array;
        }
        int region = _regions.Count;
        _regions.Add(new("encoding preamble", _s.Resize(length, 64, false)));
        _constantMem[region] = memory;
        return _preambles[page.Smt] = new("span", 0, null, Span: new(region, Smt.Const(0, 64), length, 1));
    }

    bool EncodingMember(Module m, EntityHandle target, Callee c, State st, Frame f, int pc, Action<State> add)
    {
        bool convert = c.Key is EncodingBytes or EncodingText;
        bool slice = c.Key is EncodingByteSlice or EncodingByteSliceCount or EncodingTextSlice or EncodingCharSliceCount
            or EncodingArraySlice or EncodingArraySliceCount;
        bool byteSpan = c.Key is EncodingTextSpan or EncodingCharSpanCount;
        bool charArray = c.Key is EncodingArrayBytes or EncodingArraySlice or EncodingArrayCount or EncodingArraySliceCount;
        bool count = c.Key is EncodingByteCount or EncodingCharCount or EncodingByteSliceCount or EncodingCharSliceCount
            or EncodingCharSpanCount or EncodingByteSpanCount or EncodingArrayCount or EncodingArraySliceCount;
        bool property = c.Key is EncodingCodePage or EncodingReadOnly or EncodingSingleByte;
        bool preamble = c.Key is EncodingPreamble or EncodingPreambleSpan;
        bool instance = convert || count || slice || byteSpan || charArray || property || preamble;
        if ((!instance && c.Key is not (Utf8Getter or UnicodeGetter or Base64UrlText or UrlValid or UrlBytes))
            || UsesZeroCore() || c.HasThis != instance)
            return false;
        // The NullTextWriter override calls Encoding.Unicode within CoreLib
        // by method definition. User assemblies must reference the framework.
        if (target.Kind == HandleKind.MethodDefinition)
        {
            if (c.Key != UnicodeGetter || world.FrameworkCoreVersion == null ||
                m != world.Types.GetValueOrDefault("System.Object")?.M || c.Def?.M != m) return false;
        }
        else if (target.Kind != HandleKind.MemberReference ||
            !FrameworkTypeReference(m, m.R.GetMemberReference((MemberReferenceHandle)target).Parent, "System.Runtime"))
            return false;
        RequireFrameworkMember(c);
        var stack = st.Stack;
        if (convert && stack[^2].SharedEncodingPage == null) return false;
        if ((count || slice || byteSpan || charArray) && stack[^(c.Sig.ParameterTypes.Length + 1)].SharedEncodingPage?.K != UnicodePage)
            return false;
        if ((property || preamble) && stack[^1].SharedEncodingPage == null) return false;
        if (_indices.Count != 0 || _mapping != 0 || _constructing != 0 || f.NoAlloc || f.NoOverflow || _rules != null)
            throw new Unsupported(Short(c.Key) + " in a repeated predicate, constructor, decision table or resource check");
        if (c.Key is Utf8Getter or UnicodeGetter)
        {
            stack.Add(c.Key == Utf8Getter ? Utf8Instance : UnicodeInstance);
            return true;
        }
        if (preamble)
        {
            stack[^1] = Preamble(stack[^1].SharedEncodingPage!, c.Key == EncodingPreambleSpan, st, f, pc);
            return true;
        }
        if (property)
        {
            stack[^1] = c.Key == EncodingCodePage ? stack[^1].SharedEncodingPage! :
                c.Key == EncodingSingleByte ? ZeroIndex : OneIndex;
            return true;
        }
        // Split before conversion so UTF-8 bounds and witness checks apply
        // only to the path that actually selected the UTF-8 singleton.
        if (convert && stack[^2].SharedEncodingPage is { K: null } page)
        {
            var utf8 = _s.Compare("=", page, Utf8Instance.SharedEncodingPage!);
            var other = st.Fork(pc, _s.And(st.Path, utf8));
            other.Resolved = true;
            st.Path = _s.And(st.Path, _s.Not(utf8));
            // A nested GetString(GetBytes(...)) can have the same receiver
            // twice on the stack. Keep its bytes with the selected decoder
            // until the next instruction has consumed the result.
            for (int i = 0; i < stack.Count; i++)
                if (stack[i].SharedEncodingPage == page)
                {
                    other.Stack[i] = Utf8Instance;
                    stack[i] = UnicodeInstance;
                }
            st.Resolved = true;
            add(other);
        }
        Val? size = slice ? PopNumber(st) : null;
        Val? index = slice ? PopNumber(st) : null;
        Val input = PopNumber(st);
        if (c.Key == Base64UrlText)
        {
            if (input.Span is not { ElemBytes: 1 } data)
                throw new Unsupported("Base64Url.EncodeToString on an unknown byte span");
            stack.Add(EncodeUrl(data, st, f, pc));
            return true;
        }
        if (c.Key is UrlValid or UrlBytes)
        {
            if (input.Span is not { ElemBytes: 2 } chars)
                throw new Unsupported("Base64Url on an unknown character span");
            ReadUrl(chars, c.Key == UrlBytes, st, f, pc);
            return true;
        }
        bool unicode = stack[^1].SharedEncodingPage?.K == UnicodePage;
        stack.RemoveAt(stack.Count - 1);
        string encoding = unicode ? "Unicode" : "UTF8";
        string operation = $"Encoding.{encoding}.{MethodName(c.Key)}";
        // A default span is a valid empty view, even if its source was null.
        if (!byteSpan && c.Key != EncodingByteSpanCount)
            StringThrows(st, _s.Not(Smt.NullOf(input)), operation + " with null input", f, pc, "System.ArgumentNullException");
        if (st.Path.K == false) return true;
        SpanV Range(SpanV source)
        {
            if (index == null || size == null) return source;
            // Reject negative indices and counts without overflowing index + count.
            Cond valid = _s.And(_s.Compare("bvule", index, source.Length),
                _s.Compare("bvule", size, _s.Binary("bvsub", source.Length, index)));
            StringThrows(st, valid, operation + " with an invalid range", f, pc, "System.ArgumentOutOfRangeException");
            return new(source.Mem, _s.Binary("bvadd", source.Start, ScaledBytes(index, source.ElemBytes)), size, source.ElemBytes);
        }
        if (byteSpan || c.Key is EncodingText or EncodingCharCount or EncodingTextSlice or EncodingCharSliceCount)
        {
            if (input.Span is not { ElemBytes: 1 } data)
                throw new Unsupported("decoding an unknown byte sequence");
            if (byteSpan) UseSpan(st, data, f.Method, pc);
            else ReadArrayLength(st, input, f, pc);
            var selected = Range(data);
            if (st.Path.K != false) stack.Add(DecodeBytes(selected, st, f, pc, unicode, count));
            return true;
        }
        if (charArray) ReadArrayLength(st, input, f, pc);
        var text = Range(Text(input, c.Key));
        if (c.Key == EncodingByteSpanCount) UseSpan(st, text, f.Method, pc);
        // Unlike strings, arrays and spans can contain more UTF-16 code
        // units than can be counted in bytes by a signed Int32.
        if (charArray || c.Key == EncodingByteSpanCount)
            StringThrows(st, _s.Compare("bvule", text.Length, Smt.Const(int.MaxValue / 2, 32)),
                operation + " byte count exceeds Int32", f, pc, "System.ArgumentOutOfRangeException");
        if (st.Path.K == false) return true;
        if (count)
        {
            stack.Add(_s.Binary("bvmul", text.Length, Smt.Const(2, 32)));
            return true;
        }
        Val length;
        string bytes;
        if (!slice && !charArray && LiteralText(input) is { Length: <= 256 } literal)
        {
            var actual = (unicode ? Encoding.Unicode : Encoding.UTF8).GetBytes(literal);
            length = Smt.Const((ulong)actual.Length, 32);
            bytes = LiteralBytes(actual);
        }
        else if (unicode)
        {
            // Two bytes per UTF-16 code unit, even for a replacement.
            // Twice the maximum .NET string length fits in a byte array.
            length = _s.Binary("bvmul", text.Length, Smt.Const(2, 32));
            string memory = MemoryVersion(st.Mem, text.Mem);
            string read = text.Start.K == 0 ? memory : _s.MemFn($"({memory} (bvadd {text.Start.Smt} a))");
            bytes = NormalizeUtf16(read, length);
        }
        else
        {
            RequireExactWitness("Encoding.UTF8.GetBytes");
            // Encoding.UTF8 replaces an unpaired surrogate with U+FFFD. Each
            // single UTF-16 unit needs 1..3 bytes and a valid pair needs 4.
            Val upper = _s.Binary("bvmul", _s.Resize(text.Length, 64, false), Smt.Const(3, 64));
            var fits = _s.Compare("bvule", upper, Smt.Const(MaxElements(MaxArrayLength, 1), 64));
            RuntimeContract(f, st.Fork(pc, _s.And(st.Path, _s.Not(fits))), pc, "utf8", "UTF-8 capacity",
                "The UTF-8 output fits in a byte array.");
            var id = StringIdToStore(input, st.Path);
            if (_utf8Results.Count == 0)
                _s.Defs.Append("(declare-fun utf8_len ((_ BitVec 32)) (_ BitVec 32))\n" +
                    "(declare-fun utf8_byte ((_ BitVec 32) (_ BitVec 64)) (_ BitVec 8))\n");
            length = _s.Name($"(utf8_len (str_cls {id.Smt}))", 32);
            bytes = _s.MemFn($"(utf8_byte (str_cls {id.Smt}) a)");
            var bounded = _s.And(_s.Compare("bvule", text.Length, length),
                _s.Compare("bvule", _s.Resize(length, 64, false), upper));
            var allowed = _s.Compare("bvule", length, Smt.Const(MaxElements(MaxArrayLength, 1), 32));
            var valid = _s.And(bounded, allowed);
            _s.Defs.Append($"(assert (=> {st.Path.Smt} {valid.Smt}))\n");
            _utf8Results.Add(new(text, id, bytes, length, st.Path));
        }
        // UnicodeEncoding.GetBytes(string) allocates even for empty text
        // on .NET 10. Encoding.GetBytes(string, index, 0) can share an array.
        bool fresh = unicode && (!slice || charArray) && world.FrameworkCoreVersion?.Major == 10;
        if (!fresh && length.K == 0 && world.FrameworkCoreVersion?.Major == 10)
        {
            stack.Add(EmptyBytes(st, f.Method, pc));
            return true;
        }
        var result = NewArray(st, "Byte", length, f.Method, pc, shareEmpty: !fresh);
        st.Mem = st.Mem.SetItem(result.Span!.Mem, bytes);
        stack.Add(result);
        return true;
    }

    // The upper six bits identify a high (D800..DBFF) or low (DC00..DFFF)
    // surrogate. Both directions preserve valid units. A lone surrogate
    // or a final byte missing its high byte becomes U+FFFD (FD FF).
    // Check neighbours against the source byte count, before rounding.
    string NormalizeUtf16(string read, Val length)
    {
        string tag = _s.MemFn($"(bvand ({read} a) #xfc)");
        var size = _s.Resize(length, 64, false);
        return _s.MemFn($"""
            (let ((hi (bvor a (_ bv1 64))))
              (let ((prev (bvsub hi (_ bv2 64))) (next (bvadd hi (_ bv2 64))))
                (ite (or (bvuge hi {size.Smt})
                         (and (= ({tag} hi) #xd8) (or (bvuge next {size.Smt}) (not (= ({tag} next) #xdc))))
                         (and (= ({tag} hi) #xdc) (or (bvult hi (_ bv2 64)) (not (= ({tag} prev) #xd8)))))
                     (ite (= a hi) #xff #xfd) ({read} a))))
            """.ReplaceLineEndings(" "));
    }

    readonly Dictionary<string, byte[]> _literalBytes = [];
    string LiteralBytes(byte[] actual)
    {
        var bytes = ZeroMem();
        for (int i = 0; i < actual.Length; i++)
            bytes = _s.MemFn($"(ite (= a (_ bv{i} 64)) (_ bv{actual[i]} 8) ({bytes} a))");
        _literalBytes[bytes] = actual;
        return bytes;
    }

    sealed record UrlRead(Cond Path, SpanV Text, string Memory, Cond Valid, Val? Length, string? Bytes);
    readonly List<UrlRead> _urlReads = [];
    readonly List<(Cond Path, Val Length, string Bytes, SpanV Result)> _utf8Reads = [];
    bool HasDecoding => _urlReads.Any(c => c.Valid.K == null) || _utf8Reads.Count != 0;

    IEnumerable<string> DecodingOutputs()
    {
        foreach (var call in _urlReads)
        {
            if (call.Valid.K != null) continue;
            yield return call.Valid.Smt;
            if (call.Length != null) yield return call.Length.Smt;
            if (call.Bytes != null) yield return call.Bytes;
        }
        foreach (var call in _utf8Reads)
            yield return call.Result.Id!.Smt;
    }

    void ReadUrl(SpanV input, bool decode, State st, Frame f, int pc)
    {
        UseSpan(st, input, f.Method, pc);
        string? literal = input.Length.K == 0 ? "" : input.Length.K <= 256
            ? LiteralText(new("string", 0, null, Span: input)) : null;
        // Snapshot the span, including its offset. A later array write
        // must not change a previous validation or the decoded bytes.
        string memory = MemoryVersion(st.Mem, input.Mem);
        string chars = _s.MemFn($"({memory} (bvadd {input.Start.Smt} a))");
        var text = StringFromBytes("Base64Url input", input.Length, chars).Span!;
        Cond valid;
        Val? length = null;
        string? bytes = null;
        if (_urlTokens.TryGetValue(input, out var encoded))
        {
            valid = Cond.True;
            if (decode) (length, bytes) = encoded;
        }
        else if (literal != null)
        {
            valid = Base64Url.IsValid(literal) ? Cond.True : Cond.False;
            if (decode && valid.K == true)
            {
                var actual = Base64Url.DecodeFromChars(literal);
                length = Smt.Const((ulong)actual.Length, 32);
                bytes = LiteralBytes(actual);
            }
        }
        else
        {
            RequireExactWitness("Base64Url validation");
            int n = _urlReads.Count;
            valid = _s.FreshBool($"urlValid{n}");
            if (decode)
            {
                length = _s.Fresh($"urlLength{n}", 32);
                bytes = _s.FreshMem($"urlBytes{n}");
                _s.Defs.Append($"(assert (=> (and {st.Path.Smt} {valid.Smt}) (bvule {length.Smt} {input.Length.Smt})))\n");
            }
        }
        foreach (var previous in _urlReads)
        {
            if (valid.K != null && previous.Valid.K != null) continue;
            var same = SameElements(st, previous.Text, text, f.Method, pc);
            _s.Defs.Append($"(assert (=> (and {st.Path.Smt} {previous.Path.Smt} {same.Smt}) (= {valid.Smt} {previous.Valid.Smt})))\n");
        }
        _urlReads.Add(new(st.Path, text, chars, valid, length, bytes));
        if (!decode) { st.Stack.Add(_s.FromCond(valid)); return; }
        StringThrows(st, valid, "Base64Url.DecodeFromChars with invalid text", f, pc, "System.FormatException");
        if (st.Path.K == false) return;
        var array = NewArray(st, "Byte", length!, f.Method, pc, shareEmpty: true);
        st.Mem = st.Mem.SetItem(array.Span!.Mem, bytes!);
        st.Stack.Add(array);
    }

    Val DecodeBytes(SpanV span, State st, Frame f, int pc, bool unicode, bool countOnly)
    {
        var length = span.Length;
        // Unsigned rounding also covers an Int32.MaxValue span. An odd
        // byte contributes one replacement. Counting creates no string.
        Val charCount = unicode ? _s.Binary("bvlshr", _s.Binary("bvadd", length, OneIndex), OneIndex) : length;
        if (countOnly) return charCount;
        if (length.K == 0) return LiteralString("");
        var bytes = MemoryVersion(st.Mem, span.Mem);
        // Rebase before normalizing, so even an odd offset is a new unit
        // boundary and a surrogate cannot pair with bytes outside the view.
        if (span.Start.K != 0) bytes = _s.MemFn($"({bytes} (bvadd {span.Start.Smt} a))");
        if (_literalBytes.TryGetValue(bytes, out var literal) && (ulong)literal.Length == length.K)
            return ComputedLiteral((unicode ? Encoding.Unicode : Encoding.UTF8).GetString(literal));
        if (unicode)
        {
            StringThrows(st, _s.Compare("bvule", charCount, Smt.Const(StorageLimits.ConcatLimit(nativeWidth), 32)),
                "makes a string longer than .NET allows", f, pc);
            // Capture this memory version. Later writes, even through an
            // alias, must not affect the returned string.
            return StringFromBytes("decoded UTF-16", charCount, NormalizeUtf16(bytes, length));
        }
        RequireExactWitness("Encoding.UTF8.GetString");
        var fits = _s.Compare("bvule", length, Smt.Const(StorageLimits.ConcatLimit(nativeWidth), 32));
        RuntimeContract(f, st.Fork(pc, _s.And(st.Path, _s.Not(fits))), pc, "utf8", "UTF-8 capacity",
            "The decoded text fits in a .NET string.");
        var id = _s.Fresh($"utf8Text{_utf8Reads.Count}", 32);
        _transformIds.Add(id.Smt);
        var result = StringOf(id);
        _s.Defs.Append($"(assert (=> {st.Path.Smt} (and (not {Smt.NullOf(result).Smt}) (bvule {result.Span!.Length.Smt} {length.Smt}))))\n");
        // A write through any alias changes the memory version. Only
        // an unchanged, complete encoding carries the round-trip fact.
        foreach (var encoded in _utf8Results)
            if (encoded.Bytes == bytes && encoded.Length == length)
                RoundTripText(st, f, encoded.Source, result.Span!, _s.And(encoded.Path, st.Path));
        _utf8Reads.Add((st.Path, length, bytes, result.Span!));
        return result with { Null = null };
    }

    // Pin both ends of each call in one query. When GetString reads
    // decoded bytes it must use exactly the bytes produced by the token.
    void DecodingSamples(StringBuilder facts)
    {
        List<string> tokens = ["", "!", "AA", "SGk", "5ryi", "_w"];
        if (_utf8Reads.Any(c => _parses.Any(p => p.Input.Span == c.Result)))
        {
            // Exercise success as well as failure for both supported zones.
            tokens.Add(Base64Url.EncodeToString("2001-02-03T04:05:06+00:00"u8));
            tokens.Add(Base64Url.EncodeToString("2001-02-03T04:05:06Z"u8));
        }
        foreach (var call in _urlReads)
        {
            if (call.Valid.K != null) continue;
            facts.Append($"(assert (or (not {call.Path.Smt})");
            foreach (var token in tokens)
            {
                bool valid = Base64Url.IsValid(token);
                facts.Append($" (and {(valid ? call.Valid.Smt : $"(not {call.Valid.Smt})")}");
                Pin(call.Text.Length, call.Memory, Encoding.Unicode.GetBytes(token), token.Length);
                if (valid && call.Length != null)
                    Pin(call.Length, call.Bytes!, Base64Url.DecodeFromChars(token));
                facts.Append(')');
            }
            facts.Append("))\n");
        }
        foreach (var call in _utf8Reads)
        {
            facts.Append($"(assert (or (not {call.Path.Smt})");
            foreach (var token in tokens.Where(t => Base64Url.IsValid(t)))
            {
                var data = Base64Url.DecodeFromChars(token);
                facts.Append(" (and");
                Pin(call.Length, call.Bytes, data);
                string text = Encoding.UTF8.GetString(data);
                ExactText(facts, call.Result.Id!.Smt, text);
                PinParses(facts, call.Result, text);
                facts.Append(')');
            }
            facts.Append("))\n");
        }

        void Pin(Val length, string memory, byte[] data, int? count = null)
        {
            facts.Append($" (= {length.Smt} (_ bv{count ?? data.Length} 32))");
            for (int i = 0; i < data.Length; i++)
                facts.Append($" (= ({memory} (_ bv{i} 64)) (_ bv{data[i]} 8))");
        }
    }

    // Congruence for repeated comparisons of encoded strings. Use the
    // snapshot at EncodeToString, including the byte count. A write to the
    // backing array changes the memory function and loses this shortcut.
    readonly Dictionary<SpanV, (Val Source, Val Length)> _encodedSources = [];
    readonly Dictionary<SpanV, (SpanV Text, Cond Null)[]> _encodedJoins = [];

    void MatchEncodedComparison(SpanV text, SpanV other, Cond result)
    {
        if (!_encodedJoins.TryGetValue(text, out var pieces)) return;
        foreach (var ((x, y), earlier) in _sliceComparisons)
        {
            var previous = y == other ? x : x == other ? y : null;
            if (previous == null || !_encodedJoins.TryGetValue(previous, out var parts) || pieces.Length != parts.Length)
                continue;
            Cond same = Cond.True;
            for (int i = 0; i < parts.Length; i++)
            {
                var a = pieces[i];
                var b = parts[i];
                if (a == b) continue;
                if (a.Null != b.Null || !_encodedSources.TryGetValue(a.Text, out var left) ||
                    !_encodedSources.TryGetValue(b.Text, out var right))
                {
                    same = Cond.False;
                    break;
                }
                same = _s.And(same, _s.And(_s.Compare("=", left.Source, right.Source),
                    _s.Compare("=", left.Length, right.Length)));
            }
            if (same.K != false)
                _s.Defs.Append($"(assert (=> {same.Smt} (= {result.Smt} {earlier.Smt})))\n");
        }
    }

    Val EncodeUrl(SpanV data, State st, Frame f, int pc)
    {
        UseSpan(st, data, f.Method, pc);
        var n = _s.Resize(data.Length, 64, false);
        Val length = _s.Binary("bvudiv", _s.Binary("bvadd", ScaledBytes(data.Length, 4), Smt.Const(2, 64)), Smt.Const(3, 64));
        StringThrows(st, _s.Compare("bvule", length, Smt.Const(StorageLimits.ConcatLimit(nativeWidth), 64)),
            "Base64Url.EncodeToString exceeds the string length limit", f, pc);
        if (data.Length.K == 0) return LiteralString("");
        // Each four-character group reads three bytes from the snapshot
        // at the call. Zero-fill the last group and omit padding characters.
        string memory = MemoryVersion(st.Mem, data.Mem);
        string read = _s.MemFn($"(ite (bvult a {n.Smt}) ({memory} (bvadd {data.Start.Smt} a)) #x00)");
        string sextet = _s.MemFn($"""
            (let ((i (bvmul (bvlshr a (_ bv3 64)) (_ bv3 64))) (k ((_ extract 2 1) a)))
              (let ((bits (concat ({read} i) ({read} (bvadd i (_ bv1 64))) ({read} (bvadd i (_ bv2 64))))))
                ((_ zero_extend 2) (ite (= k #b00) ((_ extract 23 18) bits)
                  (ite (= k #b01) ((_ extract 17 12) bits)
                  (ite (= k #b10) ((_ extract 11 6) bits) ((_ extract 5 0) bits)))))))
            """.ReplaceLineEndings(" "));
        string bytes = _s.MemFn($"""
            (ite (= ((_ extract 0 0) a) #b1) #x00
              (let ((x ({sextet} a)))
                (ite (bvult x #x1a) (bvadd x #x41)
                (ite (bvult x #x34) (bvadd x #x47)
                (ite (bvult x #x3e) (bvsub x #x04)
                (ite (= x #x3e) #x2d #x5f))))))
            """.ReplaceLineEndings(" "));
        var token = StringFromBytes("Base64Url text", _s.Resize(length, 32, false), bytes);
        // Decoding copies the bytes as they were at the call, even if
        // the caller later overwrites the backing array.
        _urlTokens.Add(token.Span!, (data.Length, data.Start.K == 0 ? memory : read));
        if (data.Start.K == 0 && _utf8Results.Find(c => c.Bytes == memory) is { } encoded)
            _encodedSources[token.Span!] = (encoded.SourceId, data.Length);
        return token;
    }
}
