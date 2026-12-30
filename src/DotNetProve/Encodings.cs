using System.Buffers.Text;
using System.Reflection.Metadata;
using System.Text;

sealed partial class Proof
{
    const string Utf8Text = "System.Text.Encoding::GetString(Byte[])String";
    const string UrlValid = "System.Buffers.Text.Base64Url::IsValid(System.ReadOnlySpan`1<Char>)Boolean";
    const string UrlBytes = "System.Buffers.Text.Base64Url::DecodeFromChars(System.ReadOnlySpan`1<Char>)Byte[]";
    const string Utf8Bytes = "System.Text.Encoding::GetBytes(String)Byte[]";
    const string Base64UrlText = "System.Buffers.Text.Base64Url::EncodeToString(System.ReadOnlySpan`1<Byte>)String";
    static readonly Val Utf8Instance = Smt.Mixed with { Null = Cond.False };
    sealed record EncodedBytes(SpanV Source, Val SourceId, string Bytes, Val Length, Cond Path);
    readonly List<EncodedBytes> _utf8Results = [];
    // Keyed by the complete immutable token span, never a prefix or slice.
    readonly Dictionary<SpanV, (Val Length, string Bytes)> _urlTokens = [];

    bool EncodingMember(Module m, EntityHandle target, Callee c, State st, Frame f, int pc)
    {
        if (c.Key is not (Utf8Getter or Utf8Bytes or Utf8Text or Base64UrlText or UrlValid or UrlBytes) || UsesZeroCore()
            || c.HasThis != (c.Key is Utf8Bytes or Utf8Text) || target.Kind != HandleKind.MemberReference
            || !FrameworkTypeReference(m, m.R.GetMemberReference((MemberReferenceHandle)target).Parent, "System.Runtime"))
            return false;
        RequireFrameworkMember(c);
        var stack = st.Stack;
        if (c.HasThis && !ReferenceEquals(stack[^2], Utf8Instance)) return false;
        if (_indices.Count != 0 || _mapping != 0 || _constructing != 0 || f.NoAlloc || f.NoOverflow || _rules != null)
            throw new Unsupported(Short(c.Key) + " in a repeated predicate, constructor, decision table or resource check");
        if (c.Key == Utf8Getter)
        {
            stack.Add(Utf8Instance);
            return true;
        }
        Val input = stack[^1];
        stack.RemoveAt(stack.Count - 1);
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
        stack.RemoveAt(stack.Count - 1);
        StringThrows(st, _s.Not(Smt.NullOf(input)), $"Encoding.UTF8.{MethodName(c.Key)} with null input", f, pc, "System.ArgumentNullException");
        if (st.Path.K == false) return true;
        if (c.Key == Utf8Text)
        {
            stack.Add(ReadUtf8(input, st, f, pc));
            return true;
        }
        var text = Text(input, c.Key);
        Val length;
        string bytes;
        if (LiteralText(input) is { Length: <= 256 } literal)
        {
            var actual = Encoding.UTF8.GetBytes(literal);
            length = Smt.Const((ulong)actual.Length, 32);
            bytes = LiteralBytes(actual);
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
        var result = NewArray(st, "Byte", length, f.Method, pc, shareEmpty: true);
        st.Mem = st.Mem.SetItem(result.Span!.Mem, bytes);
        stack.Add(result);
        return true;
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

    Val ReadUtf8(Val input, State st, Frame f, int pc)
    {
        if (input.Span is not { ElemBytes: 1, Start.K: 0 } span)
            throw new Unsupported("Encoding.UTF8.GetString on an unknown byte array");
        var length = ReadArrayLength(st, input, f, pc);
        var bytes = MemoryVersion(st.Mem, span.Mem);
        if (length.K == 0) return LiteralString("");
        if (_literalBytes.TryGetValue(bytes, out var literal) && (ulong)literal.Length == length.K)
            return ComputedLiteral(Encoding.UTF8.GetString(literal));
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
