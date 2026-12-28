using System.Reflection.Metadata;
using System.Text;

sealed partial class Proof
{
    const string Utf8Bytes = "System.Text.Encoding::GetBytes(String)Byte[]";
    const string Base64UrlText = "System.Buffers.Text.Base64Url::EncodeToString(System.ReadOnlySpan`1<Byte>)String";
    static readonly Val Utf8Instance = Smt.Mixed with { Null = Cond.False };
    sealed record EncodedBytes(string? Source, string Bytes, Val Length, Cond Path);
    readonly List<EncodedBytes> _utf8Results = [];

    bool EncodingMember(Module m, EntityHandle target, Callee c, State st, Frame f, int pc)
    {
        if (c.Key is not (Utf8Getter or Utf8Bytes or Base64UrlText) || UsesZeroCore()
            || c.HasThis != (c.Key == Utf8Bytes) || target.Kind != HandleKind.MemberReference
            || !FrameworkTypeReference(m, m.R.GetMemberReference((MemberReferenceHandle)target).Parent, "System.Runtime"))
            return false;
        RequireFrameworkMember(c);
        var stack = st.Stack;
        if (c.Key == Utf8Bytes && !ReferenceEquals(stack[^2], Utf8Instance)) return false;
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
        stack.RemoveAt(stack.Count - 1);
        StringThrows(st, _s.Not(Smt.NullOf(input)), "Encoding.UTF8.GetBytes with null input", f, pc, "System.ArgumentNullException");
        if (st.Path.K == false) return true;
        var text = Text(input, c.Key);
        Val length;
        string bytes;
        if (LiteralText(input) is { Length: <= 256 } literal)
        {
            var actual = Encoding.UTF8.GetBytes(literal);
            length = Smt.Const((ulong)actual.Length, 32);
            bytes = ZeroMem();
            for (int i = 0; i < actual.Length; i++)
                bytes = _s.MemFn($"(ite (= a (_ bv{i} 64)) (_ bv{actual[i]} 8) ({bytes} a))");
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
            _utf8Results.Add(new(text.Id?.Smt, bytes, length, st.Path));
        }
        var result = NewArray(st, "Byte", length, f.Method, pc, shareEmpty: true);
        st.Mem = st.Mem.SetItem(result.Span!.Mem, bytes);
        stack.Add(result);
        return true;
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
        return StringFromBytes("Base64Url text", _s.Resize(length, 32, false), bytes);
    }
}
