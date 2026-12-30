using System.Collections.Immutable;

// A frame is fixed on entry. A segment names a physical region and a
// half-open byte interval, so stores through aliases use the same check.
sealed record WriteSegment(int Region, Val Start, Val End);
sealed class WriteFrame(ImmutableDictionary<int, string> entry, bool loop = false)
{
    public readonly Dictionary<int, WriteSegment> Segments = new();
    public readonly bool Loop = loop;
    public bool Pure { get; init; }
    public int[] Receivers { get; init; } = [];
    public bool OnEntry(int region) => entry.ContainsKey(region);
}

sealed partial class Proof
{
    const string ReadOnlyMarker = "Prove::ReadOnly(!!0[])Void`1";
    const string Modifies = "Prove::Modifies(!!0[],Int32,Int32)Void`1";
    readonly HashSet<MethodRef> _framedMethods = new();
    // Inline calls inherit all enclosing frames. Modular calls have to
    // fit their own declared writes inside each of them.
    Stack<WriteFrame> _frames = new();

    void DeclareSegment(WriteFrame frame, State st, Frame f, int pc, bool readOnly = false)
    {
        if (readOnly) st.Stack.AddRange([Smt.Const(0, 32), Smt.Const(0, 32)]);
        if (st.Stack.Count != 3)
            throw new Unsupported("an invalid Prove.Modifies stack");
        Val array = st.Stack[0], lo = st.Stack[1], hi = st.Stack[2];
        st.Stack.Clear();
        if (array.IsNullLiteral)
        {
            Oblige(st, Cond.False, "Prove.Modifies on null", f.Method, pc);
            st.Path = Cond.False;
            return;
        }
        if (array.Span is not { } a || a.Start.K != 0 || !frame.OnEntry(a.Mem)
            || lo.Width != 32 || hi.Width != 32)
            throw new Unsupported("Prove.Modifies needs an array present on entry and Int32 bounds");
        Cond valid = _s.And(_s.Not(Smt.NullOf(array)), _s.And(_s.Compare("bvule", lo, hi),
            _s.Compare("bvule", hi, a.Length)));
        // Unsigned comparisons reject negative bounds since Length <= Int32.MaxValue.
        var pass = f.Pass;
        if (pass?.CallSite is not null)
            Oblige(st, valid, $"invalid Prove.Modifies range for {Short(f.Method.Key)}", pass.Caller, pass.CallSitePc);
        else
            Oblige(st, valid, "invalid Prove.Modifies range", f.Method, pc);
        st.Path = _s.And(st.Path, valid);
        Val Offset(Val index) => _s.Binary("bvmul", _s.Resize(index, 64, false), Smt.Const((ulong)a.ElemBytes, 64));
        if (!frame.Segments.TryAdd(pc, new(a.Mem, Offset(lo), Offset(hi))))
            throw new Unsupported("a Prove.Modifies declaration reached on multiple paths");
    }

    bool Protected(WriteFrame frame, int region) => !frame.Receivers.Contains(region) &&
        (frame.OnEntry(region) || _regions[region].PreExisting || frame.Pure && _constantMem.ContainsKey(region));

    // One arbitrary byte suffices to prove containment in the union,
    // including a write that spans adjacent declared intervals.
    int _frameBytes;
    void CheckWrite(State st, int region, Val start, Val end, MethodRef method, int pc, ProofCaller? caller = null)
    {
        foreach (var frame in _frames)
        {
            if (!Protected(frame, region)) continue;
            if (frame.Pure)
            {
                // A conditional collection update has an empty range when
                // the operation leaves the table untouched.
                CheckPurity(st, _s.Compare("=", start, end), "writes to pre-existing memory", method, pc, caller);
                continue;
            }
            if (_quiet > 0)
                throw new Unsupported("a write in a contract expression under Prove.Modifies");
            var at = _s.Fresh($"frameByte{_frameBytes++}", 64);
            Cond Inside(Val lo, Val hi) => _s.And(_s.Compare("bvule", lo, at), _s.Compare("bvult", at, hi));
            Cond allowed = Cond.False;
            foreach (var segment in frame.Segments.Values)
                if (segment.Region == region)
                    allowed = _s.Or(allowed, Inside(segment.Start, segment.End));
            Oblige(st, _s.Or(_s.Not(Inside(start, end)), allowed),
                frame.Loop ? "writes outside loop Prove.Modifies" : "writes outside Prove.Modifies", method, pc);
        }
    }

    // Change only bytes in the declared union. Outside, use the exact
    // function from before the call or loop, including earlier writes.
    ImmutableDictionary<int, string> RestrictWrites(WriteFrame frame,
        ImmutableDictionary<int, string> before, ImmutableDictionary<int, string> after)
    {
        foreach (var (region, next) in after)
        {
            if (!Protected(frame, region)) continue;
            string prev = before.TryGetValue(region, out var fn) ? fn : Initial(region);
            if (prev == next) continue;
            string body = $"({prev} a)";
            Cond empty = Cond.True;
            foreach (var segment in frame.Segments.Values)
            {
                if (segment.Region != region) continue;
                Cond same = _s.Compare("=", segment.Start, segment.End);
                if (same.K == true) continue;
                empty = _s.And(empty, same);
                body = $"(ite (and (bvule {segment.Start.Smt} a) (bvult a {segment.End.Smt})) ({next} a) {body})";
            }
            string restricted = empty.K == true ? prev : _s.MemFn(body);
            // The byte-count model is separate from the memory function.
            // Bounds can coincide only under the caller's path conditions.
            // Keep the old count then, and the havoc count otherwise.
            if (_countedByte is not null && empty.K != true)
                _counts[(region, restricted)] = _s.Ite(empty, ByteCount(region, prev), ByteCount(region, next));
            after = after.SetItem(region, restricted);
        }
        return after;
    }

    // No body is available to infer a smaller write set. Forget writable
    // arguments before applying Ensures, including when the body looks pure.
    ImmutableDictionary<int, string> BoundaryMemory(MethodRef method, Val[] args,
        ImmutableDictionary<int, string> mem)
    {
        if (method.M.RequiresPurity(method.H)) return mem;
        var sig = method.M.R.GetMethodDefinition(method.H).DecodeSignature(new TypeText(method.M), null);
        var ownership = OwnershipOf(method);
        int offset = sig.Header.IsInstance ? 1 : 0;
        for (int i = 0; i < args.Length; i++)
        {
            if (ownership.Lends(i) || args[i].IsNullLiteral) continue;
            string type = i < offset ? DeclaringType(method) : sig.ParameterTypes[i - offset];
            if (OpaqueValue(type) && Primitive(type) is not ("IntPtr" or "UIntPtr")) continue;
            if (_frames.Count != 0)
                throw new Unsupported($"a trusted call to {Short(method.Key)} without Prove.Modifies inside a frame");
            // A reference graph or an array with an unknown identity can
            // alias other regions. A known scalar array has no children.
            if (!PrimitiveArray(type) || WholeArray(args[i]) is not int region)
                return Havoc(mem, keepRecords: true, call: true);
            if (!_constantMem.ContainsKey(region))
                mem = mem.SetItem(region, _s.FreshMem($"havoc{_havocs++}"));
        }
        return mem;
    }

    ImmutableDictionary<int, string> AfterCall(MethodRef method, Val[] args, Pass pass,
        ImmutableDictionary<int, string> mem, Cond path, PublishedEffects? effects, bool trustedBoundary)
    {
        if (trustedBoundary && pass.Writes == null) return BoundaryMemory(method, args, mem);
        if (!trustedBoundary && !WritesMemory(method)) return mem;
        // Invoke already put the callee in Relies. A failed or skipped
        // proof invalidates every caller using its purity guarantee.
        if (method.M.RequiresPurity(method.H))
        {
            if (!IsCtor(method)) return mem;
            if (args[0].Ref is { } receiver && !_frames.Any(frame => Protected(frame, receiver.Mem)))
            {
                // The initialized object could now hold a reference to
                // another object allocated by the caller.
                _escapedAll = true;
                return mem.SetItem(receiver.Mem, _s.FreshMem($"havoc{_havocs++}"));
            }
        }
        Unsupported UnknownEffect(string reason = "write memory") =>
            new($"cannot establish {PurityPromise} across a call to {Short(method.Key)} that may {reason}");
        if (!trustedBoundary && _purity != null && (pass.Writes is null || WritesMemory(method, outsideFrame: true)))
        {
            if (!Feasible(path)) return mem;
            throw pass.Writes is null ? UnknownEffect() : UnknownEffect("have effects outside Prove.Modifies");
        }
        if (pass.Writes is not { } frame)
        {
            if (_frames.Count != 0)
                throw new Unsupported($"a writing call to {Short(method.Key)} without Prove.Modifies inside a frame");
            // A validated set covers every caller-visible store.
            if (effects != null) return ApplyPublications(mem, method, args, effects);
            return HavocReached(mem, args, method);
        }
        var changed = mem;
        var caller = new State { Path = path, Stack = [] };
        foreach (var segment in frame.Segments.Values)
        {
            // A declared range permits a write without proving one.
            // Fresh storage may change. An empty range changes nothing.
            if (_purity != null && Protected(_purity, segment.Region))
            {
                Cond nonempty = _s.Not(_s.Compare("=", segment.Start, segment.End));
                if (Feasible(_s.And(path, nonempty))) throw UnknownEffect();
                continue;
            }
            CheckWrite(caller, segment.Region, segment.Start, segment.End, pass.Caller, pass.CallSitePc);
            if (changed[segment.Region] == mem[segment.Region])
                changed = changed.SetItem(segment.Region, _s.FreshMem($"havoc{_havocs++}"));
        }
        return RestrictWrites(frame, mem, changed);
    }
}
