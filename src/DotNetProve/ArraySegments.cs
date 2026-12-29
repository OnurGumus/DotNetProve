// The span keeps the original array's memory. The array reference and
// element offset remain observable even for a zero-length segment.
sealed record SegmentV(Val Array, Val Offset);

sealed partial class Proof
{
    const string SegmentType = "System.ArraySegment`1";

    bool SegmentMember(Callee call, State st, Frame f, int pc, bool construct)
    {
        bool asSpan = !call.HasThis && call.Key.StartsWith("System.MemoryExtensions::AsSpan(" + SegmentType + "<", StringComparison.Ordinal);
        if (!asSpan && !call.Key.StartsWith(SegmentType + "::", StringComparison.Ordinal) || UsesZeroCore())
            return false;
        RequireFrameworkMember(call);
        var types = asSpan ? call.MethodArgs : call.TypeArgs;
        if (types.Length != 1) return false;
        string type = Subst(types[0], f.TypeArgs);
        var element = SlotOf(type);
        if (element.Kind != 's' || IsStruct(element) || FrameworkTime(type))
            throw new Unsupported("ArraySegment requires a scalar array");
        int stride = ArraySlot(type).ElemBytes;
        var stack = st.Stack;
        Val Pop() { var value = stack[^1]; stack.RemoveAt(stack.Count - 1); return value; }
        if (call.Key is SegmentType + "::.ctor(!0[])Void" or SegmentType + "::.ctor(!0[],Int32,Int32)Void")
        {
            Val? count = call.Sig.ParameterTypes.Length == 3 ? Pop() : null;
            Val start = count == null ? ZeroIndex : Pop();
            var array = Pop();
            var into = construct ? null : Pop().Held ?? throw new Unsupported("array segment constructor destination");
            NumericGuard(st, _s.Not(Smt.NullOf(array)), "makes a segment of a null array", f, pc, "System.ArgumentNullException");
            if (st.Path.K == false) return true;
            var source = array.Span ?? throw new Unsupported("segment of an unknown array");
            if (source.ElemBytes != stride) throw new Unsupported("segment element width");
            count ??= source.Length;
            NumericGuard(st, _s.And(_s.Compare("bvsge", start, ZeroIndex), _s.Compare("bvsge", count, ZeroIndex)),
                "negative array segment offset or count", f, pc, "System.ArgumentOutOfRangeException");
            NumericGuard(st, _s.And(_s.Compare("bvule", start, source.Length),
                _s.Compare("bvule", count, _s.Binary("bvsub", source.Length, start))),
                "array segment outside the array", f, pc, "System.ArgumentException");
            if (st.Path.K == false) return true;
            var view = SpanOfArray(st, array with { Null = null }, start, count, stride, f, pc)
                with { Segment = new(array, start) };
            if (into == null) stack.Add(view);
            else if (into.IsArg) st.Args[into.Index] = view;
            else st.Locals[into.Index] = view;
            return true;
        }
        if (construct || !asSpan && !call.HasThis) return false;
        var args = new Val[call.Sig.ParameterTypes.Length - (asSpan ? 1 : 0)];
        for (int i = args.Length - 1; i >= 0; i--) args[i] = Pop();
        var self = Pop();
        if (self.Held is { } h) self = h.IsArg ? st.Args[h.Index] : st.Locals[h.Index];
        if (self.Segment is not { } segment || self.Span is not { } span || span.ElemBytes != stride)
            throw new Unsupported("unknown ArraySegment receiver");
        if (asSpan)
        {
            if (args.Length == 0) stack.Add(self with { Segment = null });
            else if (args.Length <= 2 && call.Sig.ParameterTypes.Skip(1).All(p => p == "Int32"))
                stack.Add(SpanOfArray(st, self with { Segment = null }, args[0], args.Length == 2 ? args[1] : null, stride, f, pc));
            else throw new Unsupported("ArraySegment.AsSpan overload");
            return true;
        }
        switch (call.Key)
        {
            case SegmentType + "::get_Array()!0[]": stack.Add(segment.Array); break;
            case SegmentType + "::get_Offset()Int32": stack.Add(segment.Offset); break;
            case SegmentType + "::get_Count()Int32": stack.Add(span.Length); break;
            case SegmentType + "::get_Item(Int32)!0":
            case SegmentType + "::set_Item(Int32,!0)Void":
                NumericGuard(st, _s.Not(Smt.NullOf(segment.Array)), "indexing a default segment", f, pc, "System.InvalidOperationException");
                NumericGuard(st, _s.Compare("bvult", args[0], span.Length), "indexes a segment out of range", f, pc,
                    "System.ArgumentOutOfRangeException");
                if (st.Path.K == false) break;
                var offset = _s.Binary("bvadd", span.Start, ScaledBytes(_s.Resize(args[0], 64, false), stride));
                var at = new RefV(span.Mem, offset);
                if (args.Length == 1) stack.Add(Load(st, at, element, f, pc));
                else Store(st, at, args[1], stride, f, pc, element);
                break;
            default: throw new Unsupported("a call to " + call.Key);
        }
        return true;
    }
}
