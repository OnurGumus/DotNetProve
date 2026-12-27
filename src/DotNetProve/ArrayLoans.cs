using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    const string ArrayAsSpan = "System.MemoryExtensions::AsSpan(!!0[],Int32,Int32)System.Span`1<!!0>`1";
    const string ArraySpanCtor = "System.Span`1::.ctor(!0[],Int32,Int32)Void";
    const string ArrayReadOnlyCtor = "System.ReadOnlySpan`1::.ctor(!0[],Int32,Int32)Void";

    const string ArrayAsSpanTail = "System.MemoryExtensions::AsSpan(!!0[],Int32)System.Span`1<!!0>`1";
    const string ArrayAsSpanFull = "System.MemoryExtensions::AsSpan(!!0[])System.Span`1<!!0>`1";
    const string FullSpanCtor = "System.Span`1::.ctor(!0[])Void";
    const string FullReadOnlyCtor = "System.ReadOnlySpan`1::.ctor(!0[])Void";
    const string ArrayToSpan = "System.Span`1::op_Implicit(!0[])System.Span`1<!0>";
    const string ArrayToReadOnly = "System.ReadOnlySpan`1::op_Implicit(!0[])System.ReadOnlySpan`1<!0>";
    const string AsReadOnlySpan = "System.Span`1::op_Implicit(System.Span`1<!0>)System.ReadOnlySpan`1<!0>";

    const string SpanCopyTo = "System.Span`1::CopyTo(System.Span`1<!0>)Void";
    const string ReadOnlyCopyTo = "System.ReadOnlySpan`1::CopyTo(System.Span`1<!0>)Void";
    const string ArrayCopyToSpan = "System.MemoryExtensions::CopyTo(!!0[],System.Span`1<!!0>)Void`1";

    const string SpanSlice = "System.Span`1::Slice(Int32,Int32)System.Span`1<!0>";
    const string ReadOnlySlice = "System.ReadOnlySpan`1::Slice(Int32,Int32)System.ReadOnlySpan`1<!0>";
    const string SpanTail = "System.Span`1::Slice(Int32)System.Span`1<!0>";
    const string ReadOnlyTail = "System.ReadOnlySpan`1::Slice(Int32)System.ReadOnlySpan`1<!0>";

    // Only a direct projection with literal bounds can preserve disjoint
    // caller loans. A more general body may access the whole array.
    static bool OnlySlicesArgument(List<Instruction> code) =>
        code.Count is 5 or 6 && RangeConstant(code[1]) != null && RangeConstant(code[2]) != null &&
        (code[0].Argument == 0 && code[3] is { Code: ILOpCode.Call, Call: ArrayAsSpan } or
            { Code: ILOpCode.Newobj, Call: ArraySpanCtor or ArrayReadOnlyCtor } ||
         code[0] is { Code: ILOpCode.Ldarga or ILOpCode.Ldarga_s, Operand: 0 } &&
            code[3] is { Code: ILOpCode.Call, Call: SpanSlice or ReadOnlySlice }) &&
        (code.Count == 5 || code[4] is { Code: ILOpCode.Call, Call: AsReadOnlySpan }) &&
        code[^1].Code == ILOpCode.Ret;

    // Independent read-only enumerators can cover identical storage.
    // Moving one cursor ends only references to that cursor's Current.
    readonly record struct ArrayRange(Lifetime Root, int? Start, int? Count,
        Lifetime Ancestors = 0, int CursorSite = -1, int Field = 0)
    {
        // References to numbers do not share a bit with spans.
        public const int Reference = -2;

        // A nonzero Field is the token of a scalar field of the root object.
        // Different fields, or a field and an array element, never overlap.
        // The start is relative to the frame's source array or span.
        // Never recover an exact start from a dynamic parent offset.
        public ArrayRange Child(Lifetime parent, int? offset, int? count)
        {
            int start = OwnershipRules.SliceStart(Start ?? -1, offset ?? -1);
            if (count == null && Count is int length && offset is int at && at <= length)
                count = length - at;
            return new(Root, start < 0 ? null : start, count, Ancestors | parent);
        }

        public bool Overlaps(ArrayRange other)
        {
            if (Root != other.Root || Field != other.Field || Count == 0 || other.Count == 0) return false;
            return Start is not int a || Count is not int n || other.Start is not int b ||
                other.Count is not int m || !OwnershipRules.DisjointRanges(a, n, b, m);
        }
    }

    // The same array can be reached by several local aliases. Only use a
    // literal if every incoming edge executed that load on the way here.
    static int? RangeConstant(Instruction load)
    {
        int value = load.Code switch
        {
            >= ILOpCode.Ldc_i4_0 and <= ILOpCode.Ldc_i4_8 => load.Code - ILOpCode.Ldc_i4_0,
            ILOpCode.Ldc_i4_s => unchecked((sbyte)load.Operand),
            ILOpCode.Ldc_i4 => load.Operand,
            _ => -1
        };
        return value >= 0 ? value : null;
    }

    static bool SimpleLoad(Instruction i) => i.LoadsLocal || i.Argument >= 0 ||
        i.Code is >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4;

    // C# stores the result of AsSpan or Slice in a temporary to take
    // its address for CopyTo. This use only needs a shared source, even
    // when the destination is another inline slice.
    static bool CopySource(Dictionary<int, Instruction> code, int pc)
    {
        var store = code[pc];
        if (!store.StoresLocal || code[store.End] is not { Code: ILOpCode.Ldloca or ILOpCode.Ldloca_s } address ||
            address.Local != store.Local) return false;
        var next = code[address.End];
        while (SimpleLoad(next) || next.Code is ILOpCode.Ldloca or ILOpCode.Ldloca_s or ILOpCode.Ldarga or ILOpCode.Ldarga_s)
            next = code[next.End];
        if (next is { Code: ILOpCode.Call, Call: ArrayAsSpan or ArrayAsSpanTail or ArrayAsSpanFull or ArrayToSpan or SpanSlice or SpanTail })
        {
            next = code[next.End];
            // Each further Slice on the destination needs its own addressable
            // temporary. Only follow the immediate store/address pair.
            while (next.StoresLocal && code[next.End] is { Code: ILOpCode.Ldloca or ILOpCode.Ldloca_s } temp &&
                temp.Local == next.Local && SpanOperation(code, temp.End) is { Call: SpanSlice or SpanTail } slice)
                next = code[slice.End];
        }
        return next is { Code: ILOpCode.Call, Call: SpanCopyTo };
    }

    // Consume a complete span operation so a local or parameter address
    // never escapes onto the general evaluation stack.
    static Instruction? SpanOperation(Dictionary<int, Instruction> code, int pc)
    {
        var first = code[pc];
        if (first is { Code: ILOpCode.Call, Call: "System.Span`1::get_Length()Int32"
            or "System.ReadOnlySpan`1::get_Length()Int32" or "System.Span`1::get_IsEmpty()Boolean"
            or "System.ReadOnlySpan`1::get_IsEmpty()Boolean" or SpanEnumerator or ReadOnlyEnumerator
            or SpanMoveNext or ReadOnlyMoveNext or SpanCurrent or ReadOnlyCurrent }) return first;
        if (!SimpleLoad(first)) return null;
        var second = code[first.End];
        if (second is { Code: ILOpCode.Call, Call: "System.Span`1::get_Item(Int32)!0&"
            or "System.ReadOnlySpan`1::get_Item(Int32)!0&" or FullSpanCtor or FullReadOnlyCtor
            or SpanTail or ReadOnlyTail }) return second;
        if (!SimpleLoad(second)) return null;
        var third = code[second.End];
        if (third is { Code: ILOpCode.Call, Call: SpanSlice or ReadOnlySlice }) return third;
        if (!SimpleLoad(third)) return null;
        var ctor = code[third.End];
        return ctor is { Code: ILOpCode.Call, Call: ArraySpanCtor or ArrayReadOnlyCtor } ? ctor : null;
    }

    bool ScalarSpanOperation(Module m, Instruction op)
    {
        var callee = world.Resolve(m, MetadataTokens.EntityHandle(op.Operand));
        if (!ZeroArraySpan(callee)) RequireFrameworkMember(callee);
        var args = callee.MethodArgs.Length == 0 ? callee.TypeArgs : callee.MethodArgs;
        return args is [var element] && PrimitiveRules.Scalar(element);
    }
}
