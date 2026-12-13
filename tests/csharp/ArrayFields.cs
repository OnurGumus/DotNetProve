// Arrays held in fields: each field holds an array's id; a field read
// gives one of the arrays it can be (an input, one met in another field,
// one the spec made and stored, one not seen yet), or null.
#nullable enable
using System;
using System.Diagnostics.Contracts;

public sealed class IntStack
{
    int[] _items;
    int _count;
    // Checking the non-null array field also exposes the missing capacity guard.
    [ProveFails("makes an array of negative length|makes an array longer than Array.MaxLength")]
    public IntStack(int capacity) { _items = new int[capacity]; }
    public int Count => _count;
    public int Capacity => _items.Length;
    public bool TryPush(int x)
    {
        if (_count >= _items.Length)
            return false;
        _items[_count++] = x;
        return true;
    }
    public int Peek() => _items[_count - 1];
}

public sealed class IntBuffer
{
    public int[] Data = new int[0];
    public byte[]? Bytes;
}

public struct IntWindow { public int[] Items; public int Start; }

public static class ArrayFieldSpecs
{
    // A stack the spec makes: its array is the one its constructor made.
    [Prove] static bool PushThenPeek()
    {
        var s = new IntStack(4);
        if (!s.TryPush(7)) return false;
        return s.Peek() == 7 && s.Capacity == 4;
    }
    [Prove] static bool PushFull()
    {
        var s = new IntStack(1);
        s.TryPush(1);
        return !s.TryPush(2);
    }
    // A field's array: any length, never negative.
    [Prove] static bool LengthNonNeg(IntBuffer b) => b.Data.Length >= 0;
    // Read twice, the same array.
    [Prove] static bool SameTwice(IntBuffer b) => b.Data.Length == 0 || b.Data[0] == b.Data[0];
    [Prove] static bool SameRef(IntBuffer b) => (object)b.Data == b.Data;
    // A write through the field is seen by the next read.
    [Prove] static bool WriteRead(IntBuffer b)
    {
        if (b.Data.Length == 0) return true;
        b.Data[0] = 5;
        return b.Data[0] == 5;
    }
    // An index past its end throws.
    [ProveFails("reads an array out of range|reads outside its memory")] static int PastEnd(IntBuffer b) => b.Data[0];
    // A nullable array field may be null.
    [ProveFails("null")] static int NullableArrayLength(IntBuffer b) => b.Bytes!.Length;
    [Prove] static bool NullChecked(IntBuffer b) => b.Bytes == null || b.Bytes.Length >= 0;
    // Two objects' fields may hold one array: a write through one is seen
    // through the other.
    [ProveFails("returns false")] static bool TwoBuffers(IntBuffer a, IntBuffer b)
    {
        if (a.Data.Length == 0 || b.Data.Length == 0) return true;
        b.Data[0] = 1;
        a.Data[0] = 2;
        return b.Data[0] == 1;
    }
    // The field may hold the array passed in.
    [ProveFails("returns false")] static bool InputAlias(IntBuffer b, int[] xs)
    {
        if (xs.Length == 0 || b.Data.Length == 0) return true;
        xs[0] = 1;
        b.Data[0] = 2;
        return xs[0] == 1;
    }
    // An array stored is the one read back.
    [Prove] static bool StoreRead(IntBuffer b, int[] xs)
    {
        b.Data = xs;
        return (object)b.Data == xs && b.Data.Length == xs.Length;
    }
    [Prove] static bool StoreNew(IntBuffer b)
    {
        b.Data = new int[3];
        b.Data[1] = 9;
        return b.Data.Length == 3 && b.Data[1] == 9 && b.Data[0] == 0;
    }
    // A struct's array field.
    [Prove] static bool ArrayInStruct(IntWindow w) => w.Items == null || w.Items.Length >= 0;
    [ProveFails("null")] static int StructMayBeNull(IntWindow w) => w.Items.Length;
    // Joined paths: one of two arrays, still usable.
    [Prove] static bool Joined(IntBuffer a, IntBuffer b, bool pick)
    {
        int[] d = pick ? a.Data : b.Data;
        return d.Length >= 0;
    }
    [Prove] static bool JoinedWrite(IntBuffer a, IntBuffer b, bool pick)
    {
        int[] d = pick ? a.Data : b.Data;
        if (d.Length == 0) return true;
        d[0] = 4;
        return d[0] == 4;
    }
}

// An invariant over an array field: every method keeps it, and relies on it.
public sealed class BoundedStack
{
    readonly int[] _items;
    int _count;

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(_count >= 0 && _count <= _items.Length);

    public BoundedStack(int capacity)
    {
        Contract.Requires(capacity >= 0 && capacity <= int.MaxValue / sizeof(int));
        _items = new int[capacity];
    }

    public int Count => _count;
    public bool IsFull => _count == _items.Length;

    public void Push(int x)
    {
        Contract.Requires(!IsFull);
        Contract.Ensures(Count == Contract.OldValue(Count) + 1);
        _items[_count++] = x;
    }

    public int Pop()
    {
        Contract.Requires(Count > 0);
        Contract.Ensures(Count == Contract.OldValue(Count) - 1);
        return _items[--_count];
    }

    // Unguarded: the array may be full.
    [ProveFails("writes an array out of range|writes outside its memory|breaks the invariant")]
    public void PushUnchecked(int x) => _items[_count++] = x;

    // Breaks the invariant: Count past the array.
    [ProveFails("breaks the invariant of BoundedStack")]
    public void Skip() => _count++;

    // Writes the array, through a call: what the caller read is gone.
    public void Clear()
    {
        Contract.Ensures(Count == 0);
        if (_count > 0)
            _items[0] = 0;
        _count = 0;
    }
}

public sealed class ArrayHolder
{
    public int[] Items = new int[1];
    public void FillItems(int v)
    {
        Contract.Ensures(true);
        if (Items.Length > 0)
            Items[0] = v;
    }
}

public static class ArrayFieldSpecs2
{
    // A contracted call writes the array: the old value is unknown.
    [ProveFails("returns false")] static bool AfterCall(ArrayHolder h)
    {
        if (h.Items.Length == 0) return true;
        int before = h.Items[0];
        h.FillItems(3);
        // (The call may have stored another array, or null.)
        return h.Items == null || h.Items.Length == 0 || h.Items[0] == before;
    }
    // ...and the array read before it, kept in a local, too.
    [ProveFails("returns false")] static bool LocalAfterCall(ArrayHolder h)
    {
        int[] a = h.Items;
        if (a.Length == 0) return true;
        a[0] = 1;
        h.FillItems(3);
        return a[0] == 1;
    }
    // Five buffers: more arrays than modelled.
    [ProveFails("reaches more")] static int Five(IntBuffer a, IntBuffer b, IntBuffer c, IntBuffer d, IntBuffer e)
        => a.Data.Length + b.Data.Length + c.Data.Length + d.Data.Length + e.Data.Length;
    // An array made here and stored in an input's field: the field holds it.
    [Prove] static bool Escaped(IntBuffer a, IntBuffer b)
    {
        int[] mine = new int[2];
        a.Data = mine;
        return b.Data.Length >= 0;
    }
    // Spans over memory a field's array may own: refused.
    [ProveFails("skipped: may be over a field of b")] static bool SpanAndField(IntBuffer b, Span<int> s)
    {
        if (s.Length == 0 || b.Data.Length == 0) return true;
        s[0] = 1;
        b.Data[0] = 2;
        return s[0] == 1;
    }
    [ProveFails("skipped: a span input may be over it")] static bool SpanAndStruct(IntWindow w, Span<int> s)
    {
        if (s.Length == 0 || w.Items == null || w.Items.Length == 0) return true;
        s[0] = 1;
        w.Items[0] = 2;
        return s[0] == 1;
    }
    // A Span over a field's array: its memory.
    [Prove] static bool AsSpan(IntBuffer b)
    {
        if (b.Data.Length == 0) return true;
        Span<int> s = b.Data;
        s[0] = 8;
        return b.Data[0] == 8;
    }
}

public static class ArrayInputJoins
{
    // Two input arrays met where paths join: one of either, still usable.
    [Prove] static bool PickWrite(int[] xs, int[] ys, bool pick)
    {
        int[] d = pick ? xs : ys;
        if (d.Length == 0) return true;
        d[0] = 6;
        return d[0] == 6;
    }
    [ProveFails("returns false")] static bool PickOther(int[] xs, int[] ys, bool pick)
    {
        if (xs.Length == 0) return true;
        int[] d = pick ? xs : ys;
        if (d.Length == 0) return true;
        xs[0] = 1;
        d[0] = 2;
        return xs[0] == 1;
    }
    // Spans of either, met: usable too.
    [Prove] static bool PickSpan(int[] xs, int[] ys, bool pick)
    {
        Span<int> s = pick ? xs : ys;
        if (s.Length == 0) return true;
        s[0] = 5;
        return s[0] == 5;
    }
}

// The name UIntPtr also denotes nuint in decoded signatures.
enum UIntPtr : byte { Zero }
namespace System { enum UIntPtr : byte { Zero } }
sealed class AmbiguousBuffer { public UIntPtr[] Data = new UIntPtr[1]; }
static class AmbiguousArrays
{
    [ProveFails("skipped: ambiguous element type UIntPtr")]
    static bool NativeAlias(nuint[] a, nint[] b) => (object)a != (object)b;

    [ProveFails("skipped: ambiguous element type System.UIntPtr")]
    static bool QualifiedEnumAlias(System.UIntPtr[] a, byte[] b) => (object)a != (object)b;

    [ProveFails("skipped: ambiguous element type UIntPtr")]
    static bool EnumFieldAlias(AmbiguousBuffer h, byte[] a)
    {
        if (a.Length == 0 || h.Data.Length == 0) return true;
        a[0] = 1;
        h.Data[0] = UIntPtr.Zero;
        return a[0] == 1;
    }
}

namespace Microsoft.FSharp.Collections
{
    static class ArrayModule
    {
        public static T[] ZeroCreate<T>(int n) => new T[0];
        [ProveFails("returns false")] static bool LocalZeroCreate() => ZeroCreate<int>(1).Length == 1;
    }
}

sealed class ArrayInvariant
{
    private ArrayInvariant() { }
    public readonly int[] Data = new int[1];

    [ContractInvariantMethod]
    void Invariant() => Contract.Invariant(Data.Length == 1 && Data[0] == 0);
}

static class ArrayInvariantCalls
{
    [ProveFails("skipped: reading array contents in an object invariant")]
    static bool IsZero(ArrayInvariant h)
    {
        Contract.Ensures(Contract.Result<bool>());
        return h.Data[0] == 0;
    }

    [ProveFails("skipped: reading array contents in an object invariant")]
    static bool ChangedThroughAlias(ArrayInvariant h, int[] a)
    {
        if (a.Length == 0) return true;
        a[0] = 1;
        return IsZero(h);
    }
}

static class ArrayFactories
{
    static IntWindow Window(int[] xs)
    {
        Prove.Modifies(xs, 0, 0);
        Contract.Ensures(Contract.Result<IntWindow>().Items == xs);
        return new IntWindow { Items = xs };
    }

    static IntBuffer Buffer(int[] xs)
    {
        Prove.Modifies(xs, 0, 0);
        Contract.Ensures(Contract.Result<IntBuffer>().Data == xs);
        return new IntBuffer { Data = xs };
    }

    [ProveFails("returns false")] static bool WindowWrongLength() => Window(new int[1]).Items.Length == 99;
    [ProveFails("returns false")] static bool BufferWrongLength() => Buffer(new int[1]).Data.Length == 99;
    [Prove] static bool WindowLength() => Window(new int[1]).Items.Length == 1;
    [Prove] static bool BufferLength() => Buffer(new int[1]).Data.Length == 1;
}

public static class ArrayInputIds
{
    // Two input arrays may be one, even in a spec that writes nothing.
    [ProveFails("returns false")] static bool InputsDiffer(int[] xs, int[] ys) => xs != ys;
    [ProveFails("returns false")] static bool InputsDifferRefEq(int[] xs, int[] ys) => !ReferenceEquals(xs, ys);
    [ProveFails("returns false")] static bool InputsDifferJoin(int[] xs, int[] ys, bool p) { int[] d = p ? xs : ys; return p || d != xs; }
    [ProveFails("returns false")] static bool BothAlias(IntBuffer b, int[] xs, int[] ys)
    {
        if (b.Data == xs && b.Data == ys) return false;
        return true;
    }
    // Unless the spec says they are separate.
    [Prove, SeparateInputs] static bool SeparateDiffer(int[] xs, int[] ys) => xs != ys;
    [Prove] static bool SameIsSame(int[] xs) => xs == xs;
}

public static class SeparateCallee
{
    // Proved taking s over none of b's arrays.
    [SeparateInputs] static void FillSeparateBuffer(IntBuffer b, Span<int> s)
    {
        Contract.Requires(s.Length > 0 && b.Data.Length > 0);
        Contract.Ensures(s[0] == 1);
        s[0] = 1;
        b.Data[0] = 2;
    }
    // A caller can't pass a span over b.Data to it and trust that.
    [ProveFails("skipped: a span over an array passed to")] static bool OverField(IntBuffer b)
    {
        if (b.Data.Length == 0) return true;
        FillSeparateBuffer(b, b.Data);
        return b.Data[0] == 1;
    }
    // Nor next to a struct holding it, passed by value.
    [SeparateInputs] static bool FillSeparateWindow(Span<int> s, IntWindow w)
    {
        Contract.Ensures(Contract.Result<bool>());
        if (s.Length == 0 || w.Items == null || w.Items.Length == 0) return true;
        s[0] = 1;
        w.Items[0] = 2;
        return s[0] == 1;
    }
    [ProveFails("skipped: a span over an array passed to")] static bool ViaStruct(IntWindow w)
    {
        if (w.Items == null || w.Items.Length == 0) return true;
        return FillSeparateWindow(w.Items, w);
    }
    // Two spans over one array still checked apart.
    [SeparateInputs] static void Two(Span<int> a, Span<int> b) { Contract.Requires(true); }
    [ProveFails("spans that share memory")] static bool TwoOver(int[] xs) { Two(xs, xs); return true; }
}

public static class AliasJoins
{
    // Two inputs that may be one array, joined and stored: still an array.
    [Prove] static bool StoreJoined(IntBuffer b, int[] xs, int[] ys, bool p)
    {
        b.Data = p ? xs : ys;
        return b.Data == xs || b.Data == ys;
    }
    [ProveFails("returns false")] static bool StoreJoinedWrong(IntBuffer b, int[] xs, int[] ys, bool p)
    {
        b.Data = p ? xs : ys;
        return b.Data == xs;
    }
}

public static class ManyArrays
{
    // Six int[] that only are read: taken as separate, not 203 ways.
    [Prove] static bool SumFirst(int[] a, int[] b, int[] c, int[] d, int[] e, int[] f)
        => a.Length == 0 || a[0] == a[0];
    // But two of them compared by reference is refused.
    [ProveFails("skipped: comparing two array arguments by reference")] static bool Differ(int[] a, int[] b, int[] c, int[] d, int[] e, int[] f)
        => a != b;
    [Prove, SeparateInputs] static bool DifferSeparate(int[] a, int[] b, int[] c, int[] d, int[] e, int[] f)
        => a != b;
    // A [SeparateInputs] callee took its arrays as different ones.
    [SeparateInputs] static bool Apart(int[] x, int[] y) { Contract.Ensures(Contract.Result<bool>()); return x != y; }
    [ProveFails("one array twice|spans that share memory")] static bool PassedTwice(int[] xs) => Apart(xs, xs);
    [ProveFails("one array twice")] static bool SameEmpty() { var e = new int[0]; return Apart(e, e); }
    [SeparateInputs] static bool NotBoth(int[] a, int[] b, IntBuffer h)
    {
        Contract.Ensures(Contract.Result<bool>());
        return !(h.Data == a && h.Data == b);
    }
    [ProveFails("one array twice")] static bool ViaField(IntBuffer h) { var e = new int[0]; h.Data = e; return NotBoth(e, e, h); }
    [ProveFails("skipped: two array arguments, that may be one array")] static bool ApartMany(int[] a, int[] b, int[] c, int[] d, int[] e, int[] f)
        => Apart(a, b);
}

public sealed class ObjHolder { public object? O; }
public sealed class ArrHolder { public Array? A; }

public static class ArraysAsObjects
{
    // An object or Array may be an array: not modelled, so not proved.
    [ProveFails("skipped: comparing an array with a reference")] static bool ObjField5(int[] a, int[] b, int[] c, int[] d, int[] e, ObjHolder h)
        => h == null || a == null || !(h.O == (object)a && h.O == (object)b);
    [ProveFails("skipped: comparing an array with a reference")] static bool RefEq5(int[] a, int[] b, int[] c, int[] d, int[] e, ObjHolder h)
        => h == null || a == null || !(ReferenceEquals(h.O, a) && ReferenceEquals(h.O, b));
    [ProveFails("skipped: comparing an array with a reference")] static bool Arr5(int[] a, int[] b, int[] c, int[] d, int[] e, ArrHolder h)
        => h == null || a == null || !(h.A == (Array)a && h.A == (Array)b);
    [ProveFails("skipped: comparing an array with a reference|skipped: comparing an array, span or a reference")] static bool ObjVsField(IntBuffer b, object o)
        => b.Data.Length == 0 || o != b.Data;
    [ProveFails("skipped: comparing an array with a reference")] static bool ArrIn1(int[] a, Array o) => a == null || o != (Array)a;
    [ProveFails("skipped: comparing an array with a reference|returns false")] static bool ObjField4(int[] a, int[] b, int[] c, int[] d, ObjHolder h)
        => h == null || a == null || !(h.O == (object)a && h.O == (object)b);
}

public static class CopilotRound3
{
    [ProveFails("breaks its Ensures")]
    static void OldArrayNeverPresent(IntBuffer b) => Contract.Ensures(Contract.OldValue(b.Data) == null);

    static bool SameBytes(byte[]? x, byte[]? y) => x == y;
    [Prove] static bool SameNullableField(IntBuffer b) => SameBytes(b.Bytes, b.Bytes);

    static ref int FirstItem(IntBuffer b) => ref b.Data[0];

    [Prove] static bool ReturnedByRef(IntBuffer b, int[] other)
    {
        if (b.Data.Length == 0) return true;
        FirstItem(b) = 7;
        return b.Data[0] == 7;
    }

    [ProveFails("returns false")] static bool ReturnedAlias(IntBuffer b, int[] other)
    {
        if (b.Data.Length == 0 || other.Length == 0) return true;
        other[0] = 3;
        FirstItem(b) = 7;
        return other[0] == 3;
    }

    [Prove] static bool LoopOverField(IntBuffer b, int[] other)
    {
        Span<int> s = b.Data;
        int n = s.Length;
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases(n - i);
            s[i] = i;
            i++;
        }
        return i == n;
    }

    [ProveFails("skipped: an annotated loop changing a span")] static bool ResetFieldSpan(IntBuffer b, int[] other)
    {
        Span<int> s = b.Data;
        int n = s.Length;
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases(n - i);
            s[i] = i;
            s = default;
            i++;
        }
        return s.Length == n;
    }

    static T Reset<T>(T value, int n) where T : allows ref struct
    {
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases(n - i);
            value = default!;
            i++;
        }
        return value;
    }

    [ProveFails("skipped: an annotated loop changing a span")]
    static bool ResetGenericSpan(IntBuffer b)
    {
        Span<int> s = b.Data;
        return Reset(s, 1).Length == s.Length;
    }

    [ProveFails("skipped: an annotated loop changing a span")]
    static bool ResetGenericArray(IntBuffer b) => Reset(b.Data, 1) != null;

    static Span<int> Tail(IntBuffer b)
    {
        int[] a = b.Data;
        if (a.Length == 0) return default;
        return ((Span<int>)a).Slice(1);
    }
    [Prove] static bool TailWrites(IntBuffer b, int[] other)
    {
        var s = Tail(b);
        if (s.Length == 0) return true;
        s[0] = 8;
        return b.Data[1] == 8;
    }
    [ProveFails("returns false")] static bool TailAlias(IntBuffer b, int[] other)
    {
        var s = Tail(b);
        if (s.Length == 0 || other.Length < 2) return true;
        other[1] = 3;
        s[0] = 8;
        return other[1] == 3;
    }
    // Two references each an array or an object: not compared.
    [ProveFails("skipped: comparing an array with a reference")] static bool MixedJoins(int[] a, int[] b, object o, bool p, bool q)
    {
        int[] j = p ? a : b;
        object x = q ? (object)j : o, y = q ? o : (object)j;
        return x == y || x != y;
    }
    // The array and its span rejoin with the same id. Reading the
    // array's length first must leave the span subject to separation.
    [ProveFails("skipped: a span over an array passed to")]
    static bool JoinedOverField(IntWindow w, bool pick, bool use)
    {
        int[] xs = new int[1];
        w.Items = xs;
        int[]? ys = use ? xs : null;
        if (ys == null || ys.Length == 0) return true;
        int[] a;
        Span<int> s;
        if (pick) { a = xs; s = xs; }
        else { a = ys; s = ys; }
        if (a.Length == 0) return true;
        return SeparateCallee2.FillW(s, w);
    }
    // A span input forwarded next to a struct that may hold its array.
    [ProveFails("skipped: a span over an array passed to")] static bool Forward(Span<int> s, IntWindow w) => SeparateCallee2.FillW(s, w);
    // An array kept in an object field.
    [ProveFails("skipped: an array kept in a field")] static bool StoreThenCast(ObjHolder h, int[] a)
    {
        h.O = a;
        return h.O is int[];
    }
}

public static class SeparateCallee2
{
    [SeparateInputs] public static bool FillW(Span<int> s, IntWindow w)
    {
        Contract.Ensures(Contract.Result<bool>());
        if (s.Length == 0 || w.Items == null || w.Items.Length == 0) return true;
        s[0] = 1;
        w.Items[0] = 2;
        return s[0] == 1;
    }
}

public sealed class DecimalBox { public decimal[] D = new decimal[0]; }

public static class DecimalArrayFields
{
    // Not yet: a field's arrays aren't laid out as decimal storage.
    [ProveFails("skipped: field D of DecimalBox, an array of decimals")] static bool Read(DecimalBox b) => b.D.Length >= 0;
}
