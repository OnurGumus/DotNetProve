// Nullable annotations: a non-null type is a promise the prover checks and uses.
#nullable enable
using System;
using System.Diagnostics.CodeAnalysis;
using System.Diagnostics.Contracts;

public sealed record Range
{
    public int Lo { get; }
    public int Hi { get; }
    private Range(int lo, int hi) { Lo = lo; Hi = hi; }

    // No Ensures: `Range` (not `Range?`) says it isn't null.
    public static Range Create(int lo, int hi)
    {
        Contract.Requires(lo <= hi);
        return new Range(lo, hi);
    }

    // May give null: callers must check.
    public static Range? TryCreate(int lo, int hi)
    {
        Contract.Requires(true);
        return lo <= hi ? new Range(lo, hi) : null;
    }

    // Says non-null, returns null.
    [ProveFails("returns null")]
    public static Range Broken(int lo, int hi)
    {
        Contract.Requires(true);
        return lo <= hi ? new Range(lo, hi) : null!;
    }

    public static int Width(Range i)
    {
        Contract.Requires(true);
        Contract.Ensures(Contract.Result<int>() == i.Hi - i.Lo);
        return i.Hi - i.Lo;
    }

    [ContractInvariantMethod] void I() => Contract.Invariant(Lo <= Hi);

    [Prove] static bool LoNotAboveHi(Range i) => i.Lo <= i.Hi;              // no Assume(i is not null)
    [Prove] static bool Made(int a) { Prove.Assume(a < int.MaxValue); var i = Create(a, a + 1); return i.Lo <= i.Hi; }
    [ProveFails("of null")] static bool MaybeNull(int a, int b) => TryCreate(a, b)!.Lo >= int.MinValue;
    [Prove] static bool Checked(int a, int b) => TryCreate(a, b) is not { } i || i.Lo <= i.Hi;
    [ProveFails("passes null")] static bool PassesNull(int a) => Width(null!) == a;
}

// What an annotation doesn't make non-null: a span (one of a null array is
// empty), [AllowNull] and [MaybeNull].
public sealed class Holder { public int V; }
public static class NullableEdges
{
    public static int Count(ReadOnlySpan<int> s) { Contract.Requires(true); Contract.Ensures(Contract.Result<int>() >= 0); return s.Length; }
    [Prove] static bool SpanOfNullArray(int[]? a) => Count(a) >= 0;

    public static int Set([AllowNull] Holder b) { Contract.Requires(true); Contract.Ensures(Contract.Result<int>() >= 0); return b is null ? 0 : 1; }
    [Prove] static bool AllowNullTakesNull() => Set(null) >= 0;

    [return: MaybeNull] public static Holder Find(int k) { Contract.Requires(true); return k > 0 ? new Holder() : null!; }

    [ProveFails("returns null")]
    public static Holder Pick(bool c, Holder a, Holder? x) { Contract.Requires(true); return c ? a : x!; }

    [Prove] static bool TwoArrays(int[] a, int[] b) => (long)a.Length + b.Length >= 0;

    // a and b may be one array: then it is b, which isn't null.
    [Prove] static bool OneMaybeNull(int[]? a, int[] b) { if (a is { Length: > 0 }) a[0] = 1; return b.Length >= 0; }
}

// Fields: one declared never null is read as so, and every store into it is
// checked; one declared `?` may be null.
public sealed class Buf
{
    readonly Holder _h = new Holder();
    Holder? _spare;
    Holder _kept = new Holder();
    public Holder Get() { Contract.Requires(true); return _h; }
    [ProveFails("returns null")]
    public Holder Spare() { Contract.Requires(true); return _spare!; }
    [ProveFails("stores null in")]
    public void Drop(Holder? h) { Contract.Requires(true); _kept = h!; }
    public static Holder Of(Buf b) { Contract.Requires(true); return b._h; }
}

// Flow attributes on a property sit on the property's row: [AllowNull] lets
// the setter take null, [MaybeNull] lets the getter return it.
public sealed class Slots
{
    Holder _h = new Holder();
    [AllowNull] public Holder H { get => _h; set { Contract.Requires(true); _h = value ?? new Holder(); } }
    [MaybeNull] public Holder P { get { Contract.Requires(true); return null!; } }
    [Prove] static bool SetNull(Slots s) { s.H = null; return true; }
}

public sealed class MustInitialize
{
    readonly Holder _item;
    readonly int[] _items;
    readonly string _label;
    readonly Holder? _optional;

    public MustInitialize(Holder item, int[] items, string label)
    {
        _item = item;
        _items = items;
        _label = label;
        _optional = null;
    }

#pragma warning disable CS8618 // Deliberate missing assignments.
    [ProveFails("leaves non-null field MustInitialize::_item null")]
    public MustInitialize(int[] items, string label)
    {
        _items = items;
        _label = label;
    }

    [ProveFails("leaves non-null field MustInitialize::_items null")]
    public MustInitialize(Holder item, string label)
    {
        _item = item;
        _label = label;
    }
#pragma warning restore CS8618
}

public sealed class OptionalCount
{
    public int? Count;
    [Prove] static bool ReadCount(OptionalCount item, int fallback) =>
        item.Count.GetValueOrDefault(fallback) == (item.Count.HasValue ? item.Count.Value : fallback);

    [Prove] static bool WriteCount(OptionalCount item, int n)
    {
        item.Count = n;
        if (!item.Count.HasValue || item.Count.Value != n) return false;
        item.Count = null;
        return !item.Count.HasValue && item.Count.GetValueOrDefault() == 0;
    }

    [Prove] static bool ShortValue(short? x) => x.HasValue ? x.Value == x.GetValueOrDefault() : x.GetValueOrDefault() == 0;
    [ProveFails("returns false")] static bool AlwaysPresent(int? x) => x.HasValue;
    [ProveFails("returns false")] static bool AlwaysMissing(int? x) => !x.HasValue;
}

public static class OptionalValues
{
    [Prove] static bool BooleanDefault(bool? x) => (x ?? false) == (x.HasValue && x.Value);
    [Prove] static bool DecimalDefault(decimal? x) => x.HasValue ? x.GetValueOrDefault() == x.Value : x.GetValueOrDefault() == 0m;
    [Prove] static bool MixedValues(int n, bool present)
    {
        int? value = present ? new int?(n) : null;
        return (value ?? 7) == (present ? n : 7);
    }
}

public static class OptionalIdentifiers
{
    [Prove] static bool IdDefault(Guid? id) =>
        id.HasValue ? id.GetValueOrDefault() == id.Value : id.GetValueOrDefault() == Guid.Empty;

    [NoThrow, ProveFails("empty Nullable")] static int ReadUnchecked(int? n) => n!.Value;
}

public static class NullableOverflow
{
    [NoOverflow] static bool SignedValue(int? x) =>
        x.HasValue && x.Value >= 0 && x.Value - 1 < 0;

    [NoOverflow] static bool SignedDefault(int? x) =>
        x.GetValueOrDefault() >= 0 && x.GetValueOrDefault() - 1 < 0;

    [NoOverflow] static bool UnsignedFallback(uint? x) =>
        x.GetValueOrDefault(int.MaxValue) < uint.MaxValue && x.GetValueOrDefault(int.MaxValue) + 1 > 0;

    [NoOverflow] static bool UnsignedDefault(uint? x) =>
        x.GetValueOrDefault() < uint.MaxValue && x.GetValueOrDefault() + 1 > 0;

    [NoOverflow, ProveFails("unchecked sub, UInt32")] static uint RealUnderflow(uint? x) =>
        x.GetValueOrDefault() - 1;
}
