using System.Collections.Immutable;
using System.Runtime.InteropServices;
using static System.Diagnostics.Contracts.Contract;

// default(ImmutableArray<T>) has no storage, and most members throw on it.
static class Arrays
{
    [ProveFails("uses a default ImmutableArray in get_Length")] static int MayBeDefault(ImmutableArray<int> a) => a.Length;
    [Prove] static bool DefaultOrEmpty(ImmutableArray<int> a) => a.IsDefaultOrEmpty || a.Length > 0;
    [Prove] static bool NewIsDefault() => default(ImmutableArray<int>).IsDefault && !ImmutableArray<int>.Empty.IsDefault;
    [Prove] static bool DefaultTest(ImmutableArray<int> a) => (a == default) == a.IsDefault;
    [ProveFails("returns false")] static bool EmptyIsDefault(ImmutableArray<int> a) => a.IsDefaultOrEmpty == a.IsDefault;

    [Prove] static bool Adds(ImmutableArray<int> a, int x)
    {
        Requires(!a.IsDefault && a.Length < 100);
        var b = a.Add(x);
        return b.Length == a.Length + 1 && b[a.Length] == x && (a.IsEmpty || b[0] == a[0]);
    }

    [ProveFails("returns false")] static bool AddsFirst(ImmutableArray<int> a, int x)
    {
        Requires(!a.IsDefault && a.Length < 100);
        return a.Add(x)[0] == x;
    }

    [ProveFails("indexes an ImmutableArray out of range")] static int Index(ImmutableArray<int> a, int i)
    {
        Requires(!a.IsDefault && i >= 0);
        return a[i];
    }

    [Prove] static bool Literal(int x)
    {
        ImmutableArray<int> a = [x, 2], none = [];
        var c = ImmutableArray.Create(x, 1, 3);
        return a.Length == 2 && a[0] == x && a[1] == 2 && none.IsEmpty && c.Length == 3 && c[2] == 3 && c[0] == x;
    }

    [ProveFails("returns false")] static bool LiteralWrong(int x)
    {
        ImmutableArray<int> a = [x, 2];
        return a[1] == x;
    }

    [ProveFails("skipped: AsImmutableArray of an array")] static bool SharesArray(int[] a) => ImmutableCollectionsMarshal.AsImmutableArray(a).IsDefault;

    [ProveFails("skipped: AsImmutableArray of an array")] static bool SharesLocalArray()
    {
        var a = new[] { 1, 2 };
        var b = ImmutableCollectionsMarshal.AsImmutableArray(a);
        a[0] = 3;
        return b[0] == 1;
    }

    [Prove] static bool Copies(int[] a)
    {
        Requires(a.Length > 0);
        var b = a.ToImmutableArray();
        int first = a[0];
        a[0] = first + 1;
        return b.Length == a.Length && b[0] == first;
    }

    [Prove] static bool Edits(ImmutableArray<long> a, int i, long x)
    {
        Requires(!a.IsDefault && a.Length < 100 && i >= 0 && i < a.Length);
        return a.SetItem(i, x)[i] == x && a.Insert(i, x)[i + 1] == a[i] && a.RemoveAt(i).Length == a.Length - 1;
    }

    [Prove] static bool Searches(ImmutableArray<char> a, char c)
    {
        Requires(!a.IsDefault);
        return !a.Contains(c) || a[a.IndexOf(c)] == c;
    }

    [Prove] static bool Assigned(bool big)
    {
        ImmutableArray<int> a = default;
        if (big) a = [1, 2, 3];
        return a.IsDefault == !big && (!big || a.Length == 3);
    }

    [Prove] static bool AllOf(ImmutableArray<int> a, int i)
    {
        Requires(!a.IsDefault);
        Requires(ForAll(a, x => x > 0) && i >= 0 && i < a.Length);
        return a[i] > 0;
    }

    [ProveFails("returns false")] static bool AllOfWrong(ImmutableArray<int> a, int i)
    {
        Requires(!a.IsDefault);
        Requires(ForAll(a, x => x > 0) && i >= 0 && i < a.Length);
        return a[i] > 1;
    }

    [Prove] static bool Same(ImmutableArray<int> a)
    {
        var b = a;
        return a == b;
    }
}
