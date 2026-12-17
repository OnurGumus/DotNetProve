using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;

public sealed record Address(int Zone);
public sealed record Customer(ulong Id, Address Address);
public sealed class Invoice
{
    public readonly Customer Buyer;
    public Invoice(Customer buyer) => Buyer = buyer;
}

public sealed class Ledger { public int Posted; }
public sealed record Batch(Ledger Destination);
public sealed record Buffer(int[] Values);

public static class Frames
{
    static void Post(Invoice invoice, Ledger ledger)
    {
        Contract.Ensures(ledger.Posted == invoice.Buyer.Address.Zone);
        ledger.Posted = invoice.Buyer.Address.Zone;
    }

    [Prove]
    static bool PreservesCustomer(Invoice invoice, Ledger ledger)
    {
        var original = invoice.Buyer;
        int zone = original.Address.Zone;
        Post(invoice, ledger);
        return ReferenceEquals(original, invoice.Buyer) && original.Address.Zone == zone && ledger.Posted == zone;
    }

    [Prove]
    static bool HonorsInitializer()
    {
        var address = new Address(1) { Zone = 7 };
        var invoice = new Invoice(new Customer(42, address));
        var ledger = new Ledger();
        Post(invoice, ledger);
        return address.Zone == 7 && ledger.Posted == 7;
    }

    static void Clear(Batch batch)
    {
        Contract.Ensures(batch.Destination.Posted == 0);
        batch.Destination.Posted = 0;
    }

    [ProveFails("returns false")]
    static bool NestedMutation()
    {
        var ledger = new Ledger { Posted = 7 };
        Clear(new Batch(ledger));
        return ledger.Posted == 7;
    }

    static void Reset(Buffer buffer)
    {
        Contract.Requires(buffer.Values.Length > 0);
        Contract.Ensures(buffer.Values[0] == 0);
        buffer.Values[0] = 0;
    }

    [ProveFails("returns false")]
    static bool ArrayMutation()
    {
        var values = new[] { 7 };
        Reset(new Buffer(values));
        return values[0] == 7;
    }
}

public static class Bindings
{
    [Prove]
    static bool StableLocal(Ledger left, Ledger right, bool chooseLeft)
    {
        var selected = chooseLeft ? left : right;
        selected.Posted = 7;
        return ReferenceEquals(selected, chooseLeft ? left : right) && selected.Posted == 7;
    }

    [ProveFails("uses a field of null")]
    static int NullableChoice(Ledger left, Ledger? right, bool pickLeft)
    {
        var selected = pickLeft ? left : right;
        return selected!.Posted;
    }

    [Prove]
    static bool PerIteration(Ledger left, Ledger right, int n)
    {
        Prove.Assume(n >= 0);
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(i >= 0 && i <= n);
            Prove.Decreases((long)n - i);
            var selected = (i & 1) == 0 ? left : right;
            selected.Posted = i;
            if (i > 0) Contract.Assert(selected.Posted == i);
            i++;
        }
        return i == n;
    }

    [ProveFails("returns false")]
    static bool Rebound(bool replace)
    {
        var original = new Ledger { Posted = 1 };
        var selected = original;
        if (replace) selected = new Ledger { Posted = 7 };
        return ReferenceEquals(selected, original);
    }
}

public sealed record Label(string Text);

public static class ReadOnlyChecks
{
    static void SaveLength(Label label, Ledger ledger)
    {
        Contract.Ensures(ledger.Posted == label.Text.Length);
        ledger.Posted = label.Text.Length;
    }

    [Prove]
    static bool StringCharacters(Label label, Ledger ledger, int index)
    {
        string text = label.Text;
        if ((uint)index >= (uint)text.Length) return true;
        ReadOnlySpan<char> view = text.AsSpan();
        char before = view[index];
        SaveLength(label, ledger);
        return view.Length == ledger.Posted && label.Text[index] == before;
    }

    [ProveFails("returns false")]
    static bool SpanObservesOwner()
    {
        var chars = new[] { 'a' };
        ReadOnlySpan<char> view = chars;
        chars[0] = 'b';
        return view[0] == 'a';
    }

    [Prove]
    static bool ReadOnlyList()
    {
        var owner = new List<int> { 3 };
        IReadOnlyList<int> view = owner;
        owner[0] = 7;
        owner.Add(8);
        return view.Count == 2 && view[0] == 7;
    }

    [ProveFails("returns false")]
    static bool WrapperObservesOwner()
    {
        var owner = new List<int> { 3 };
        var view = owner.AsReadOnly();
        owner[0] = 7;
        return view[0] == 3;
    }

    [ProveFails("indexes a list out of range")]
    static int ClearedList()
    {
        var owner = new List<int> { 1 };
        IReadOnlyList<int> view = owner;
        owner.Clear();
        return view[0];
    }

    [Prove]
    static bool ArrayView(char replacement)
    {
        var chars = new[] { 'a' };
        IReadOnlyList<char> view = chars;
        chars[0] = replacement;
        return view.Count == 1 && view[0] == replacement;
    }

    [Prove]
    static bool GuardedList(List<int> owner)
    {
        if (owner.GetType() != typeof(List<int>) || owner.Count == 0) return true;
        IReadOnlyList<int> view = owner.AsReadOnly();
        owner[0] = 7;
        return view.Count == owner.Count && view[0] == 7;
    }

    [MustThrow(typeof(ArgumentOutOfRangeException))]
    static int ArrayViewThrows() => ((IReadOnlyList<int>)new int[1])[2];

    [ProveFails("indexes an array through IReadOnlyList out of range")]
    static bool ArrayViewReplay() => ((IReadOnlyList<int>)new int[1])[2] == 0;

    [Prove]
    static bool CatchArrayView()
    {
        try { return ((IReadOnlyList<int>)new int[1])[-1] == 0; }
        catch (ArgumentOutOfRangeException) { return true; }
    }

    [MustThrow(typeof(IndexOutOfRangeException))]
    static int DirectArrayThrows() => (new int[1])[2];
}
