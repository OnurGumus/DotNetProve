using System.Diagnostics.Contracts;
using System.Linq;

public static class BusinessArrays
{
    public sealed record Line(int Quantity, int UnitPrice);
    public sealed class Payment
    {
        public int Amount;
        public bool Approved;
    }
    public readonly record struct Entry(int Amount, int Fee);

#nullable enable
    [Prove]
    static bool ValidInvoice(Line[] lines, int i)
    {
        Prove.Assume(i >= 0 && i < lines.Length);
        Prove.Assume(lines.All(x => x.Quantity > 0 && x.UnitPrice >= 0));
        return lines[i].Quantity > 0 && lines[i].UnitPrice >= 0;
    }

    [Prove]
    static bool HasInvalidLine(Line?[] lines, int i)
    {
        Prove.Assume(i >= 0 && i < lines.Length);
        var line = lines[i];
        Prove.Assume(line is null || line.Quantity <= 0);
        return lines.Any(x => x is null || x.Quantity <= 0);
    }

    [Prove]
    static bool PaymentBalance(int balance, Payment[] payments)
    {
        Prove.Assume(balance >= 0);
        return payments.Aggregate(balance, (left, p) =>
            p.Approved && p.Amount > 0 && p.Amount <= left ? left - p.Amount : left) >= 0;
    }

#nullable restore

    [Prove]
    static bool BusinessInvoiceTotal()
    {
        var lines = new[] { new Line(2, 12), new Line(3, 7) };
        return lines.Sum(x => x.Quantity * x.UnitPrice) == 45;
    }

    [Prove]
    static bool CreditTotal(Entry[] entries)
    {
        Prove.Assume(entries != null && entries.All(x => x.Amount >= 0));
        return entries.Sum(x => (long)x.Amount) >= 0;
    }

    [Prove]
    static bool EntryCopy()
    {
        var entries = new Entry[2];
        entries[0] = new Entry(30, 2);
        entries[1] = entries[0];
        entries[0] = new Entry(40, 1);
        return entries[1].Amount == 30 && entries[1].Fee == 2;
    }

    [ProveFails("of null")]
    static int MissingLine() => (new Line[1])[0].Quantity;

    [ProveFails("returns false")]
    static bool BadInvoice() => new[] { new Line(1, 9), new Line(-1, 0) }.All(x => x.Quantity > 0);

    public sealed record Charge(decimal Amount, bool Paid);

    [Prove]
    static bool PaidCharges()
    {
        var lines = new[] { new Charge(1.25m, true), new Charge(4m, false), new Charge(3m, true) };
        return lines.Sum(x => x.Paid ? x.Amount : 0m) == 4.25m;
    }

    [Prove]
    static bool RowReplacement(Line[] lines, int i)
    {
        Prove.Assume(lines != null && i >= 0 && i < lines.Length);
        var previous = lines[i];
        lines[i] = new Line(4, 5);
        int amount = lines[i].Quantity * lines[i].UnitPrice;
        lines[i] = previous;
        return amount == 20 && (previous is null ? lines[i] is null :
            lines[i] is not null && lines[i].Quantity == previous.Quantity);
    }

    [Prove]
    static bool SharedOrder(Line[] first, Line[] second)
    {
        Prove.Assume(first != null && first == second && first.Length > 0);
        first[0] = new Line(2, 8);
        return second[0].UnitPrice == 8;
    }

    [ProveFails("skipped: a write to an object that may appear in an array")]
    static bool MutationThroughAlias()
    {
        var payment = new Payment { Amount = 3 };
        var batch = new[] { payment };
        payment.Amount = 9;
        return batch[0].Amount == 3;
    }

    [ProveFails("skipped: a write to an object that may appear in an array")]
    static bool InputAlias(Payment[] batch, Payment payment)
    {
        Prove.Assume(batch != null && batch.Length > 0 && batch[0] != null && payment != null);
        int before = batch[0].Amount;
        payment.Amount++;
        return batch[0].Amount == before;
    }

#nullable enable
    [ProveFails("skipped: a write to an object that may appear in an array")]
    static bool SharedInputAlias(Payment[] first, Payment[] second, Payment payment)
    {
        if (first != second || first.Length == 0 || first[0] == null) return true;
        int before = first[0].Amount;
        payment.Amount++;
        return second[0].Amount == before;
    }
#nullable restore

    [ProveFails("skipped: comparing array elements by object identity")]
    static bool EqualFieldsAreNotIdentity(Payment[] batch)
    {
        Prove.Assume(batch != null && batch.Length == 2);
        return batch[0] != batch[1];
    }

    [ProveFails("skipped: only direct field reads")]
    static bool MutableElement()
    {
        var batch = new[] { new Payment { Amount = 1 } };
        batch[0].Amount = 2;
        return batch[0].Amount == 1;
    }

    [ProveFails("reads an array out of range")]
    static int EmptyBatch() => (new Payment[0])[0].Amount;

#nullable enable
    static int ReadQuantity(Line line)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return line.Quantity & int.MaxValue;
    }

    [ProveFails("passes null to")]
    static int NullRowArgument() => ReadQuantity((new Line[1])[0]);

    [Prove]
    static bool CheckedRowArgument(Line[] lines) =>
        lines.Length == 0 || ReadQuantity(lines[0]) >= 0;

    [Prove]
    static bool OptionalArray(Line[]? lines) =>
        lines == null || lines.Length == 0 || lines[0] is not null;

    [ProveFails("of null")]
    static int NullableLine(Line?[] lines) =>
        lines.Length == 0 ? 0 : lines[0]!.Quantity;

    static int FirstQuantity(Line[] lines) => lines[0].Quantity;

    [ProveFails("passes an array with a null element|of null")]
    static int UnfilledLines() => FirstQuantity(new Line[1]);

    [ProveFails("passes an array with a null element")]
    static int PartialLines()
    {
        var lines = new Line[2];
        lines[0] = new Line(2, 3);
        return FirstQuantity(lines);
    }

    [Prove]
    static bool FilledLines()
    {
        var lines = new Line[1];
        var alias = lines;
        alias[0] = new Line(2, 3);
        return FirstQuantity(lines) == 2;
    }

    [ProveFails("returns false")]
    static bool OptionalNullableLines(Line?[]? lines) =>
        lines == null || lines.Length == 0 || lines[0] != null;

    static int LineCount(Line[] lines)
    {
        Contract.Ensures(Contract.Result<int>() == lines.Length);
        return lines.Length;
    }

    [ProveFails("passes an array with a null element")]
    static int UnfilledContract() => LineCount(new Line[1]);

    [Prove]
    static bool CheckedLines(Line?[] lines)
    {
        Prove.Assume(lines.All(x => x != null));
        return LineCount(lines!) == lines.Length && LineCount(new Line[0]) == 0;
    }

    [Prove]
    static bool SharedRows(Line?[] other, Line[] lines) =>
        other != lines || other.Length == 0 || other[0] is not null;

    [ProveFails("leaves a null element")]
    static void AliasedNullWrite(Line[] lines, Line?[] other)
    {
        if (other.Length > 0) other[0] = null;
    }

    [ProveFails("of null")]
    static int ReadAfterNullWrite(Line[] lines)
    {
        Prove.Assume(lines.Length > 0);
        Line?[] alias = lines;
        alias[0] = null;
        return lines[0].Quantity;
    }

    [Prove]
    static bool ReplaceLine(Line[] lines, int i, int j)
    {
        Prove.Assume(i >= 0 && i < lines.Length && j >= 0 && j < lines.Length);
        lines[i] = new Line(1, 1);
        return lines[j] is not null;
    }

    [Prove]
    static bool RepairedLine(Line[] lines)
    {
        if (lines.Length == 0) return true;
        var saved = lines[0];
        Line?[] alias = lines;
        alias[0] = null;
        alias[0] = saved;
        return FirstQuantity(lines) == saved.Quantity;
    }

    [Prove]
    static bool CopyPopulatedSlot(Line[] lines)
    {
        Prove.Assume(lines.Length > 0);
        var copy = new Line[1];
        System.Array.Copy(lines, copy, 1);
        return FirstQuantity(copy) == lines[0].Quantity;
    }

    [ProveFails("passes an array with a null element")]
    static int CopyEmptySlot()
    {
        var lines = new[] { new Line(2, 3) };
        System.Array.Copy(new Line[1], lines, 1);
        return LineCount(lines);
    }

    [Prove]
    static Line[] FillSelectedArray(bool first)
    {
        var a = new Line[1];
        var b = new Line[1];
        var selected = first ? a : b;
        if (first) a[0] = new Line(1, 2);
        else b[0] = new Line(3, 4);
        return selected;
    }

    [ProveFails("returns an array with a null element")]
    static Line[] MissingSelectedLine(bool first)
    {
        var a = new Line[1];
        var b = new Line[1];
        var selected = first ? a : b;
        a[0] = new Line(1, 2);
        return selected;
    }

    [ProveFails("returns an array with a null element")]
    static Line[] MissingReturnedLine() => new Line[1];

    static int CountRows<T>(T[] rows) where T : class => rows.Length;
    static int CountOptionalRows<T>(T?[] rows) where T : class => rows.Length;
    static int CountAnyRows<T>(T[] rows) => rows.Length;
    static int CountMaybeRows<T>(T[] rows) where T : class? => rows.Length;
    static T[] NewRows<T>() where T : class => new T[1];
    static void ClearRow<T>(T[] rows) where T : class => System.Array.Copy(new T[1], rows, 1);

    [ProveFails("passes an array with a null element")]
    static int EmptyGenericArgument() => CountRows(new Line[1]);

    [ProveFails("returns an array with a null element")]
    static int EmptyGenericReturn() => NewRows<Line>().Length;

    [ProveFails("leaves a null element")]
    static void ClearGenericArgument() => ClearRow(new[] { new Line(1, 2) });

    [Prove]
    static bool GenericNullableSlots() =>
        CountOptionalRows<Line>(new Line?[1]) == 1 && CountAnyRows<Line?>(new Line?[1]) == 1
        && CountMaybeRows<Line?>(new Line?[1]) == 1;

    [Prove]
    static bool HelperInPredicate()
    {
        var rows = new[] { new Line(2, 3) };
        return Contract.ForAll(0, rows.Length, i => FirstQuantity(rows) == rows[i].Quantity);
    }

    [ProveFails("passes an array with a null element")]
    static bool EmptySlotInPredicate()
    {
        var rows = new Line[2];
        rows[0] = new Line(2, 3);
        return Contract.ForAll(0, 1, i => FirstQuantity(rows) == rows[i].Quantity);
    }

#nullable disable
    [ProveFails("of null")]
    static int ObliviousLine(Line[] lines) =>
        lines == null || lines.Length == 0 ? 0 : lines[0].Quantity;
#nullable restore

    [Prove]
    static bool RowPresenceByte()
    {
        var lines = new Line[3];
        lines[0] = new Line(0x12345678, 0);
        lines[1] = new Line(0, -1);
        lines[2] = lines[0];
        lines[0] = null;
        return lines[0] is null && lines[1] is not null && lines[2] is not null &&
            lines[1].Quantity == 0 && lines[1].UnitPrice == -1 &&
            lines[2].Quantity == 0x12345678 && lines[2].UnitPrice == 0;
    }
}
