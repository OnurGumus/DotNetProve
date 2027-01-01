using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.IO;
using System.Linq;
using System.Text.RegularExpressions;

static class Specs
{
    [Prove]
    static bool Holds(int n) => n + 1 != n;

    [Prove]
    static bool SignedZero(double d) => d != 0 || 1 / d > 0;

    [ProveFails("returns false")]
    static bool Rounding(float f, Half h, decimal d)
        => f != 16777216f || h != Half.MaxValue || d != -0.25m || f + 1 > f;

    [ProveFails("overflows")]
    static int ConvertNaN(float f)
    {
        Prove.Assume(float.IsNaN(f));
        return checked((int)f);
    }

    // The division throws before the false return can execute.
    [ProveFails("divides by zero")]
    static bool EarlierFailure(int x)
    {
        Prove.Assume(x == 0);
        _ = 1 / x;
        return false;
    }

    [ProveFails("returns false")]
    static bool Shared(int[] a, int[] b)
    {
        Prove.Assume(a != null && b != null && a.Length == 1 && b.Length == 1 && a[0] == -1);
        b[0] = 0;
        return a[0] == -1;
    }

    [ProveFails("returns false")]
    static bool Text(string s) => s != "a\0\u03bb";

    // The last two code units form one supplementary character. Moving it
    // one position later leaves only half of the pair in the preview.
    [ProveFails("returns false")]
    static bool FullText(string s) => s != "12345678901234\U0001F600";

    [ProveFails("returns false")]
    static bool PartialText(string s) => s != "123456789012345\U0001F600";

    [ProveFails("of null")]
    static int Null(string s) => s.Length;

    [ProveFails("returns false")]
    static bool Prefix(byte[] a) => a == null || a.Length != 17;

    // Byte 16 is outside the model preview. A zero-filled suffix would
    // violate the precondition even though the decoded length is known.
    [ProveFails("makes a string longer than .NET allows")]
    static string RequiresPayload(byte[] data)
    {
        Contract.Requires(data != null && data.Length == 2147483583 && data[16] == 1);
        return System.Text.Encoding.Unicode.GetString(data);
    }

    // The invariant forgets the relation between the counter and the
    // result. The model can choose an unreachable result on loop exit.
    [ProveFails("returns false")]
    static bool Induction()
    {
        int total = 0;
        for (int i = 0; i < 2; i++)
        {
            Prove.Invariant(i >= 0 && i <= 2);
            Prove.Decreases(2L - i);
            total++;
        }
        return total == 2;
    }

    [ProveFails("missing key")]
    static int MissingKey(int k) => new Dictionary<int, int>()[k];

    [ProveFails("duplicate dictionary key")]
    static void DuplicateKey(int k)
    {
        var d = new Dictionary<int, int> { [k] = 0 };
        d.Add(k, 1);
    }

    [ProveFails("returns false")]
    static bool Requires(int x)
    {
        Contract.Requires(x > 0);
        return x != 1;
    }

    [ProveFails("breaks its Ensures")]
    static int SecondClause(int x)
    {
        Contract.Requires(x >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Ensures(Contract.Result<int>() > 0);
        if (x == 0) return 0;
        return 1;
    }

    // Moving this expression to the end would read the updated element.
    [ProveFails("breaks its Ensures")]
    static int NeedsOldValue(int[] data)
    {
        Contract.Requires(data != null && data.Length == 1 && data[0] == 1);
        Contract.Ensures(Contract.Result<int>() == Contract.OldValue(data[0]));
        data[0] = 0;
        return data[0];
    }

    // The first postcondition must pass. Mixing the two snapshots or
    // evaluating either after the write would fail the wrong clause.
    [ProveFails("breaks its Ensures")]
    static void SeparateSnapshots(int[] pair)
    {
        Contract.Requires(pair != null && pair.Length == 2 && pair[0] == 5 && pair[1] == 2);
        Contract.Ensures(pair[0] == Contract.OldValue(pair[0]) - Contract.OldValue(pair[1]));
        Contract.Ensures(pair[1] == Contract.OldValue(pair[0] + pair[1]));
        pair[0] -= pair[1];
        pair[1] = 0;
    }

    [ProveFails("breaks its Ensures")]
    static int ReturnsOldElement(int[] data)
    {
        Contract.Requires(data != null && data.Length == 1 && data[0] == 42);
        Contract.Ensures(Contract.Result<int>() == Contract.OldValue(data[0]));
        // Saving the array reference leaves the element read at exit.
        Contract.Ensures(Contract.OldValue(data)[0] == data[0]);
        Contract.Ensures(data[0] == Contract.OldValue(data[0]));
        int saved = data[0];
        data[0] = 0;
        return saved;
    }

    [ProveFails("breaks its Ensures")]
    static int Reassigned(int x)
    {
        Contract.Requires(x == 1);
        Contract.Ensures(x == Contract.OldValue(x));
        Contract.Ensures(Contract.Result<int>() == Contract.OldValue(x));
        x++;
        return x;
    }
}

static class SnapshotReplay
{
    // The selector changes along with the two values it chooses between.
    [ProveFails("breaks its Ensures")]
    static int EntryChoice(int[] pair)
    {
        Contract.Requires(pair != null && pair.Length == 2 && pair[0] == 1 && pair[1] == 7);
        Contract.Ensures(Contract.OldValue(pair[0] == 1 ? pair[1] : pair[0]) == 7);
        Contract.Ensures(Contract.Result<int>() == Contract.OldValue(pair[0] == 1 ? pair[1] : pair[0]));
        pair[0] = 0;
        return 0;
    }

    [ProveFails("breaks its Ensures")]
    static int ExitChoice(int[] pair)
    {
        Contract.Requires(pair != null && pair.Length == 2 && pair[0] == 1 && pair[1] == 7);
        Contract.Ensures(Contract.Result<int>() == (pair[0] == 0 ? Contract.OldValue(pair[1]) : Contract.OldValue(pair[0])));
        pair[0] = 0;
        pair[1] = 1;
        return 1;
    }

    // The guard must skip the invalid index. Both array reads in the old
    // operand must see the original array, including the index itself.
    [ProveFails("breaks its Ensures")]
    static void GuardedIndex(int[] data)
    {
        Contract.Requires(data != null && data.Length == 2 && data[0] == 1 && data[1] == 7);
        Contract.Ensures(Contract.ForAll(0, data.Length,
            i => i == 0 || data[i] == Contract.OldValue(data[data[i - 1]])));
        data[0] = -1;
        data[1] = 0;
    }

    [ProveFails("breaks its Ensures")]
    static void PredicateChoice(int[] data)
    {
        Contract.Requires(data != null && data.Length == 2 && data[0] == 1 && data[1] == 7);
        Contract.Ensures(Contract.Exists(0, data.Length,
            i => data[i] == Contract.OldValue(data[i] > 0 ? data[i] : 0)));
        data[0] = 0;
        data[1] = 0;
    }

    [ProveFails("breaks its Ensures")]
    static int QuantifiedResult(int[] data)
    {
        Contract.Requires(data != null && data.Length == 2 && data[0] == 1 && data[1] == 7);
        Contract.Ensures(Contract.ForAll(0, data.Length, i => Contract.Result<int>() >= Contract.OldValue(data[i])));
        data[1] = 0;
        return data[0];
    }

    [ProveFails("breaks its Ensures")]
    static int ResultOnly(int[] data)
    {
        Contract.Requires(data != null && data.Length == 1 && data[0] == 1);
        // Using default(int) instead of the actual result would pass.
        Contract.Ensures(Contract.Exists(0, data.Length, i => data[i] > Contract.Result<int>()));
        return 2;
    }

    [ProveFails("breaks its Ensures")]
    static int SeparatePredicates(int[] data)
    {
        Contract.Requires(data != null && data.Length == 1 && data[0] == 1);
        Contract.Ensures(Contract.ForAll(0, data.Length, i => data[i] == Contract.OldValue(data[i]) + 1));
        Contract.Ensures(Contract.ForAll(0, data.Length, i => data[i] != Contract.Result<int>()));
        data[0]++;
        return 2;
    }

    [ProveFails("breaks its Ensures")]
    static void NestedQuantifiers(int[] data)
    {
        Contract.Requires(data != null && data.Length == 2 && data[0] == 1 && data[1] == 7);
        Contract.Ensures(Contract.ForAll(0, data.Length, i =>
            Contract.Exists(0, data.Length, j => data[i] == Contract.OldValue(data[j]))));
        data[1] = 0;
    }
}

static class TextReplay
{
    [ProveFails("System.Uri::EscapeDataString with null input")]
    static string EscapeNull() => Uri.EscapeDataString((string)null);

    [ProveFails("System.Uri::UnescapeDataString with null input")]
    static string UnescapeNull() => Uri.UnescapeDataString((string)null);

    [ProveFails("Regex::Replace with null input")]
    static string ReplaceNull() => Regex.Replace(null, "[0-9]+", "#");

    [ProveFails("invalid pattern in Regex.Replace")]
    static string InvalidPattern() => Regex.Replace("x", "[", "#");
}

public class CountingWriter : TextWriter
{
    public override System.Text.Encoding Encoding => System.Text.Encoding.UTF8;
    public int Count = 17;
    public override void Write(int value) => Count += value;
}

static class WriterReplay
{
    [ProveFails("Encoding.Unicode.GetBytes with null input")]
    static int NullEncodingInput(string text) => TextWriter.Null.Encoding.GetBytes(text).Length;

    [ProveFails("returns false")]
    static bool DropsLastByte(byte[] data) =>
        data == null || data.Length != 1 || TextWriter.Null.Encoding.GetString(data).Length == 0;

    [ProveFails("returns false")]
    static bool PreservesLoneSurrogate(string text)
    {
        if (text == null || text.Length != 1 || text[0] != '\uD800') return true;
        var bytes = TextWriter.Null.Encoding.GetBytes(text);
        return bytes[0] == 0 && bytes[1] == 0xD8;
    }

    [ProveFails("writer = new CountingWriter()")]
    static bool VirtualWriter(CountingWriter writer)
    {
        if (writer == null) return true;
        writer.Write(5);
        return writer.Count != 22;
    }

    [ProveFails("writer = TextWriter.Null")]
    static bool SinkAfterCall(TextWriter writer)
    {
        if (writer == null) return true;
        writer.WriteLine(42);
        return !ReferenceEquals(writer, TextWriter.Null);
    }

    [ProveFails("first = TextWriter.Null")]
    static bool SharedSink(TextWriter first, TextWriter second) =>
        !ReferenceEquals(first, TextWriter.Null) || !ReferenceEquals(first, second);

    [ProveFails("first = TextWriter.Null")]
    static bool SharedSinkAfterCall(TextWriter first, TextWriter second)
    {
        if (first == null || !ReferenceEquals(first, second)) return true;
        first.Write("discarded");
        return !ReferenceEquals(second, TextWriter.Null);
    }

    [ProveFails("first = new CountingWriter()")]
    static bool SharedCounter(TextWriter first, CountingWriter second)
    {
        if (first == null || !ReferenceEquals(first, second)) return true;
        first.Write(5);
        return second.Count != 22;
    }

    [ProveFails("skipped: a virtual call to System.IO.TextWriter::Write")]
    static bool SharedUnknown(TextWriter first, TextWriter second)
    {
        if (first == null || !ReferenceEquals(first, second)) return true;
        first.Write(5);
        return ReferenceEquals(first, second);
    }

    [ProveFails("writer = another TextWriter")]
    static bool OnlySink(TextWriter writer) => writer == null || ReferenceEquals(writer, TextWriter.Null);

    [ProveFails("writer = another TextWriter")]
    static bool ExcludeStringWriter(TextWriter writer)
    {
        Prove.Assume(writer != null && writer is not StringWriter);
        return ReferenceEquals(writer, TextWriter.Null);
    }

    [ProveFails("writer = another TextWriter")]
    static bool ExcludeBothWriters(TextWriter writer) =>
        writer == null || writer is StringWriter or StreamWriter || ReferenceEquals(writer, TextWriter.Null);
}

sealed class PredicateReplay
{
    bool Positive(int amount) => amount > 0;

    [ProveFails("creates a delegate for an instance method of null")]
    static bool MissingReceiver()
    {
        PredicateReplay rule = null;
        return new int[0].All(rule.Positive);
    }

    [ProveFails("calls System.Linq.Enumerable::All on null")]
    static bool AllNullSource() => Enumerable.All((int[])null, x => x > 0);

    [ProveFails("calls System.Linq.Enumerable::Any on null")]
    static bool AnyNullSource() => Enumerable.Any((int[])null);

    [ProveFails("calls System.Linq.Enumerable::All with a null predicate")]
    static bool AllNullPredicate() => new int[0].All(null);

    [ProveFails("calls System.Linq.Enumerable::Any with a null predicate")]
    static bool AnyNullPredicate() => new int[0].Any(null);
}

static class SumReplay
{
    [ProveFails("calls System.Linq.Enumerable::Sum on null")]
    static int SumNullSource() => Enumerable.Sum((int[])null);

    [ProveFails("calls System.Linq.Enumerable::Sum with a null selector")]
    static int SumNullSelector() => new int[0].Sum((Func<int, int>)null);
}

static class FoldReplay
{
    [ProveFails("calls System.Linq.Enumerable::Aggregate on null")]
    static int FoldNullSource() => Enumerable.Aggregate((int[])null, 0, (a, x) => a + x);

    [ProveFails("calls System.Linq.Enumerable::Aggregate with a null accumulator")]
    static int FoldNullFunction() => new int[0].Aggregate(0, (Func<int, int, int>)null);

    [ProveFails("returns false")]
    static bool Overdraft()
    {
        var payments = new int[2];
        payments[0] = 4;
        payments[1] = 7;
        return payments.Aggregate(10, (left, p) => left - p) >= 0;
    }

    [ProveFails("divides by zero")]
    static int IndependentDivision(int length)
    {
        // Isolate the division failure from impossible array lengths.
        Prove.Assume(length >= 0 && length <= int.MaxValue / sizeof(int));
        if (length == 0) return 1 / length;
        // The decimal fold is only reached on the other branch.
        _ = new int[length].Aggregate(0m, (total, _) => total);
        return length;
    }

    [ProveFails("skipped: fold invariant inconclusive")]
    static bool DependsOnDecimalFold(int[] items)
    {
        Prove.Assume(items != null);
        return items.Aggregate(1m, (state, _) => -state) == 1m;
    }
}
