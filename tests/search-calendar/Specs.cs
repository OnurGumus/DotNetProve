using System;
using System.Diagnostics.Contracts;
using System.Collections.Generic;

static class Calls
{
    [Prove] static bool AnyOfTwo(string s) => s.AsSpan().IndexOfAny(',', ';') < s.Length;
    [Prove] static bool AnyOfSet(string s) => s.AsSpan().IndexOfAny(",;") < s.Length;
    [Prove] static bool AnyByte(byte[] a) => a.AsSpan().IndexOfAny((byte)1, (byte)2) < a.Length;
    [Prove] static bool Except(string s) => s.AsSpan().IndexOfAnyExcept(' ') < s.Length;
    [Prove] static bool Last(string s) => s.AsSpan().LastIndexOf(',') < s.Length;
    [Prove] static bool FirstOfYear(int year)
    {
        Contract.Requires(year >= 1 && year <= 9999);
        return new DateTime(year, 1, 1).Year == year;
    }

    [Prove] static bool DateParts(int year, int month, int day)
    {
        Contract.Requires(year >= 1 && year <= 9999);
        Contract.Requires(month >= 1 && month <= 12 && day >= 1 && day <= 28);
        var date = new DateTime(year, month, day);
        return date.Year == year && date.Month == month && date.Day == day;
    }

    // The cast from uint can disappear in IL. The getters still return
    // Int32, even when the prover reuses the constructor arguments.
    [NoOverflow, ProveFails("overflows (unchecked add, Int32)")]
    static bool DateTimeYearOverflow(uint year)
    {
        Contract.Requires(year == 1);
        return unchecked(new DateTime((int)year, 1, 1).Year + int.MaxValue) < 0;
    }

    [NoOverflow, ProveFails("overflows (unchecked add, Int32)")]
    static bool DateTimeMonthOverflow(uint month)
    {
        Contract.Requires(month == 1);
        return unchecked(new DateTime(2000, (int)month, 1).Month + int.MaxValue) < 0;
    }

    [NoOverflow, ProveFails("overflows (unchecked add, Int32)")]
    static bool DateTimeDayOverflow(uint day)
    {
        Contract.Requires(day == 1);
        return unchecked(new DateTime(2000, 1, (int)day).Day + int.MaxValue) < 0;
    }

    [NoOverflow, ProveFails("overflows (unchecked add, Int32)")]
    static bool DateOnlyYearOverflow(uint year)
    {
        Contract.Requires(year == 1);
        return unchecked(new DateOnly((int)year, 1, 1).Year + int.MaxValue) < 0;
    }

    [NoOverflow, ProveFails("overflows (unchecked add, Int32)")]
    static bool DateOnlyMonthOverflow(uint month)
    {
        Contract.Requires(month == 1);
        return unchecked(new DateOnly(2000, (int)month, 1).Month + int.MaxValue) < 0;
    }

    [NoOverflow, ProveFails("overflows (unchecked add, Int32)")]
    static bool DateOnlyDayOverflow(uint day)
    {
        Contract.Requires(day == 1);
        return unchecked(new DateOnly(2000, 1, (int)day).Day + int.MaxValue) < 0;
    }

    [NoOverflow, ProveFails("overflows (unchecked add, Int32)")]
    static bool ConstantDayOverflow(uint n)
    {
        Contract.Requires(n == int.MaxValue);
        return unchecked(new DateOnly(2000, 1, 1).Day + (int)n) < 0;
    }

    [Prove, NoOverflow] static bool SignedDay(uint day)
    {
        Contract.Requires(day >= 1 && day <= 28);
        return new DateOnly(2000, 1, (int)day).Day - 29 < 0;
    }

    [ProveFails("returns false")] static bool SameYearAfterShift(int year)
    {
        Contract.Requires(year == 1999 || year == 2000);
        var date = new DateTime(year, 12, 31);
        return date.AddDays(1).Year == year;
    }

    [ProveFails("returns false")] static bool SameMonthAfterWrite(int month)
    {
        Contract.Requires(month >= 1 && month <= 12);
        var date = new DateOnly(2024, month, 1);
        ref var alias = ref date;
        alias = new DateOnly(2024, 1, 1);
        return date.Month == month;
    }

    [Prove] static bool InJanuary(int day)
    {
        Contract.Requires(day >= 1 && day <= 31);
        return new DateTime(2024, 1, day) >= new DateTime(2024, 1, 1);
    }

    [Prove] static bool NextDay(DateTime d)
    {
        Contract.Requires(d.Year == 2024);
        return d.AddDays(1) > d;
    }
    sealed class Log
    {
        long total;
        readonly LinkedList<string> lines = new();
        public long Total => total;
        public int Count => lines.Count;
        public void Add(long n) { total += n; lines.AddLast("x"); }
    }

    [Prove] static bool AddKeepsTotal(Log log, long n)
    {
        long before = log.Total;
        log.Add(n);
        return log.Total == before + n;
    }

    [ProveFails("returns false")]
    static bool Always(string s) => s.AsSpan().IndexOfAny(',', ';') >= 0;

    [Prove] static bool Earlier(string s, int i)
    {
        int found = s.AsSpan().IndexOfAny(',', ';');
        return i < 0 || i >= found || s[i] != ',' && s[i] != ';';
    }

    [Prove] static bool Later(string s, int i)
    {
        int found = s.AsSpan().LastIndexOf(',');
        return i <= found || i >= s.Length || s[i] != ',';
    }

    [Prove] static bool ArraySet(string s, char[] set) => s.IndexOfAny(set) < s.Length;
    [Prove] static bool LastHit() => "baab".AsSpan().LastIndexOf('a') == 2;
    [Prove] static bool ExceptHit() => "  x ".AsSpan().IndexOfAnyExcept(' ') == 2;
    [Prove] static bool EmptySet(string s) => s.IndexOfAny(Array.Empty<char>()) == -1;

    [Prove] static bool Parts(int m, int d)
    {
        Contract.Requires(m >= 1 && m <= 12 && d >= 1 && d <= 28);
        var date = new DateOnly(2024, m, d);
        return date.Year == 2024 && date.Month == m && date.Day == d;
    }

    [Prove] static bool Bounds(DateOnly d) => d.Year >= 1 && d.Year <= 9999 && d.Month >= 1 && d.Month <= 12 && d.Day >= 1 && d.Day <= 31;
    [Prove] static bool Leap() => new DateOnly(2000, 2, 29).DayNumber == 730178;
    [ProveFails("makes a date out of range")] static int Century(int y)
    {
        Contract.Requires(y == 1900 || y == 2000);
        return new DateTime(y, 2, 29).Year;
    }
    [ProveFails("makes a date out of range")] static int April(int d)
    {
        Contract.Requires(d == 30 || d == 31);
        return new DateOnly(2025, 4, d).Day;
    }

    sealed class Ledger
    {
        int total;
        readonly SortedDictionary<int, int> entries = new();
        public int Total => total;
        public void Add(int n) { total += n; entries[n] = n; }
    }
    [Prove] static bool AddSorted(Ledger ledger, int n)
    {
        int before = ledger.Total;
        ledger.Add(n);
        return ledger.Total == before + n;
    }

    sealed class Custom
    {
        readonly SortedDictionary<int, int> entries;
        public Custom(IComparer<int> comparer) { entries = new(comparer); }
        public void Add(int n) => entries[n] = n;
    }
    [ProveFails("skipped: a sorted dictionary with an unknown comparer")]
    static bool Callback(Custom ledger) { ledger.Add(1); return true; }

    [Prove] static bool Same(string a, string u)
    {
        Contract.Requires(a.Length > 0);
        var t = a.Substring(1);
        return Contract.ForAll(0, 1, i => t == u) == (t == u);
    }

    [Prove] static bool QuantFirst(string text) => Contract.ForAll(0, text.Length, i => text.IndexOf(text[i]) <= i);
    [Prove] static bool QuantLast(string text) => Contract.ForAll(0, text.Length, i => text.LastIndexOf(text[i]) >= i);
    [ProveFails("returns false")] static bool QuantFalse(string text)
    {
        Contract.Requires(text == "aba");
        return Contract.ForAll(0, 3, i => text.IndexOf(text[i]) == i);
    }

    sealed class Mutable
    {
        readonly LinkedList<Log> logs = new();
        public void Add(Log log) => logs.AddLast(log);
    }

    [ProveFails("skipped: an opaque collection write")]
    static bool MutableItem(Mutable m, Log log) { m.Add(log); return true; }
    [ProveFails("skipped: a call to System.Collections.Generic.LinkedList")]
    static bool Contents(Log log) { log.Add(1); return log.Count == 1; }

    [Prove] static bool SetHit() => "ABCD".AsSpan().IndexOfAny("DC") == 2;
    [Prove] static bool EmptySpan() => ReadOnlySpan<int>.Empty.LastIndexOf(3) == -1;
    [ProveFails("null character set")] static int NullSet(string s) => s.IndexOfAny(null!);

    [Prove] static bool IntegerSearch()
    {
        long[] values = [3L, -1L, 0x100000003L, -1L];
        var span = values.AsSpan();
        return span.IndexOfAny(-1L, 0x100000003L) == 1 && span.LastIndexOf(-1L) == 3 &&
            span.LastIndexOfAny(0x100000003L, -2L) == 2 && span.IndexOfAny(-2L, 0x200000003L) == -1;
    }

    [Prove] static bool SignedBytes()
    {
        sbyte[] items = [-128, 1, -128];
        return items.AsSpan().IndexOfAny((sbyte)-1, (sbyte)-128) == 0 && items.AsSpan().LastIndexOf((sbyte)-128) == 2;
    }

    sealed class IntrinsicAttribute : Attribute { }
    [Intrinsic] static bool Throws() => throw new InvalidOperationException();
    [ProveFails("throws")] static bool OrdinaryThrow() => Throws();
}
