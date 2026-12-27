using System;
using System.Collections.Generic;
using System.Linq;
using System.Diagnostics.Contracts;

static class Checks
{
    [Prove]
    static bool CopiesCharacters(string text)
    {
        Prove.Assume(text.Length > 0 && text.Length <= 100);
        char[] copy = text.ToCharArray();
        string saved = new string(copy);
        copy[0] = 'x';
        return saved[0] == text[0] && saved.Contains(text[0]);
    }

    [ProveFails("returns false")]
    static bool MutatedCopyChangesSource()
    {
        char[] copy = "ab".ToCharArray();
        string saved = new string(copy, 0, 1);
        copy[0] = 'x';
        return saved[0] == 'x';
    }

    // Zero allocates even for a zero-length string copied from an array.
#pragma warning disable CS0436 // Both BflatLib and Prove.cs provide NoAllocAttribute.
    [NoAlloc, ProveFails("allocates: new System.String")]
#pragma warning restore CS0436
    static int EmptyCopyAllocates(char[] buffer)
    {
        Prove.Assume(buffer.Length == 0);
        return new string(buffer).Length;
    }

    [Prove]
    static bool EmptyCopyIdentity()
    {
        var chars = new char[0];
        string first = new string(chars);
        string second = new string(chars);
        return first == "" && second == first && (object)first != (object)""
            && (object)first != (object)second;
    }

    [Prove]
    static bool NullCopyIdentity()
    {
        string copy = new string((char[]?)null);
        return copy == "" && (object)copy != (object)"";
    }

    [Prove]
    static bool EmptyRangeIdentity()
    {
        string copy = new string(new char[1], 1, 0);
        return copy.Length == 0 && (object)copy != (object)"";
    }

    [ProveFails("returns false")]
    static bool EmptyCopyIsInterned() => (object)new string(new char[0]) == (object)"";

    [Prove]
    static bool SliceCounts() =>
        "abcaa".AsSpan(1, 3).CountAny("aac".AsSpan()) == 2 &&
        "abcaa".AsSpan(1).Count('a') == 2;

    [ProveFails("returns false")]
    static bool RepeatedNeedlesCountTwice() =>
        "aba".AsSpan().CountAny("aa".AsSpan()) == 4;

    [Prove]
    static bool IntegerQueries(int n)
    {
        Prove.Assume(n < 5);
        int[] data = [n, 5, n];
        return data.Max() == 5 && data.Count(n => n == 2) == data.AsSpan().Count(2);
    }

    [ProveFails("returns false")]
    static bool WrongMaximum(int n)
    {
        Prove.Assume(n < 5);
        int[] data = [n, 5, n];
        return data.Max() == n;
    }

    // Zero emits string literals for the assertion's caller information.
    // The loop cannot change the element written before it.
    [Prove]
    static bool ReadOnlyLoop(int n)
    {
        Prove.Assume(0 <= n && n <= 100);
        var items = new int[1];
        items[0] = 7;
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(0 <= i && i <= n);
            Contract.Assert(items[0] == 7);
        }
        return items[0] == 7;
    }

    [ProveFails("returns false")]
    static bool LoopChangesArray(int n)
    {
        Prove.Assume(1 <= n && n <= 100);
        var items = new int[1];
        items[0] = 7;
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(0 <= i && i <= n);
            Contract.Assert(i < n);
            items[0] = 8;
        }
        return items[0] == 7;
    }

    [Prove]
    static bool Rows(int n)
    {
        IList<int>[] rows = [new int[] { n }, new int[] { 0 }];
        return rows[0][0] == n && rows[1].Count == 1;
    }
}
