#nullable enable
using System.Collections.Generic;
using System.Diagnostics.Contracts;

public static class StringSequenceSpecs
{
    [Prove] static bool StringArrayLength(string[] parts) => parts.Length >= 0 && parts.Length < int.MaxValue;

    static bool GenericReferenceIsNull<T>(T value) => (object?)value == null;

    [NoAlloc, Prove] static bool StringArrayNullCheck(string[]? parts)
        => GenericReferenceIsNull(parts) == (parts == null);
    [Prove] static bool StringBuilderItems(string? s)
    {
        var xs = new List<string?> { s, null, s };
        return xs.Count == 3 && xs[1] == null && (object?)xs[0] == (object?)xs[2] && xs[0] == s;
    }

    [Prove] static bool StringArraySlots(string s)
    {
        var a = new string?[3];
        var alias = a;
        a[0] = s;
        alias[1] = s;
        return (object?)a[0] == (object?)a[1] && alias[0] == s && a[2] == null;
    }

    [Prove] static bool StringSnapshots(string s)
    {
        var xs = new List<string> { s, "end" };
        var alias = xs;
        var a = xs.ToArray();
        a[0] = "changed";
        alias[1] = "list";
        var b = xs.ToArray();
        xs.Clear();
        return alias.Count == 0 && a.Length == 2 && b.Length == 2 &&
            a[0] == "changed" && a[1] == "end" && b[0] == s && b[1] == "list";
    }

    [Prove] static bool StoredStringSlice(string s)
    {
        Contract.Requires(s.Length > 0);
        var xs = new List<string> { s.Substring(1), "abc".Substring(1) };
        return xs[0].Length == s.Length - 1 && xs.ToArray()[1] == "bc";
    }

    [Prove] static bool CountInLoop(int n)
    {
        Contract.Requires(n >= 0 && n <= 100);
        var xs = new List<int>();
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(i >= 0 && i <= n && xs.Count == i);
            Prove.Decreases((long)n - i);
            xs.Add(i);
        }
        return xs.Count == n;
    }

    static string[] BuildPair(string s)
    {
        Contract.Ensures(Contract.Result<string[]>() != null && Contract.Result<string[]>().Length == 2);
        return new string[] { s, s };
    }
    [Prove] static bool PairLength(string s) => BuildPair(s).Length == 2;

    [ProveFails("returns false")] static bool StringSnapshotWrong()
    {
        var xs = new List<string> { "first" };
        var a = xs.ToArray();
        xs[0] = "last";
        return a[0] == "last";
    }

    [ProveFails("returns false")] static bool StringAliasWrong()
    {
        var a = new string[] { "old" };
        var alias = a;
        alias[0] = "new";
        return a[0] == "old";
    }

    [ProveFails("breaks its Ensures")] static string[] StringWrongLength()
    {
        Contract.Ensures(Contract.Result<string[]>() != null && Contract.Result<string[]>().Length == 2);
        return new List<string> { "only" }.ToArray();
    }

    [ProveFails("indexes a list out of range")] static string EmptyStringsRead() => new List<string>()[0];
    [ProveFails("reads a string array out of range")] static string EmptyPartsRead() => (new string[0])[0];
    [ProveFails("writes a string array out of range")] static void BadPartWrite() => (new string[1])[1] = "bad";
    [ProveFails("skipped: reference element access")] static string StringInputItem(string[] a) => a[0];
    [ProveFails("skipped: a List<string> input")] static int StringListInput(List<string> xs) => xs.Count;
    [ProveFails("skipped: comparing collection")] static bool CompareSnapshots() =>
        new List<string>().ToArray() == new List<string>().ToArray();
    [ProveFails("skipped: List<string>.Sort")] static void SortStrings() => new List<string>().Sort();
}

public static class StringSequenceGuards
{
    [ProveFails("breaks its Ensures")] static string[]? StringNullResult()
    {
        Contract.Ensures(Contract.Result<string[]>() != null);
        return null;
    }

    [ProveFails("returns false")] static bool StringDuplicateWrong()
    {
        var xs = new List<string> { "same", "same" };
        return xs.Count == 1;
    }

    [ProveFails("returns false")] static bool DistinctTextWrong()
    {
        var a = new[] { "aa", "bb" };
        return a[0] == a[1];
    }

    [ProveFails("skipped: a string list or array stored as another type")] static void StringCovariantWrite()
    {
        object[] a = new string[1];
        a[0] = new object();
    }

    [ProveFails("writes outside loop")] static void StringFrame(int[] allowed)
    {
        var a = new string[1];
        for (int i = 0; i < 1; i++)
        {
            Prove.Invariant(i >= 0 && i <= 1);
            Prove.Modifies(allowed, 0, 0);
            Prove.Decreases(1L - i);
            a[0] = "no";
        }
    }

    [ProveFails("reads the length of null")] static int NullStringsLength(string[]? xs) => xs!.Length;
}

public static class QuantifiedStrings
{
    [Prove] static bool SamePieces()
    {
        var a = new List<string> { "a", "a" }.ToArray();
        return Contract.ForAll(0, a.Length, i => a[i] == "a");
    }

    [Prove] static bool PresentPieces()
    {
        var a = new[] { "first", "second" };
        return Contract.ForAll(0, a.Length, i => a[i] != null);
    }

    [ProveFails("returns false")] static bool DifferentPieces()
    {
        var a = new[] { "a", "b" };
        return Contract.ForAll(0, a.Length, i => a[i] == "a");
    }

    [ProveFails("returns false")] static bool MissingPiece()
    {
        var a = new string?[] { "a", null };
        return Contract.ForAll(0, a.Length, i => a[i] != null);
    }

    [Prove] static bool SymbolicPieces(string s)
    {
        var a = new[] { s, s };
        return Contract.ForAll(0, a.Length, i => a[i] == s);
    }

    [Prove] static bool PieceCharacters()
    {
        var a = new[] { "ax", "by" };
        return Contract.ForAll(0, a.Length, i => a[i].Length == 2 && a[i][1] == "xy"[i]);
    }

    [Prove] static bool StoredSuffix(string text, int start)
    {
        Contract.Requires(0 <= start && start <= text.Length);
        var a = new[] { text.Substring(start) };
        return Contract.ForAll(0, a[0].Length, i => a[0][i] == text[start + i]);
    }

    [Prove] static bool SameListPieces()
    {
        var a = new List<string> { "a", "a" };
        return Contract.ForAll(0, a.Count, i => a[i] == "a");
    }

    [ProveFails("returns false")] static bool WrongPieceCharacter()
    {
        var a = new[] { "ax", "by" };
        return Contract.ForAll(0, a.Length, i => a[i][1] == 'x');
    }

    [Prove] static bool ExistsPiece()
    {
        var a = new string?[] { null, "x", "y" };
        return Contract.Exists(0, a.Length, i => a[i] == "y");
    }

    [ProveFails("returns false")] static bool NoSuchPiece()
    {
        var a = new[] { "x", "y" };
        return Contract.Exists(0, a.Length, i => a[i] == "z");
    }

    [ProveFails("reads a string array out of range")] static void BadPieceBound()
    {
        var a = new[] { "x" };
        _ = Contract.ForAll(0, 2, i => a[i] != null);
    }

    [ProveFails("reads the Length of null")] static void NullPieceMember()
    {
        var a = new string?[] { "x", null };
        _ = Contract.ForAll(0, a.Length, i => a[i]!.Length > 0);
    }

    [ProveFails("returns false")] static bool WrongListPiece()
    {
        var a = new List<string> { "x", "y" };
        return Contract.ForAll(0, a.Count, i => a[i] == "x");
    }

    [ProveFails("skipped: lambda writes memory")] static bool ChangesListInPredicate()
    {
        var a = new List<string> { "a" };
        return Contract.ForAll(0, a.Count, i => { a[i] = "b"; return true; });
    }

    [Prove] static bool DistinctSequenceNames(string[]? a, int a_len, bool a_null)
        => a == null || a.Length >= 0;

    [ProveFails("returns false")] static bool DistinctLengthReport(string[] a, int a_len)
    {
        Contract.Requires(a.Length == 2 && a_len == 3);
        return a.Length == a_len;
    }

    [Prove] static bool EqualStoredPieces()
    {
        var xs = new[] { "abc".Substring(1), "bc" };
        return Contract.ForAll(0, 2, i => xs[i] == xs[0]);
    }

    [ProveFails("returns false")] static bool UnequalStoredPieces()
    {
        var xs = new[] { "abc".Substring(1), "bd" };
        return Contract.ForAll(0, 2, i => xs[i] == xs[0]);
    }

    [Prove] static bool MatchListSnapshot(string x, string y)
    {
        var a = new List<string> { x, y };
        var copy = a.ToArray();
        return Contract.ForAll(0, copy.Length, i => copy[i] == a[i]);
    }

    [ProveFails("returns false")] static bool WrongStoredSuffix(int start)
    {
        Contract.Requires(start == 1);
        var a = new List<string> { "xy".Substring(start) };
        return Contract.ForAll(0, a[0].Length, i => a[0][i] == "xy"[i]);
    }
}
