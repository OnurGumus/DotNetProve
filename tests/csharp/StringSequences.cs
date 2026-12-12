#nullable enable
using System.Collections.Generic;
using System.Diagnostics.Contracts;

public static class StringSequenceSpecs
{
    [Prove] static bool StringArrayLength(string[] parts) => parts.Length >= 0;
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
