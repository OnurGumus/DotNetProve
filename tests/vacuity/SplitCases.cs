#nullable enable
using System.Diagnostics.Contracts;
using System.Text.RegularExpressions;

static class SplitCases
{
    [Prove]
    static bool ImpossibleSplit(string s)
    {
        Contract.Requires(s == "a");
        Contract.Requires(s.Split('.').Length == 2);
        return true;
    }

    [Prove]
    static bool DifferentCounts(string s)
    {
        Contract.Requires(s.Split('.').Length == 2);
        Contract.Requires(s.Split('.').Length == 1);
        return true;
    }

    [Prove]
    static bool DifferentParts(string s)
    {
        Contract.Requires(s.Split('.')[0] == "a");
        Contract.Requires(s.Split('.')[0] == "b");
        return true;
    }

    [Prove]
    static bool ReachableSplit(string s)
    {
        Contract.Requires(s.Split('.').Length == 2);
        return true;
    }

    // A valid input exists outside the witness samples. Missing it must
    // leave entry open, never establish a contradiction or a proof.
    [Prove]
    static bool UnsampledSplit(string s)
    {
        Contract.Requires(s.Length == 80);
        Contract.Requires(s.Split('.').Length == 2);
        return true;
    }

    [Prove]
    static bool BeforeSplit(string s)
    {
        Contract.Assert(s != "X");
        _ = s.Split('.');
        return true;
    }

    [Prove]
    static bool UnrelatedSplit(string s)
    {
        _ = s.Split('.');
        return s.Length != 1 || s[0] != 'Z';
    }

    [Prove]
    static bool DiscardedPart(string s)
    {
        _ = s.Split('.')[0];
        return s.Length != 1 || s[0] != 'Z';
    }

    // The separator is always removed. Neither the text alone nor a
    // downstream split can establish a witness for an impossible entry.
    [Prove]
    static bool RemovedSeparator(string s)
    {
        Contract.Requires(Regex.Replace(s, "[.]", "", RegexOptions.None, Regex.InfiniteMatchTimeout).Contains('.'));
        return true;
    }

    [Prove]
    static bool RemovedBeforeSplit(string s)
    {
        Contract.Requires(Regex.Replace(s, "[.]", "", RegexOptions.None, Regex.InfiniteMatchTimeout).Split('.').Length == 2);
        return true;
    }

    [Prove]
    static bool KeptBeforeSplit(string s)
    {
        Contract.Requires(Regex.Replace(s, "[x]", "", RegexOptions.None, Regex.InfiniteMatchTimeout).Split('.').Length == 2);
        return true;
    }

    [Prove]
    static bool NestedSplit(string s)
    {
        Contract.Requires(s.Split('.')[0].Split('.').Length == 2);
        return true;
    }

    static string FixedParts(string s)
    {
        Contract.Requires(s == "X.Y");
        Contract.Ensures(Contract.Result<string>().Length <= s.Length);
        var fields = s.Split('.');
        return fields.Length == 2 ? fields[1] : "";
    }
}
