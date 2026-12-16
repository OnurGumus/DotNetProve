using System.Collections.Generic;
using System.Diagnostics.Contracts;

sealed partial class World
{
    // A dependency with the same simple name as a framework facade
    // may define its own System.UInt32, for example a byte-backed enum.
#if SELF_PROOF
    [NoThrow]
#endif
    internal static bool FrameworkReference(string source, string token) => source switch
    {
        "System.Runtime" => token == "B03F5F7F11D50A3A",
        "netstandard" => token == "CC7B13FFCD2DDD51",
        "mscorlib" => token == "B77A5C561934E089",
        "System.Private.CoreLib" => token == "7CEC85D7BEA7798E",
        _ => false,
    };

#if SELF_PROOF
    [NoThrow]
#endif
    [Pure]
    static bool StartsName(char previous)
    {
        Contract.Ensures(Contract.Result<bool>() ==
            (previous == '/' || previous == '.' || previous == '<' || previous == ','));
        return previous is '/' or '.' or '<' or ',';
    }

    // Where a generic instance's arguments start: the first '<' that doesn't
    // start a name (C# names its closures <>c__..., after a '/' or first).
    // (List`1/Enumerator<Int32>: the nested name has no `N of its own.)
#if SELF_PROOF
    [NoThrow]
#endif
    [Pure]
    public static int GenericArgsAt(string type)
    {
#if SELF_PROOF
        System.ArgumentNullException.ThrowIfNull(type);
        Contract.Ensures(Contract.Result<int>() == -1 ||
            (Contract.Result<int>() > 0 && Contract.Result<int>() < type.Length &&
             type[Contract.Result<int>()] == '<' &&
             !StartsName(type[Contract.Result<int>() - 1])));
        Contract.Ensures(Contract.ForAll(0, Contract.Result<int>() < 0 ? type.Length : Contract.Result<int>(),
            j => j == 0 || type[j] != '<' || type[j - 1] is '/' or '.' or '<' or ','));
#endif
        for (int i = type.IndexOf('<'); i >= 0; i = type.IndexOf('<', i + 1))
        {
#if SELF_PROOF
            Prove.Invariant(i == -1 || (i >= 0 && i < type.Length && type[i] == '<'));
            Prove.Invariant(Contract.ForAll(0, i < 0 ? type.Length : i,
                j => j == 0 || type[j] != '<' || type[j - 1] is '/' or '.' or '<' or ','));
            Prove.Decreases(i < 0 ? 0L : (long)type.Length - i);
#endif
            if (i > 0 && !StartsName(type[i - 1]))
                return i;
        }
        return -1;
    }

    // Scan from a top-level boundary. An unmatched '>' can make depth
    // negative in malformed input, just as in the original single pass.
#if SELF_PROOF
    [NoThrow]
#endif
    [Pure]
    static int ArgumentEnd(string list, int start)
    {
#if SELF_PROOF
        System.ArgumentNullException.ThrowIfNull(list);
#endif
        Contract.Requires(start >= 0 && start <= list.Length);
#if SELF_PROOF
        Contract.Ensures(Contract.Result<int>() >= start && Contract.Result<int>() <= list.Length);
        Contract.Ensures(Contract.Result<int>() == list.Length || list[Contract.Result<int>()] == ',');
        Contract.Ensures(start == list.Length || list[start] != ',' || Contract.Result<int>() == start);
        int opens = 0, closes = 0;
#endif
        int depth = 0;
        for (int i = start; i < list.Length; i++)
        {
#if SELF_PROOF
            Prove.Invariant(start <= i && i <= list.Length);
            Prove.Invariant(i == start || list[start] != ',');
            Prove.Invariant(0 <= opens && opens <= i - start);
            Prove.Invariant(0 <= closes && closes <= i - start);
            Prove.Invariant(depth == opens - closes);
            Prove.Decreases((long)list.Length - i);
#endif
            if (list[i] is '<' or '[') depth++;
            else if (list[i] is '>' or ']') depth--;
            else if (list[i] == ',' && depth == 0)
            {
#if SELF_PROOF
                Contract.Assert(list[i] == ',' && opens == closes);
#endif
                return i;
            }
#if SELF_PROOF
            // Independently count both kinds of bracket and check every
            // position we pass, including commas inside nested arguments.
            Contract.Assert(list[i] != ',' || opens != closes);
            if (list[i] is '<' or '[') opens++;
            if (list[i] is '>' or ']') closes++;
#endif
        }
        return list.Length;
    }

#if SELF_PROOF
    // Check each stored slice against the input, including every UTF-16
    // code unit. Keep these captures out of the production parser.
    static void CheckPart(string text, int start, int end, string part)
    {
        Contract.Assert(part.Length == end - start);
        Contract.Assert(Contract.ForAll(0, part.Length, i => part[i] == text[start + i]));
    }

    static void CheckSnapshot(string[] verified, int count, string[] result)
    {
        Contract.Assert(result.Length == count);
        Contract.Assert(Contract.ForAll(0, result.Length, i => result[i] != null && (object)result[i] == verified[i]));
    }
#endif

    // "Byte,System.Span`1<Char>" -> ["Byte", "System.Span`1<Char>"]
#if SELF_PROOF
    [NoThrow]
#endif
    [Pure]
    public static string[] SplitArgs(string list)
    {
#if SELF_PROOF
        System.ArgumentNullException.ThrowIfNull(list);
        Contract.Ensures(Contract.Result<string[]>() != null);
        Contract.Ensures(Contract.Result<string[]>().Length >= 1 &&
            Contract.Result<string[]>().Length <= list.Length + 1);
        int characters = 0;
        // Remember each checked string so later iterations must preserve it.
        var verified = new string[list.Length + 1];
#endif
        var parts = new List<string>();
        int start = 0;
        while (start <= list.Length)
        {
#if SELF_PROOF
            Prove.Invariant(start >= 0 && start <= list.Length + 1);
            Prove.Invariant(parts.Count >= 0 && parts.Count <= start);
            Prove.Invariant(start == 0 || parts.Count > 0);
            Prove.Invariant(characters == start - parts.Count);
            Prove.Invariant(Contract.ForAll(0, parts.Count, i => parts[i] != null && (object)parts[i] == verified[i]));
            Prove.Decreases((long)list.Length - start + 1);
#endif
            int end = ArgumentEnd(list, start);
            parts.Add(list[start..end]);
#if SELF_PROOF
            // Count what was actually stored. Each part also consumes one
            // separator, including a virtual one after the final part.
            CheckPart(list, start, end, parts[parts.Count - 1]);
            verified[parts.Count - 1] = parts[parts.Count - 1];
            characters += parts[parts.Count - 1].Length;
#endif
            start = end + 1;
        }
#if SELF_PROOF
        Contract.Assert(characters + parts.Count - 1 == list.Length);
#endif
        var result = parts.ToArray();
#if SELF_PROOF
        CheckSnapshot(verified, parts.Count, result);
#endif
        return result;
    }
}

sealed partial class Proof
{
    // Keep compiler-generated names such as <>c__ intact.
#if SELF_PROOF
    [NoThrow]
#endif
    static string OpenName(string type) => World.GenericArgsAt(type) is >= 0 and int lt ? type[..lt] : type;

#if SELF_PROOF
    [NoThrow]
#endif
    static string Short(string key) => key.IndexOf('(') is >= 0 and int i ? key[..i] : key;
}
