using System.Collections.Generic;
using System.Diagnostics.Contracts;

sealed partial class World
{
    static bool StartsName(char previous) => previous is '/' or '.' or '<' or ',';

    // Where a generic instance's arguments start: the first '<' that doesn't
    // start a name (C# names its closures <>c__..., after a '/' or first).
    // (List`1/Enumerator<Int32>: the nested name has no `N of its own.)
    public static int GenericArgsAt(string type)
    {
#if SELF_PROOF
        Contract.Requires(type != null);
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
    static int ArgumentEnd(string list, int start)
    {
#if SELF_PROOF
        Contract.Requires(list != null && start >= 0 && start <= list.Length);
        Contract.Ensures(Contract.Result<int>() >= start && Contract.Result<int>() <= list.Length);
        Contract.Ensures(Contract.Result<int>() == list.Length || list[Contract.Result<int>()] == ',');
        int opens = 0, closes = 0;
#endif
        int depth = 0;
        for (int i = start; i < list.Length; i++)
        {
#if SELF_PROOF
            Prove.Invariant(start <= i && i <= list.Length);
            Prove.Invariant(0 <= opens && opens <= i - start);
            Prove.Invariant(0 <= closes && closes <= i - start);
            Prove.Invariant(depth == opens - closes);
            Prove.Decreases((long)list.Length - i);
#endif
            if (list[i] == '<') depth++;
            else if (list[i] == '>') depth--;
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
            if (list[i] == '<') opens++;
            if (list[i] == '>') closes++;
#endif
        }
        return list.Length;
    }

    // "Byte,System.Span`1<Char>" -> ["Byte", "System.Span`1<Char>"]
    public static string[] SplitArgs(string list)
    {
        var parts = new List<string>();
        int start = 0;
        while (true)
        {
            int end = ArgumentEnd(list, start);
            parts.Add(list[start..end]);
            if (end == list.Length) return parts.ToArray();
            start = end + 1;
        }
    }
}
