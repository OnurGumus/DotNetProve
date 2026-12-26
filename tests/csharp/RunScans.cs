#nullable enable
using System.Diagnostics.Contracts;

static class RunScanChecks
{
    // A different encoding uses '+' for every repetition, regardless of count.
    static int Cost(int length) => length == 1 ? 1 : 2;

    static char Symbol(char[] text, int from, int to, int index) =>
        index == 0 ? text[from] : '+';

    static int Length(char[] text, int stop)
    {
        int size = 0, first = 0;
        for (int i = 0; i < stop; i++)
        {
            if (i + 1 < text.Length && text[i] == text[i + 1]) continue;
            size += Cost(i - first + 1);
            first = i + 1;
        }
        return size;
    }

    static int Mark(char[] text, char marker)
    {
        int written = 0, first = 0;
        for (int i = 0; i < text.Length; i++)
        {
            if (i + 1 < text.Length && text[i] == text[i + 1]) continue;
            text[written++] = text[i];
            if (i > first) text[written++] = marker;
            first = i + 1;
        }
        return written;
    }

    [Prove, NoThrow, NoOverflow]
    static bool RepeatedSymbol(char[] text, int from, int to, int index)
    {
        Prove.Assume(0 <= from && from < to && to <= text.Length && text.Length <= 10000);
        Prove.Assume(from == 0 || text[from - 1] != text[from]);
        Prove.Assume(to == text.Length || text[to] != text[from]);
        Prove.Assume(Contract.ForAll(from, to, k => text[k] == text[from]));
        Prove.Assume(0 <= index && index < Cost(to - from));
        char expected = Symbol(text, from, to, index);
        int at = Length(text, from);
        int size = Length(text, text.Length);
        return Mark(text, '+') == size && text[at + index] == expected;
    }

    // The length alone cannot distinguish two encodings with different markers.
    [ProveFails("returns false")]
    static bool WrongRunMarker(char[] text)
    {
        Prove.Assume(text.Length == 2 && text[0] == 'a' && text[1] == 'a');
        char expected = Symbol(text, 0, 2, 1);
        int size = Length(text, 2);
        return Mark(text, '-') == size && text[1] == expected;
    }
}
