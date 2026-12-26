#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Counts the symbol and the decimal digits. A singleton has no count.</summary>
    static int Width(int n) => n == 1 ? 1 : n < 10 ? 2 : n < 100 ? 3 : n < 1000 ? 4 : 5;

    /// <summary>Identifies a digit by its distance from the right edge of the encoding.</summary>
    static char Expected(char[] chars, int a, int b, int position)
    {
        int n = b - a;
        int fromEnd = Width(n) - position;
        int place = fromEnd == 1 ? 1 : fromEnd == 2 ? 10 : fromEnd == 3 ? 100 : 1000;
        return position == 0 ? chars[a] : (char)('0' + n / place % 10);
    }

    /// <summary>Count the slots occupied by complete runs before a boundary.
    /// This scan only reads the input, so no digit writes can affect the count.</summary>
    static int Size(char[] chars, int end)
    {
        int used = 0, start = 0;
        for (int i = 0; i < end; i++)
        {
            if (i + 1 < chars.Length && chars[i] == chars[i + 1]) continue;
            used += Width(i - start + 1);
            start = i + 1;
        }
        return used;
    }

    /// <summary>Checks the output interval for every maximal run and every character within it.
    /// Consecutive runs share a boundary, so the intervals cover exactly the returned prefix.</summary>
    /// <param name="chars">Any input of one to 2,000 characters, including digits.</param>
    /// <param name="a">First index of the selected run.</param>
    /// <param name="b">First index after the run, possibly the end of the array.</param>
    /// <param name="position">Zero selects the symbol. Later positions select the count digits.</param>
    [Prove, NoThrow, NoOverflow]
    static bool EveryRun(char[] chars, int a, int b, int position)
    {
        Prove.Assume(1 <= chars.Length && chars.Length <= 2000);
        Prove.Assume(0 <= a && a < b && b <= chars.Length);
        Prove.Assume(a == 0 || chars[a - 1] != chars[a]);
        Prove.Assume(b == chars.Length || chars[b] != chars[a]);
        Prove.Assume(Contract.ForAll(a, b, t => chars[t] == chars[a]));
        Prove.Assume(0 <= position && position < Width(b - a));

        char expected = Expected(chars, a, b, position);
        int offset = Size(chars, a);
        int next = Size(chars, b);
        int length = Size(chars, chars.Length);

        int used = new Solution().Compress(chars);
        return used == length && used <= chars.Length && 0 <= offset &&
            next == offset + Width(b - a) && next <= used &&
            chars[offset + position] == expected;
    }
}
#endif
