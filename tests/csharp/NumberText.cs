#nullable enable
using System;
using System.Globalization;
using static System.Diagnostics.Contracts.Contract;

// Numbers as text. Current-culture text is conditional on an ordinary
// negative sign. Invariant and nonnegative text has no condition.
static class NumberText
{
    [Prove] static bool Prefix(int n) => $"car-{n}".StartsWith("car-", StringComparison.Ordinal);
    [Prove] static bool AddedPrefix(int n) => ("car-" + n).StartsWith("car-", StringComparison.Ordinal);
    [ProveFails("n = 731")] static bool OneNumber(int n) => $"car-{n}" != "car-731";
    [Prove] static bool Digits(int n)
    {
        Requires(n == 42);
        return $"car-{n}!" == "car-42!";
    }
    [Prove] static bool Length(int n)
    {
        Requires(n >= 0);
        return $"{n}".Length is >= 1 and <= 10;
    }
    [ProveFails("returns false")] static bool TooShort(int n)
    {
        Requires(n >= 0);
        return $"{n}".Length <= 9;
    }
    [Prove] static bool SmallestLong(long n)
    {
        Requires(n == long.MinValue);
        return n.ToString(CultureInfo.InvariantCulture) == "-9223372036854775808";
    }
    [Prove] static bool LargestUlong(ulong n)
    {
        Requires(n == ulong.MaxValue);
        return $"{n}" == "18446744073709551615";
    }

    [Prove] static bool InvariantSign(int n)
    {
        Requires(n == -12);
        return string.Create(CultureInfo.InvariantCulture, $"<{n}>") == "<-12>";
    }
    // Some cultures write a different minus sign.
    [ProveFails("returns false")] static bool CultureSign(int n)
    {
        Requires(n == -12);
        return $"<{n}>" == "<-12>";
    }

    [Prove] static bool Mixed(string s, int n, bool b, char c)
    {
        Requires(s.Length == 3 && n == 10);
        return $"{s}:{n}:{b}{c}".Length == (b ? 12 : 13);
    }
    [Prove] static bool SameTemplate(int n) => $"a{n}" == $"a{n}";
    [Prove] static bool DifferentNumbers(uint a, uint b)
    {
        Requires(a != b);
        return a.ToString(CultureInfo.InvariantCulture) != b.ToString(CultureInfo.InvariantCulture);
    }
    // 1 then 23 and 12 then 3 both give 123.
    [ProveFails("returns false")] static bool Ambiguous(byte a, byte b, byte c, byte d)
    {
        Requires(a != c);
        return $"{a}{b}" != $"{c}{d}";
    }

    [Prove] static bool RoundTrip(int n) =>
        int.Parse(n.ToString(CultureInfo.InvariantCulture), CultureInfo.InvariantCulture) == n;
    [Prove] static bool CultureRoundTrip(int n) => int.Parse(n.ToString()) == n;
    [ProveFails("returns false")] static bool WrongRoundTrip(int n)
    {
        Requires(n < 1000);
        return int.Parse((n + 1).ToString()) == n;
    }
    [ProveFails("skipped: System.Int32::Parse with a different culture")] static bool MixedCultures(int n) =>
        int.Parse(n.ToString(), CultureInfo.InvariantCulture) == n;
    [ProveFails("skipped: System.Int32::Parse on text")] static bool ParsesInput(string s) => int.Parse(s) == 0;
    [ProveFails("skipped: string interpolation with a format")] static bool Hex(int n) => $"{n:x4}".Length >= 4;

    [Prove] static bool InLoop(int n)
    {
        Requires(n >= 1 && n <= 3);
        string last = "";
        for (int i = 0; i < n; i++) last = $"{i}";
        return last == $"{n - 1}";
    }
}
