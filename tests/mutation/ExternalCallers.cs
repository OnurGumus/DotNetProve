#nullable enable
static class ExternalCallers
{
    [Prove] static bool Read(Other.Label label) => Other.Example.Length(label) >= 0;
    [Prove] static bool ReadBroken(Other.BrokenLabel label) => Other.Example.Length(label) >= 0;

    [Prove] static bool Checked(int n) => Other.Example.Get(n) == n;
    [Prove] static bool Positive() => Other.Example.Positive(1) > 0;
    static long Ordinary(long n) => Other.Example.Get(n);
}
