#nullable enable
static class ExternalCallers
{
    [Prove] static bool Read(Other.Label label) => Other.Example.Length(label) >= 0;
    [Prove] static bool ReadBroken(Other.BrokenLabel label) => Other.Example.Length(label) >= 0;

    [Prove] static bool Checked(int n) => Other.Example.Get(n) == n;
    static long Ordinary(long n) => Other.Example.Get(n);
}
