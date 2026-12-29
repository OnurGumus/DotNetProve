using System;
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.X86;

static class Operations
{
    [Prove] static bool Stack()
    {
        Span<byte> b = stackalloc byte[8];
        b[3] = 7;
        return b[3] == 7;
    }

    [Prove] static bool Separated(int x)
    {
        Span<int> a = stackalloc int[3];
        Span<int> b = stackalloc int[3];
        a[2] = x;
        b[2] = 1;
        return a[2] == x && b[2] == 1;
    }

    [ProveFails("out of range|outside its memory")] static int Overrun()
    {
        Span<byte> bytes = stackalloc byte[8];
        return bytes[8];
    }

    [Prove] static bool Vector() => Vector128.Create(1, 2, 3, 4).GetElement(2) == 3;
    [Prove] static bool Lane(int i, int x) => (uint)i >= 4 || Vector128.Create(x, 2, 3, 4).GetElement(i) == (i == 0 ? x : i + 1);
    [ProveFails("returns false")] static bool WrongLane() => Vector128.Create(1, 2, 3, 4).GetElement(1) == 3;
    [ProveFails("vector index out of range")]
    static int WrongIndex() => Vector128.Create(1, 2, 3, 4).GetElement(-1);

    [Prove] static bool Fallback() => !Avx2.IsSupported;
}
