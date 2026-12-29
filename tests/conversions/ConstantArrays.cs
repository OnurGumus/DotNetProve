using System.Linq;

static class ConstantArrays
{
    static bool IsThree(int x) => checked((byte)x) == 3;

    [ProveFails("overflows (checked conversion)")]
    static bool ConstantPredicateThrows() => new[] { 2, 257, 3 }.Any(x => IsThree(x));

    [Prove]
    static bool ConstantPredicateStops() => new[] { 3, 257, 2 }.Any(x => IsThree(x));

    [ProveFails("returns false")]
    static bool ConstantPredicateWrong() => new[] { 2, 3, 257 }.All(x => IsThree(x));

    [Prove]
    static bool ConstantWordOrder(int i)
    {
        var a = new[] { 0x12345678, -1, int.MinValue };
        Prove.Assume(i >= 0 && i < a.Length);
        return a[i] == (i == 0 ? 0x12345678 : i == 1 ? -1 : int.MinValue);
    }

    // Seven distinct bytes exercise both sides of the uneven split.
    [Prove]
    static bool OddInitializer(int i)
    {
        var bytes = new byte[] { 1, 2, 3, 4, 5, 6, 7 };
        Prove.Assume(i >= 0 && i < bytes.Length);
        return bytes[i] == i + 1;
    }

    [ProveFails("returns false")]
    static bool RepeatedLastByte()
    {
        var bytes = new byte[] { 1, 2, 3, 4, 5, 6, 7 };
        return bytes[6] == bytes[5];
    }

    [Prove]
    static bool ConstantBytes()
    {
        var a = new byte[] { 255, 0, 1, 2 };
        var b = new byte[] { 255, 0, 1, 2 };
        a[1] = 12;
        return a != b && a[0] == 255 && a[1] == 12 && b[1] == 0 && b[3] == 2;
    }

    [Prove]
    static bool ConstantShorts()
    {
        var a = new short[] { -32768, -1, 1, 32767 };
        return a[0] == -32768 && a[1] == -1 && a[2] == 1 && a[3] == 32767;
    }

    [Prove]
    static bool ConstantLongs()
    {
        var a = new[] { long.MinValue, 0x0102030405060708L, long.MaxValue };
        return a[0] == long.MinValue && a[1] == 0x0102030405060708L && a[2] == long.MaxValue;
    }

    [Prove]
    static bool ConstantFloats()
    {
        var a = new[] { 1.25f, -2.5f, 3.75f };
        return a[0] == 1.25f && a[1] == -2.5f && a[2] == 3.75f;
    }

    [Prove]
    static bool PartialInitializer(int input)
    {
        var a = new[] { 15, 20, input, 30, 40 };
        return a[0] == 15 && a[1] == 20 && a[2] == input && a[3] == 30 && a[4] == 40;
    }

    [ProveFails("returns false")]
    static bool ConstantNotZero() => new byte[] { 0, 7, 128, 255, 1 }[2] == 0;

    [Prove]
    static bool ConstantDoubles()
    {
        var a = new[] { 0.125, -10.75, 42.0 };
        return a[0] == 0.125 && a[1] == -10.75 && a[2] == 42.0;
    }

    [Prove]
    static bool ConstantFlags()
    {
        var a = new[] { true, true, false, true, false, false, true, false };
        return a[0] && !a[2] && a[6] && !a[7];
    }

    [Prove]
    static bool ConstantChars()
    {
        var a = new[] { 'A', '\u00e5', '\u2603' };
        return a[0] == 65 && a[1] == 229 && a[2] == 9731;
    }

    [NoAlloc, ProveFails("allocates: new array")]
    static int[] ConstantAllocation() => new[] { 1, 2, 3 };

    [Prove]
    static bool ConstantUpdate(int i, int value)
    {
        var a = new[] { 4, 5, 6, 7, 8 };
        Prove.Assume(i >= 0 && i < a.Length && i != 3);
        a[i] = value;
        return a[i] == value && a[3] == 7;
    }

    enum Item : byte { A, B, C, D }

    [ProveFails("returns false")]
    static bool WrongEnum() => new[] { Item.A, Item.B, Item.C, Item.D }[2] == Item.D;

    [Prove]
    static bool ConstantEnum() => new[] { Item.A, Item.B, Item.C, Item.D }[2] == Item.C;
}

// The metadata tests copy each special attribute onto an otherwise ordinary
// initializer storage type. The source assembly itself stays valid.
[System.Runtime.CompilerServices.InlineArray(3)]
internal struct InlineStorage
{
    private int first;
}

internal ref struct ByRefStorage { }
