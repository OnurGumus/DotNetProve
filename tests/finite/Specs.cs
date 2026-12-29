static class Specs
{
    [Prove, NoThrow, NoOverflow]
    static bool EveryPair()
    {
        int x = Prove.EachInt(-3, 3);
        int y = Prove.EachInt(1, 4);
        return x == (x / y) * y + x % y;
    }

    [Prove, NoThrow]
    static bool LastPair()
    {
        string word = Prove.EachString("ab", 0, 2);
        int y = Prove.EachInt(7, 9);
        return y < 9 || word.Length < 2 || word[0] != 'b' || word[1] != 'b';
    }

    [Prove, NoThrow]
    static bool EmptyWord()
    {
        string word = Prove.EachString("ab", 0, 2);
        return word.Length > 0;
    }

    [Prove, NoThrow, NoOverflow]
    static bool Overflow()
    {
        int x = Prove.EachInt(int.MaxValue - 1, int.MaxValue);
        return x + 1 > x;
    }

    [Prove, NoThrow, NoOverflow]
    static bool UnsignedSum()
    {
        int i = Prove.EachInt(0, 1);
        var data = new List<uint> { uint.MaxValue, 1u };
        return data[i] + data[1 - i] == 0u;
    }

    [Prove, NoThrow, NoOverflow]
    static bool UnsignedFits()
    {
        int i = Prove.EachInt(0, 1);
        IList<uint> data = new List<uint> { int.MaxValue, 1u };
        return data[i] + data[1 - i] == 2147483648u;
    }

    [Prove, NoThrow, NoOverflow]
    static bool UnsignedDifference()
    {
        int i = Prove.EachInt(0, 1);
        var data = new List<uint> { 1u, 0u };
        return data[i] - 1u != 1u;
    }

    static uint Twice(uint n) => n * 2u;

    [Prove, NoThrow, NoOverflow]
    static bool UnsignedProduct()
    {
        int i = Prove.EachInt(0, 1);
        var data = new uint[2];
        data[1] = 1u << 31;
        return Twice(data[i]) == 0u;
    }

    [Prove, NoThrow]
    static bool UnsignedWrapAllowed()
    {
        int i = Prove.EachInt(0, 1);
        var data = new List<uint> { uint.MaxValue, 1u };
        return data[i] + data[1 - i] == 0u;
    }

    [Prove, NoThrow, NoOverflow]
    static bool UnsignedIntermediate()
    {
        int i = Prove.EachInt(0, 1);
        var data = new List<uint> { 0u, uint.MaxValue - 1 };
        return ((data[i] + 1u) | 1u) + 1u == (i == 0 ? 2u : 0u);
    }

    [Prove, NoThrow]
    static bool NegativeLength()
    {
        int n = Prove.EachInt(-1, 1);
        return new int[n].Length == n;
    }

    [Prove, NoThrow]
    static bool TargetAllocation()
    {
        int n = Prove.EachInt(20000, 20000);
        return new int[n].Length == n;
    }

    // The signature also matches the weighted graph probe. The exception
    // handler belongs to an ordinary spec and needs the general interpreter.
    [Prove, NoThrow]
    static bool UnrelatedHandler(IList<IList<string>> edges, double[] weights, IList<IList<string>> queries)
    {
        try { return weights.Length >= 0; }
        catch (NullReferenceException) { return true; }
    }

    [Prove, NoThrow]
    static bool StorageLimit()
    {
        int n = Prove.EachInt(1000001, 1000001);
        return new int[n].Length == n;
    }

    [Prove, NoThrow]
    static bool BadIndex()
    {
        int i = Prove.EachInt(0, 2);
        var values = new int[2];
        return values[i] == 0;
    }

    [Prove]
    static bool TooLarge()
    {
        int x = Prove.EachInt(1, 501);
        int y = Prove.EachInt(1, 200);
        return x + y > 0;
    }

    [Prove]
    static bool NoInputs()
    {
        int i = Prove.EachInt(4, 3);
        return i > 0;
    }

    [Prove]
    static bool DuplicateAlphabet()
    {
        string word = Prove.EachString("aba", 1, 2);
        return word.Length > 0;
    }

    [Prove]
    static bool UnsupportedOnLastInput()
    {
        int i = Prove.EachInt(1, 7);
        return i < 7 || Environment.TickCount == 0;
    }

    [Prove]
    static bool InclusiveBounds() =>
        Prove.LengthBetween([-2, 3], 2, 2) && Prove.AllBetween([-2, 3], -2, 3) &&
        !Prove.LengthBetween([], 1, 2) && !Prove.AllBetween([-3], -2, 3) &&
        Prove.AllBetween([], 0, 0);

    [Prove]
    static bool ReadsInput(int[] values)
    {
        Prove.Assume(values != null && values.Length == 1);
        Prove.ReadOnly(values);
        return values.Length == 1;
    }

    [Prove]
    static void WritesInput(int[] values)
    {
        Prove.Assume(values != null && values.Length == 1);
        Prove.ReadOnly(values);
        values[0] = 1;
    }

    [Prove]
    static void WritesInLoop(int[] values)
    {
        Prove.Assume(values != null && values.Length > 0);
        for (int i = 0; i < values.Length; i++)
        {
            Prove.Invariant(i >= 0);
            Prove.ReadOnly(values);
            values[i] = 0;
        }
    }
}
