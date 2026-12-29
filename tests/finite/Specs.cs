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
}
