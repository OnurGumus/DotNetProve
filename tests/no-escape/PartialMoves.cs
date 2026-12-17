using System.Threading;

public static class PartialMoves
{
    public sealed class Buffers
    {
        [Owned] public byte[] Left;
        [Owned] public byte[] Right;

        public Buffers(byte[] left, byte[] right)
        {
            Left = left;
            Right = right;
        }
    }

    static int SendPair([Owned] Buffers pair) => pair.Left.Length + pair.Right.Length;
    static int TakeBuffer([Owned] byte[] data) => data.Length;
    static void EditBoth([BorrowedMut] byte[] left, [BorrowedMut] byte[] right)
        => left[0] = right[0];

    [CheckOwnership]
    static int Split()
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        var right = pair.Right;
        var left = Interlocked.Exchange(ref pair.Left, null);
        right[0] = 1;
        return TakeBuffer(left) + right.Length;
    }

    [CheckOwnership]
    static int Refill()
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        var left = Interlocked.Exchange(ref pair.Left, null);
        pair.Left = new byte[2];
        return TakeBuffer(left) + SendPair(pair);
    }

    [CheckOwnership]
    static int IndependentWrites()
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        var left = pair.Left;
        pair.Right[0] = 2;
        left[0] = 3;
        return left[0];
    }

    [CheckOwnership]
    static void TwoViews()
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        EditBoth(pair.Left, pair.Right);
    }

    [CheckOwnership]
    static int OldLeft()
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        var old = pair.Left;
        Interlocked.Exchange(ref pair.Left, null);
        return old.Length;
    }

    [CheckOwnership]
    static int ParentMoved()
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        var old = pair.Left;
        SendPair(pair);
        return old.Length;
    }

    [CheckOwnership]
    static int SameFieldAgain()
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        Interlocked.Exchange(ref pair.Left, null);
        return pair.Left.Length;
    }

    [CheckOwnership]
    static int AliasAfterMove()
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        var alias = pair;
        Interlocked.Exchange(ref pair.Left, null);
        return SendPair(alias);
    }

    [CheckOwnership]
    static int TakeTwice()
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        Interlocked.Exchange(ref pair.Left, null);
        return Interlocked.Exchange(ref pair.Left, null).Length;
    }

    [CheckOwnership]
    static int MaybeEmpty(bool take)
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        if (take) Interlocked.Exchange(ref pair.Left, null);
        return SendPair(pair);
    }

    [CheckOwnership]
    static int MaybeRefilled(bool replace)
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        var left = Interlocked.Exchange(ref pair.Left, null);
        if (replace) pair.Left = left;
        return SendPair(pair);
    }

    [CheckOwnership]
    static int BothRefilled(bool reset)
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        var left = Interlocked.Exchange(ref pair.Left, null);
        if (reset) pair.Left = new byte[1];
        else pair.Left = left;
        return SendPair(pair);
    }

    [return: Owned]
    public static byte[] Unpack([Owned] Graphs.Box box) => Interlocked.Exchange(ref box.Data, null);

    static byte[] BorrowedParent([BorrowedMut] Graphs.Box box) => Interlocked.Exchange(ref box.Data, null);

    static int CannotAssumeDisjoint([Owned] Buffers pair)
        => TakeBuffer(Interlocked.Exchange(ref pair.Left, null));

    static int EstablishIndependence([Owned] Buffers pair, [Owned] byte[] replacement)
    {
        pair.Left = replacement;
        var left = Interlocked.Exchange(ref pair.Left, null);
        return TakeBuffer(left) + pair.Right.Length;
    }

    static int SometimesIndependent([Owned] Buffers pair, bool reset)
    {
        if (reset) pair.Left = new byte[1];
        return TakeBuffer(Interlocked.Exchange(ref pair.Left, null));
    }

    [CheckOwnership]
    static int SharedCannotSplit()
    {
        var pair = new Graphs.Pair(new byte[8]);
        return TakeBuffer(Interlocked.Exchange(ref pair.Left, null));
    }

    [CheckOwnership]
    static int LoopRefill(int count)
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        while (count > 0)
        {
            var old = Interlocked.Exchange(ref pair.Left, null);
            pair.Left = old;
            count--;
        }
        return SendPair(pair);
    }

    [return: Owned]
    static Buffers ReturnPartial()
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        Interlocked.Exchange(ref pair.Left, null);
        return pair;
    }

    [CheckOwnership]
    static int SecondIteration(int count)
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        while (count > 0)
        {
            Interlocked.Exchange(ref pair.Left, null);
            count--;
        }
        return pair.Right.Length;
    }

    [CheckOwnership]
    static int RefillAlias()
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        var alias = pair;
        var data = Interlocked.Exchange(ref pair.Left, null);
        alias.Left = data;
        return SendPair(pair);
    }

    [CheckOwnership]
    static int StaleAfterRefill()
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        var view = pair.Left;
        var data = Interlocked.Exchange(ref pair.Left, null);
        pair.Left = data;
        return view.Length;
    }

    [CheckOwnership]
    static int RefillKeepsSibling()
    {
        var pair = new Buffers(new byte[4], new byte[8]);
        var right = pair.Right;
        var data = Interlocked.Exchange(ref pair.Left, null);
        pair.Left = data;
        right[0] = 2;
        return right[0];
    }

    class OpenBox { [Owned] public byte[] Data; }
    [return: Owned]
    static byte[] OpenLayout([Owned] OpenBox box) => Interlocked.Exchange(ref box.Data, null);

    [CheckOwnership]
    static int NeverFilled()
    {
        var box = new Graphs.Box();
        return Interlocked.Exchange(ref box.Data, null).Length;
    }
}
