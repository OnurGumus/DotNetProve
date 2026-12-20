// Canonical lexical scopes expire the same row as Arena.OpenObjectScope.
static class TemporaryRounds
{
    static byte[] saved;

    [NoEscape, CheckOwnership]
    static int TemporaryLocal()
    {
        using var round = Temporary.Open();
        var queue = new System.Collections.Generic.Queue<byte[]>();
        queue.Enqueue(new byte[4]);
        return queue.Dequeue().Length;
    }

    [NoEscape]
    static int TemporaryReadCell()
    {
        using var round = Temporary.Open();
        int[] cells = new int[1];
        cells[0] = 20;
        return cells[0];
    }

    [NoEscape]
    static int Consecutive()
    {
        int total;
        using (Temporary.Open()) total = new int[5].Length;
        using (Temporary.Open()) total += new int[6].Length;
        return total;
    }

    [NoEscape]
    static int TemporaryLate()
    {
        byte[] data;
        using (Temporary.Open()) data = new byte[4];
        return data.Length;
    }

    static void Retain(byte[] input) => saved = input;

    [NoEscape]
    static void TemporaryCache()
    {
        using var round = Temporary.Open();
        Retain(new byte[4]);
    }

    [NoEscape]
    static byte[] TemporaryReturn()
    {
        using var round = Temporary.Open();
        return new byte[4];
    }

    [NoEscape]
    static void WrongCleanup()
    {
        Temporary.Scope other = default;
        var round = Temporary.Open();
        try { saved = new byte[4]; }
        finally { other.Dispose(); }
    }

    [NoEscape]
    static void ManualTemporary()
    {
        var round = Temporary.Open();
        round.Dispose();
    }

    [NoEscape]
    static void NestedTemporary(Arena arena)
    {
        using var outer = arena.OpenObjectScope();
        using var inner = Temporary.Open();
    }
}
