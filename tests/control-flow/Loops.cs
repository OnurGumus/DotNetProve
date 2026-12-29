#nullable enable
using System.Diagnostics.Contracts;

static class Flow
{
    [Prove]
    static bool Delimiters(string t)
    {
        int n = 0;
        for (int i = 0; i < t.Length; i++)
        {
            Prove.Invariant(n >= 0 && n <= i && i <= t.Length);
            Prove.Decreases((long)t.Length - i);
            if (t[i] is not ('/' or '.' or '<' or ',')) n++;
        }
        return n <= t.Length;
    }

    [ProveFails("loop invariant is not preserved")]
    static void BadCase(int code)
    {
        for (int i = 0; i < 3; i++)
        {
            Prove.Invariant(0 <= i && i <= 3);
            Prove.Decreases(3L - i);
            switch (code)
            {
                case 0: case 2: continue;
                case 1: case 4: return;
                case 3: i = 5; break;
            }
        }
    }

    [Prove]
    static bool UntilMax()
    {
        int i = 0;
        while (true)
        {
            Prove.Invariant(i >= 0);
            Prove.Decreases((long)int.MaxValue - i);
            if (i == int.MaxValue) return i > 0;
            i++;
        }
    }

    [ProveFails("loop invariant fails on entry")]
    static void BadEntry()
    {
        int i = -1;
        while (true)
        {
            Prove.Invariant(i >= 0);
            Prove.Decreases((long)int.MaxValue - i);
            if (i >= 4) return;
            i++;
        }
    }

    [ProveFails("loop measure does not decrease")]
    static void NoProgress(bool stop)
    {
        int i = 0;
        while (true)
        {
            Prove.Invariant(i >= 0);
            Prove.Decreases((long)int.MaxValue - i);
            if (i == int.MaxValue) return;
            i += stop ? 0 : 1;
        }
    }

    static int Width(int op)
    {
        Contract.Ensures(Contract.Result<int>() == (op switch { 1 => 4, 2 => 8, 3 => 1, 4 => 2, _ => 0 }));
        return op == 1 ? 4 : op == 2 ? 8 : op == 3 ? 1 : op == 4 ? 2 : 0;
    }

    [ProveFails("breaks its Ensures")]
    static int WrongWidth(int op)
    {
        Contract.Ensures(Contract.Result<int>() == (op switch { 1 => 4, 2 => 8, 3 => 1, 4 => 2, _ => 0 }));
        return op == 1 ? 4 : op == 2 ? 8 : op == 3 ? 1 : 0;
    }

    [ProveFails("loop invariant is not preserved")]
    static void BadBackEdge()
    {
        int i = 0;
        while (true)
        {
            Prove.Invariant(i >= 0);
            Prove.Decreases((long)i);
            if (i > 0) return;
            i--;
        }
    }
}
