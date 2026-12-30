using System.Diagnostics;
using System.Diagnostics.Contracts;

static class Coverage
{
    [NoOverflow]
    static int Impossible(int n)
    {
        Contract.Requires(n > 100);
        Contract.Requires(n < 50);
        Contract.Requires(n != 200);
        return n + 1;
    }

    [Prove]
    static bool EmptyAssumptions(int n)
    {
        Prove.Assume(n > 0);
        Contract.Assume(n <= 0);
        return false;
    }

    [Prove]
    static bool EmptyLiteral()
    {
        Prove.Assume(false);
        return false;
    }

    // No counterexample exists, so even an expected failure must fail.
    [ProveFails]
    static bool ExpectedFailure(int n)
    {
        Prove.Assume(n < 0 && n > 0);
        return false;
    }

    static int Redundant(int n)
    {
        Contract.Requires(n > 10);
        Contract.Requires(n != 0);
        Contract.Requires(n < 20);
        return 100 / n;
    }

    [Prove]
    static bool Unreachable(int n)
    {
        Prove.Assume(n >= 0);
        if (n < 0) Contract.Assert(n == 1);
        if (n == -1) Debug.Assert(false);
        if (n > 0) Contract.Assert(n != 0);
        return true;
    }

    // An assertion in a branch pruned before its call still has a site.
    [Prove]
    static bool DeadBranch()
    {
        int[] xs = new int[1];
        if (xs.Length == 0) Contract.Assert(false);
        return true;
    }

    // The assertion is reachable only when a and b alias.
    [Prove]
    static bool SometimesAliases(int[] a, int[] b)
    {
        Prove.Assume(a != null && b != null);
        if (a == b) Contract.Assert(a.Length == b.Length);
        return true;
    }

    [Prove]
    static bool SameArray(int[] a, int[] b)
    {
        Prove.Assume(a != null && b != null);
        Prove.Assume(a == b);
        return a.Length == b.Length;
    }

    [Prove]
    static bool LaterAssumption(int n)
    {
        Contract.Assert(n >= int.MinValue);
        if (n < 0) Prove.Assume(false);
        return n >= 0;
    }

    [Prove]
    static bool Quantified(int n)
    {
        Prove.Assume(Contract.ForAll(0, 2, i => i == n));
        return true;
    }

    [Prove]
    static bool BypassesAssume(int[] a, int[] b)
    {
        if (a == b) Prove.Assume(false);
        return true;
    }

    [Prove]
    static bool SameOrDistinct(int[] a, int[] b)
    {
        Prove.Assume(a != null && b != null);
        Prove.Assume(a != b);
        return true;
    }

    // A real failure must retain its counterexample.
    [Prove]
    static bool ReachableFailure(int n)
    {
        Prove.Assume(n >= 0);
        if (n == 1) Contract.Assert(false);
        return true;
    }

    [MustThrow(typeof(System.ArgumentException))]
    static void NoInvalidInputs(int n)
    {
        Prove.Assume(n < 0);
        Prove.Assume(n >= 0);
        throw new System.ArgumentException();
    }

    // The unrestricted model admits these inputs. Coverage needs a
    // concrete decoding result before it can accept either entry.
    [Prove]
    static bool EmptyDecodedByte(byte[] bytes)
    {
        Contract.Requires(bytes != null && bytes.Length == 1 && System.Text.Encoding.UTF8.GetString(bytes).Length == 0);
        return true;
    }

    [Prove]
    static bool InvalidAsValid(string text)
    {
        Contract.Requires(text == "!" && System.Buffers.Text.Base64Url.IsValid(text));
        return true;
    }
}
