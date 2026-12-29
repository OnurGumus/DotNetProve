using System.Diagnostics.Contracts;

static class StringFacts
{
    sealed class Box { public string? Note; }

    [Prove] static bool SubAfterBranchStore(Box box, string s, bool flag)
    {
        Contract.Requires(s.Length < 1000);
        string t = s + "!";
        if (flag) box.Note = t;
        return t.Substring(0).Length == s.Length + 1;
    }

    [Prove] static bool JoinStored(Box box, string s, string u, bool flag)
    {
        Contract.Requires(s.Length > 0);
        string t = s.Substring(1);
        if (flag) box.Note = t;
        string v = flag ? u : t;
        return v.Length == (flag ? u.Length : s.Length - 1);
    }

    [ProveFails("returns false")] static bool BranchNull(Box box, string s)
    {
        string? t = s.Length > 0 ? s.Substring(1) : null;
        box.Note = t;
        return box.Note != null;
    }

    [ProveFails("returns false")] static bool FirstZero(string text)
    {
        Contract.Requires(text == "ab");
        return Contract.ForAll(0, 2, i => text.IndexOf(text[i]) == 0);
    }

    [Prove] static bool WholeSlice(string s) =>
        Contract.ForAll(0, s.Length, i => (s.Substring(i) == s) == (i == 0));

    [ProveFails("returns false")] static bool DifferentSlices(string s, string u)
    {
        Contract.Requires(s.Length == 2 && u.Length == 2);
        return Contract.ForAll(0, 2, i => s.Substring(i) == u);
    }

    sealed class Account
    {
        int value;
        [ContractInvariantMethod] void Invariant() => Contract.Invariant(value >= 0);
        public Account(int n) { Contract.Requires(n >= 0); value = n; }
        public int Read() { Contract.Ensures(Contract.Result<int>() == value); return value; }
        public int Value => value;
    }

    [Prove] static bool Created() => new Account(5).Value == 5;
    [Prove] static bool CreatedRead() => new Account(5).Read() == 5;
    [ProveFails("breaks the Requires")] static bool BadArgument() => new Account(-1).Read() == -1;
    [ProveFails("returns false")] static bool WrongRead() => new Account(5).Read() == 6;
    [Prove] static bool Unchanged(Account a) { int old = a.Value; _ = new Account(5); return old == a.Value; }

    const string LongText = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789abcdef";

    [Prove] static bool LiteralInBody(string s)
    {
        Contract.Requires(s.Length > 0);
        string t = s.Substring(1);
        return Contract.ForAll(0, 1, i => t == LongText) == (t == LongText);
    }

    [Prove] static bool LiteralIdInBody(string s)
    {
        Contract.Requires(s.Length > 0);
        string t = s.Substring(1);
        string u = LongText;
        return Contract.ForAll(0, 1, i => t == u) == (t == u);
    }

    sealed class Named
    {
        string? name;
        int count;
        [ContractInvariantMethod] void Invariant() => Contract.Invariant(count >= 0);
        public Named(string text, int n) { Contract.Requires(n >= 0); name = text; count = n; }
        [NoThrow] public Named(string text) { name = text; }
        public string? Name => name;
    }

    [ProveFails("passes null")] static bool NullName() => new Named(null!, 5).Name == null;
    [Prove] static bool Protected()
    {
        try { _ = new Named("ok"); return true; }
        catch (System.ArgumentException) { return false; }
    }
}
