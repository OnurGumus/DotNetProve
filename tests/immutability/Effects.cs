using System.Diagnostics.Contracts;

public sealed class Account
{
    public int Balance { get; set; }
    public int Tag;
    public int Revision;
}

public static class Effects
{
    static void Credit(int amount, Account to) => to.Balance += amount;

    static void Post(Account from, Account to)
    {
        Contract.Ensures(to.Balance == 7);
        Credit(7 - to.Balance, to);
        from.Revision = 1;
    }

    [Prove]
    static bool PreservesFields(Account from, Account to)
    {
        int balance = from.Balance, tag = from.Tag, revision = to.Revision;
        Post(from, to);
        return from.Tag == tag && (ReferenceEquals(from, to) ||
            (from.Balance == balance && to.Revision == revision));
    }

    [Prove]
    static bool SameAccount(Account account)
    {
        int tag = account.Tag;
        Post(account, account);
        return account.Tag == tag && account.Balance == 7;
    }

    [ProveFails("returns false")]
    static bool OverlappingBalance()
    {
        var account = new Account { Balance = 2 };
        Post(account, account);
        return account.Balance == 2;
    }

    [ProveFails("returns false")]
    static bool OverlappingRevision()
    {
        var account = new Account { Revision = 2 };
        Post(account, account);
        return account.Revision == 2;
    }

    static Account? Identity(Account a) => a.Revision >= 0 ? a : null;

    // The second store targets a call result. Never reuse just the
    // known prefix of a summary when a later receiver is unknown.
    static void Indirect(Account a)
    {
        Contract.Ensures(a.Revision == 1);
        a.Revision = 1;
        Identity(a)!.Tag = 2;
    }

    [ProveFails("returns false")]
    static bool UnknownTarget()
    {
        var a = new Account { Tag = 1 };
        Indirect(a);
        return a.Tag == 1;
    }

    // Reuse the same helper with a different argument order. A summary
    // cached by physical region would miss the second write.
    [ProveFails("returns false")]
    static bool SwappedArguments()
    {
        var a = new Account { Balance = 2 };
        var b = new Account();
        Post(a, b);
        Post(b, a);
        return a.Balance == 2;
    }
}

public static class GuardedEffects
{
    static void SetBalance(Account account, int amount, bool enabled)
    {
        Contract.Ensures(account.Tag == Contract.OldValue(account.Tag));
        if (!enabled) return;
        if (amount > 0) account.Balance = amount;
    }

    [Prove]
    static bool GuardedBalance(Account account, int amount, bool enabled)
    {
        int before = account.Balance;
        SetBalance(account, amount, enabled);
        return enabled && amount > 0 || account.Balance == before;
    }

    [ProveFails("returns false")]
    static bool OppositeCalls()
    {
        var a = new Account { Balance = 1 };
        SetBalance(a, 3, false);
        SetBalance(a, 3, true);
        return a.Balance == 1;
    }

    static void SetEither(Account a, bool first)
    {
        Contract.Ensures(a.Revision == 1);
        if (first) a.Balance = 5;
        else a.Balance = 6;
        a.Revision = 1;
    }

    [ProveFails("returns false")]
    static bool BothArms()
    {
        var a = new Account { Balance = 1 };
        SetEither(a, false);
        return a.Balance == 1;
    }

    static void EnableThenPost(Account owner, Account check)
    {
        Contract.Ensures(owner.Tag == 1);
        owner.Tag = 1;
        if (check.Tag != 0) check.Balance = 5;
    }

    [ProveFails("returns false")]
    static bool ChangedGuard()
    {
        var a = new Account { Balance = 1, Tag = 0 };
        EnableThenPost(a, a);
        return a.Balance == 1;
    }

    static void PostThenReset(Account account)
    {
        Contract.Ensures(account.Balance == 0);
        if (account.Balance > 0) account.Revision = 2;
        account.Balance = 0;
    }

    [Prove]
    static bool GuardBeforeReset(Account account)
    {
        int balance = account.Balance, revision = account.Revision;
        PostThenReset(account);
        return account.Balance == 0 && (balance > 0 || account.Revision == revision);
    }

    [ProveFails("returns false")]
    static bool ResetDoesNotUndoWrite()
    {
        var a = new Account { Balance = 1, Revision = 0 };
        PostThenReset(a);
        return a.Revision == 0;
    }
}

public static class LoopEffects
{
    [Prove]
    static bool LoopFields(Account left, Account right, int n)
    {
        Prove.Assume(n >= 0);
        int tag = left.Tag, revision = right.Revision;
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases((long)n - i);
            var selected = (i & 1) == 0 ? left : right;
            selected.Balance = i;
        }
        return left.Tag == tag && right.Revision == revision;
    }

    [Prove]
    static bool LoopStableGuard(Account account, int n)
    {
        Prove.Assume(n >= 0);
        int before = account.Balance;
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases((long)n - i);
            if (account.Tag > 0) account.Balance = i;
            account.Revision = i;
        }
        return account.Tag > 0 || account.Balance == before;
    }

    [ProveFails("returns false")]
    static bool LoopCounterChanges()
    {
        var account = new Account();
        for (int i = 0; i < 2; i++)
        {
            Prove.Invariant(0 <= i && i <= 2);
            Prove.Decreases(2L - i);
            if (i > 0) account.Tag = 1;
        }
        return account.Tag == 0;
    }

    [ProveFails("returns false")]
    static bool LoopGuardAlias(Account check, Account owner)
    {
        Prove.Assume(check.Tag == 0);
        int before = check.Balance;
        for (int i = 0; i < 2; i++)
        {
            Prove.Invariant(0 <= i && i <= 2);
            Prove.Decreases(2L - i);
            if (check.Tag != 0) check.Balance = before + 1;
            owner.Tag = 1;
        }
        return check.Balance == before;
    }

    static Account? Identity(Account a) => a.Revision >= 0 ? a : null;

    // The second target comes from a call. A partial summary that only
    // included the known Revision store would hide the write to Tag.
    [ProveFails("returns false")]
    static bool LoopUnknownTarget()
    {
        var account = new Account();
        for (int i = 0; i < 2; i++)
        {
            Prove.Invariant(0 <= i && i <= 2);
            Prove.Decreases(2L - i);
            account.Revision = i;
            Identity(account)!.Tag = 1;
        }
        return account.Tag == 0;
    }
}

public sealed class Holder
{
    public Account Account { get; set; } = new Account();
    public Account Other = new Account();
    public int Revision;
}

public static class NestedEffects
{
    static void Update(Holder holder)
    {
        Contract.Ensures(holder.Revision == 1);
        holder.Account.Balance = 7;
        holder.Revision = 1;
    }

    [Prove]
    static bool NestedFields(Holder holder)
    {
        var account = holder.Account;
        int tag = account.Tag, other = holder.Other.Balance;
        Update(holder);
        return holder.Revision == 1 && ReferenceEquals(account, holder.Account)
            && account.Tag == tag && (ReferenceEquals(account, holder.Other) || holder.Other.Balance == other);
    }

    [ProveFails("returns false")]
    static bool SharedAccount()
    {
        var holder = new Holder();
        holder.Account = holder.Other;
        Update(holder);
        return holder.Other.Balance == 0;
    }

    static void Choose(Holder holder, bool first)
    {
        Contract.Ensures(holder.Revision == Contract.OldValue(holder.Revision));
        var selected = first ? holder.Account : holder.Other;
        selected.Balance = 7;
    }

    [Prove]
    static bool NestedChoice(Holder holder, bool first)
    {
        var other = first ? holder.Other : holder.Account;
        int balance = other.Balance;
        Choose(holder, first);
        return ReferenceEquals(holder.Account, holder.Other) || other.Balance == balance;
    }

    static void PostIfEnabled(Holder holder)
    {
        Contract.Ensures(holder.Revision == 1);
        if (holder.Account.Tag != 0) holder.Other.Balance = 7;
        holder.Revision = 1;
    }

    [Prove]
    static bool NestedGuard(Holder holder)
    {
        int before = holder.Other.Balance, tag = holder.Account.Tag;
        PostIfEnabled(holder);
        return tag != 0 || holder.Other.Balance == before;
    }

    static void EnableAndPost(Account control, Holder holder)
    {
        Contract.Ensures(control.Tag == 1);
        control.Tag = 1;
        PostIfEnabled(holder);
    }

    // A previous write through the direct argument can enable a nested
    // write even though the account's tag was zero on entry.
    [ProveFails("returns false")]
    static bool NestedGuardAlias()
    {
        var holder = new Holder();
        var other = holder.Other;
        EnableAndPost(holder.Account, holder);
        return other.Balance == 0;
    }

    [ProveFails("returns false")]
    static bool NestedDirectAlias(Holder holder, Account observer)
    {
        int before = observer.Balance;
        Update(holder);
        return observer.Balance == before;
    }

    static void Replace(Holder holder)
    {
        Contract.Ensures(holder.Revision == 1);
        holder.Revision = 1;
        holder.Account = holder.Other;
        holder.Account.Tag = 8;
    }

    [ProveFails("returns false")]
    static bool Retarget()
    {
        var holder = new Holder();
        var other = holder.Other;
        Replace(holder);
        return other.Tag == 0;
    }
}
