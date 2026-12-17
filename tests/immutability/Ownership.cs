using System.Diagnostics.Contracts;

public static class Ownership
{
    static Account Fresh(int amount)
    {
        Contract.Ensures(Contract.Result<Account>().Balance == amount);
        return new Account { Balance = amount };
    }

    [Prove]
    static bool OwnedResults(Account existing, int amount)
    {
        int before = existing.Balance;
        var a = Fresh(amount);
        var b = Fresh(amount);
        a.Balance = amount + 1;
        return existing.Balance == before && b.Balance == amount &&
            !ReferenceEquals(a, b) && !ReferenceEquals(a, existing);
    }

    static Account CopyOrBorrow(Account account, bool copy)
    {
        Contract.Requires(true);
        if (copy) return Fresh(account.Balance);
        return account;
    }

    [Prove]
    static bool MixedResult(Account account, bool copy)
    {
        int before = account.Balance;
        var selected = CopyOrBorrow(account, copy);
        selected.Balance = before + 1;
        return ReferenceEquals(selected, account) == !copy &&
            account.Balance == (copy ? before : before + 1);
    }

    [ProveFails("returns false")]
    static bool MixedCanAlias()
    {
        var a = new Account();
        CopyOrBorrow(a, false).Balance = 1;
        return a.Balance == 0;
    }

    static void SetTag(Account account, bool copy)
    {
        Contract.Requires(true);
        CopyOrBorrow(account, copy).Tag = 7;
    }

    [Prove]
    static bool MixedFrame(Account account, bool copy)
    {
        int before = account.Tag, balance = account.Balance;
        SetTag(account, copy);
        return account.Balance == balance && (!copy || account.Tag == before);
    }

    [ProveFails("returns false")]
    static bool MixedWrite()
    {
        var account = new Account();
        SetTag(account, false);
        return account.Tag == 0;
    }

    static Account Borrow(Holder holder, bool primary)
    {
        Contract.Requires(true);
        return primary ? holder.Account : holder.Other;
    }

    [Prove]
    static bool BorrowedFields(Holder holder, bool primary)
    {
        var selected = Borrow(holder, primary);
        var expected = primary ? holder.Account : holder.Other;
        selected.Tag = 9;
        return ReferenceEquals(selected, expected) && expected.Tag == 9;
    }

    [ProveFails("returns false")]
    static bool BorrowedOverlap()
    {
        var holder = new Holder();
        holder.Account = holder.Other;
        Borrow(holder, true).Tag = 8;
        return holder.Other.Tag == 0;
    }

    // The bit test is outside the guard language. Either origin can win.
    static Account ByFlag(Account a, Account b, int flags)
    {
        Contract.Requires(true);
        return (flags & 1) == 0 ? a : b;
    }

    [Prove]
    static bool EitherOrigin(Account a, Account b, int flags)
    {
        var result = ByFlag(a, b, flags);
        return ReferenceEquals(result, a) || ReferenceEquals(result, b);
    }

    [ProveFails("returns false")]
    static bool MayReturnFirst()
    {
        var a = new Account();
        ByFlag(a, new Account(), 0).Tag = 1;
        return a.Tag == 0;
    }

    [ProveFails("returns false")]
    static bool MayReturnSecond()
    {
        var b = new Account();
        ByFlag(new Account(), b, 1).Tag = 1;
        return b.Tag == 0;
    }

    // An unknown alternative must invalidate the known fresh one.
    static Account? MaybeFresh(bool create)
    {
        Contract.Requires(true);
        if (create) return new Account();
        return null;
    }

    [ProveFails("returns false")]
    static bool CanReturnNull() => MaybeFresh(false) != null;

    // Freshness alone cannot establish a field's initial value.
    [ProveFails("returns false")]
    static bool FreshHasContents() => CopyOrBorrow(new Account { Balance = 9 }, true).Balance == 0;

    sealed class Pair
    {
        public Account Left;
        public readonly Account Right;

        public Pair(Account left, Account right)
        {
            Left = left;
            Right = right;
        }
    }

    static Pair MakePair(bool shared)
    {
        Contract.Requires(true);
        var left = Fresh(1);
        return new Pair(left, shared ? left : Fresh(1));
    }

    [Prove]
    static bool ChildIdentity(bool shared)
    {
        var pair = MakePair(shared);
        var other = MakePair(shared);
        int before = pair.Right.Tag, separate = other.Left.Tag;
        pair.Left.Tag = before + 1;
        return ReferenceEquals(pair.Left, pair.Right) == shared &&
            pair.Right.Tag == (shared ? before + 1 : before) &&
            other.Left.Tag == separate;
    }

    [ProveFails("returns false")]
    static bool SharedFreshChild()
    {
        var pair = MakePair(true);
        pair.Left.Tag = 9;
        return pair.Right.Tag != 9;
    }

    static Pair Wrap(Account a, Account b)
    {
        Contract.Requires(true);
        return new Pair(b, a);
    }

    [Prove]
    static bool BorrowedChildren(Account a, Account b)
    {
        var pair = Wrap(a, b);
        pair.Left.Balance = 7;
        return ReferenceEquals(pair.Left, b) && ReferenceEquals(pair.Right, a)
            && b.Balance == 7;
    }

    [ProveFails("returns false")]
    static bool SharedInputs()
    {
        var account = new Account();
        var pair = Wrap(account, account);
        pair.Left.Tag = 7;
        return pair.Right.Tag == 0;
    }

    // Only the memory version initialized by the factory has these links.
    [Prove]
    static bool ReplaceChild(Account a, Account b)
    {
        var pair = Wrap(a, a);
        pair.Left = b;
        return ReferenceEquals(pair.Left, b) && ReferenceEquals(pair.Right, a);
    }

    static Pair Relink(Account a, Account b)
    {
        Contract.Requires(true);
        var pair = new Pair(a, a);
        pair.Left = b;
        return pair;
    }

    [ProveFails("returns false")]
    static bool ReplacedInsideFactory()
    {
        var a = new Account();
        return ReferenceEquals(Relink(a, new Account()).Left, a);
    }

    [Prove]
    static bool OwnedRelink(Account a, Account b)
    {
        var pair = Relink(a, b);
        return ReferenceEquals(pair.Left, b) && ReferenceEquals(pair.Right, a);
    }

    static Pair RelinkAndWrite(Account a, Account b)
    {
        Contract.Requires(true);
        var pair = new Pair(a, a);
        var previous = pair.Left;
        pair.Left = b;
        previous.Tag = 1;
        pair.Left.Balance = 2;
        return pair;
    }

    [Prove]
    static bool OwnedLinksFrame(Account a, Account b)
    {
        int balance = a.Balance, tag = b.Tag;
        var pair = RelinkAndWrite(a, b);
        return ReferenceEquals(pair.Left, b) && (ReferenceEquals(a, b) ||
            (a.Balance == balance && b.Tag == tag));
    }

    [ProveFails("returns false")]
    static bool OwnedLinksWrite()
    {
        var b = new Account();
        RelinkAndWrite(new Account(), b);
        return b.Balance == 0;
    }

    [ProveFails("returns false")]
    static bool OwnedPreviousWrite()
    {
        var a = new Account();
        RelinkAndWrite(a, new Account());
        return a.Tag == 0;
    }

    static Pair MaybeRelink(Account a, Account b, bool replace)
    {
        Contract.Requires(true);
        var pair = Wrap(a, a);
        if (!replace) return pair;
        pair.Left = b;
        return pair;
    }

    [Prove]
    static bool OwnedBranches(Account a, Account b, bool replace)
    {
        var first = MaybeRelink(a, b, replace);
        var second = MaybeRelink(a, b, !replace);
        return !ReferenceEquals(first, second) &&
            ReferenceEquals(first.Left, replace ? b : a) &&
            ReferenceEquals(second.Left, replace ? a : b) &&
            ReferenceEquals(first.Right, a) && ReferenceEquals(second.Right, a);
    }

    static Account Publish(Pair pair, Account source, bool copy)
    {
        Contract.Requires(true);
        var selected = CopyOrBorrow(source, copy);
        pair.Left = selected;
        return selected;
    }

    [Prove]
    static bool PublishedChoice(Account source, bool copy)
    {
        var pair = new Pair(source, source);
        int tag = source.Tag;
        var selected = Publish(pair, source, copy);
        selected.Tag = tag + 1;
        return ReferenceEquals(pair.Left, selected) && ReferenceEquals(pair.Right, source) &&
            ReferenceEquals(selected, source) == !copy &&
            pair.Left.Tag == tag + 1 && source.Tag == (copy ? tag : tag + 1);
    }

    [ProveFails("returns false")]
    static bool PublishedBorrow()
    {
        var source = new Account();
        var pair = new Pair(new Account(), source);
        Publish(pair, source, false);
        pair.Left.Tag = 7;
        return source.Tag == 0;
    }

    static void MaybePublish(Pair pair, Account next, bool replace)
    {
        Contract.Requires(true);
        if (replace) pair.Left = next;
    }

    [ProveFails("returns false")]
    static bool SkippedPublication()
    {
        var next = new Account();
        var pair = new Pair(new Account(), next);
        MaybePublish(pair, next, false);
        return ReferenceEquals(pair.Left, next);
    }

    // A write after publication targets the replacement account.
    static void PublishAndWrite(Pair pair, Account next)
    {
        Contract.Requires(true);
        pair.Left = next;
        pair.Left.Tag = 7;
    }

    [ProveFails("returns false")]
    static bool PublishedWrite()
    {
        var next = new Account();
        PublishAndWrite(new Pair(new Account(), next), next);
        return next.Tag == 0;
    }

    [Prove]
    static bool ConditionalIdentity(Account old, Account next, bool replace)
    {
        var pair = new Pair(old, old);
        MaybePublish(pair, next, replace);
        return ReferenceEquals(pair.Left, replace ? next : old) && ReferenceEquals(pair.Right, old);
    }

    static void PublishPositive(Pair pair, Account next)
    {
        Contract.Requires(true);
        if (pair.Left.Tag <= 0) return;
        pair.Left = next;
    }

    [Prove]
    static bool ConditionalGuard(Account old, Account next)
    {
        var pair = new Pair(old, old);
        bool positive = old.Tag > 0;
        PublishPositive(pair, next);
        return ReferenceEquals(pair.Left, positive ? next : old);
    }

    static void PublishCompared(Pair pair, Account next)
    {
        Contract.Requires(true);
        bool enabled = pair.Left.Tag <= 0;
        MaybePublish(pair, next, enabled);
    }

    [Prove]
    static bool ConditionalComparison(Account old, Account next)
    {
        var pair = new Pair(old, old);
        PublishCompared(pair, next);
        return ReferenceEquals(pair.Left, old.Tag <= 0 ? next : old);
    }

    // The bit test is outside the guard language. Both outcomes remain possible.
    static void PublishByFlag(Pair pair, Account next, int flags)
    {
        Contract.Requires(true);
        if ((flags & 1) != 0) pair.Left = next;
    }

    [Prove]
    static bool ConditionalUnknown(Account old, Account next, int flags)
    {
        var pair = new Pair(old, old);
        PublishByFlag(pair, next, flags);
        return ReferenceEquals(pair.Left, old) || ReferenceEquals(pair.Left, next);
    }

    [ProveFails("returns false")]
    static bool ConditionalCanSkip()
    {
        var next = new Account();
        var pair = new Pair(new Account(), next);
        PublishByFlag(pair, next, 0);
        return ReferenceEquals(pair.Left, next);
    }

    [ProveFails("returns false")]
    static bool ConditionalCanStore()
    {
        var old = new Account();
        var pair = new Pair(old, old);
        PublishByFlag(pair, new Account(), 1);
        return ReferenceEquals(pair.Left, old);
    }

    static Account Transfer(Pair first, Pair second, Account next)
    {
        Contract.Requires(true);
        first.Left = next;
        var seen = second.Left;
        second.Left = first.Right;
        return seen;
    }

    [Prove]
    static bool LinksAliased(Pair first, Pair second, Account next)
    {
        var old = second.Left;
        var destination = first.Right;
        var seen = Transfer(first, second, next);
        bool same = ReferenceEquals(first, second);
        return ReferenceEquals(seen, same ? next : old) &&
            ReferenceEquals(first.Left, same ? destination : next) &&
            ReferenceEquals(second.Left, destination);
    }

    [ProveFails("returns false")]
    static bool LinksReadAlias()
    {
        var old = new Account();
        var pair = new Pair(old, old);
        return ReferenceEquals(Transfer(pair, pair, new Account()), old);
    }

    [ProveFails("returns false")]
    static bool LinksLastWrite()
    {
        var next = new Account();
        var pair = new Pair(new Account(), new Account());
        Transfer(pair, pair, next);
        return ReferenceEquals(pair.Left, next);
    }

    static Account TransferLocal(Account old, Account next)
    {
        Contract.Requires(true);
        var pair = new Pair(old, old);
        return Transfer(pair, pair, next);
    }

    [Prove]
    static bool LinksLocalAlias(Account old, Account next) =>
        ReferenceEquals(TransferLocal(old, next), next);

    static Account ForwardTransfer(Pair second, Account next, Pair first)
    {
        Contract.Requires(true);
        return Transfer(first, second, next);
    }

    [Prove]
    static bool LinksForwarded(Pair first, Pair second, Account next)
    {
        var old = second.Left;
        var destination = first.Right;
        var seen = ForwardTransfer(second, next, first);
        bool same = ReferenceEquals(first, second);
        return ReferenceEquals(seen, same ? next : old) &&
            ReferenceEquals(first.Left, same ? destination : next) &&
            ReferenceEquals(second.Left, destination);
    }

    static Account CopyLinks(Holder holder, Account next)
    {
        Contract.Requires(true);
        holder.Account = next;
        holder.Other = holder.Account;
        return holder.Other;
    }

    [Prove]
    static bool LinksThroughGetter(Holder holder, Account next)
    {
        int revision = holder.Revision;
        var result = CopyLinks(holder, next);
        result.Tag = 7;
        return ReferenceEquals(result, next) && holder.Other.Tag == 7 &&
            holder.Account.Tag == 7 && holder.Revision == revision;
    }

    [Prove]
    static bool MixedPublishedFrame(Account old, Account next)
    {
        var pair = new Pair(old, old);
        int tag = old.Tag, balance = next.Balance;
        PublishAndWrite(pair, next);
        return ReferenceEquals(pair.Left, next) && ReferenceEquals(pair.Right, old) &&
            next.Balance == balance && (ReferenceEquals(old, next) || old.Tag == tag);
    }

    static bool MoveAndPost(Holder holder, Account next)
    {
        Contract.Ensures(Contract.Result<bool>());
        Contract.Ensures(holder.Account.Balance == 7);
        holder.Account = next;
        holder.Revision++;
        holder.Account.Balance = 7;
        return true;
    }

    [Prove]
    static bool MixedParent(Holder holder, Account next)
    {
        var old = holder.Account;
        var other = holder.Other;
        int balance = old.Balance, tag = next.Tag;
        return MoveAndPost(holder, next) && ReferenceEquals(holder.Account, next) &&
            ReferenceEquals(holder.Other, other) && next.Balance == 7 && next.Tag == tag &&
            (ReferenceEquals(old, next) || old.Balance == balance);
    }

    [ProveFails("returns false")]
    static bool MixedParentWrite()
    {
        var holder = new Holder();
        MoveAndPost(holder, new Account());
        return holder.Revision == 0;
    }

    static void ForwardPost(Pair pair, Account next)
    {
        Contract.Requires(true);
        PublishAndWrite(pair, next);
    }

    [ProveFails("returns false")]
    static bool MixedForwardedWrite()
    {
        var next = new Account();
        var pair = new Pair(new Account(), next);
        ForwardPost(pair, next);
        return pair.Right.Tag == 0;
    }
}
