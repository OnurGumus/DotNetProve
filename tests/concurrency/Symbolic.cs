sealed class Account(int balance)
{
    public int Balance = balance;
    readonly object gate = new();

    public bool Withdraw(int amount)
    {
        if (Balance < amount) return false;
        Balance -= amount;
        return true;
    }

    public bool WithdrawLocked(int amount)
    {
        lock (gate) return Withdraw(amount);
    }
}

static class Symbolic
{
    [ConcurrentProve]
    static bool CannotOverdraw(int balance, int amountA, int amountB)
    {
        Prove.Assume(balance >= 0);
        Prove.Assume(amountA > 0);
        Prove.Assume(amountB > 0);
        var account = new Account(balance);
        var (a, b) = Prove.Concurrent(
            () => account.Withdraw(amountA),
            () => account.Withdraw(amountB));
        return account.Balance >= 0
            && account.Balance == (long)balance - (a ? amountA : 0) - (b ? amountB : 0);
    }

    [ConcurrentProve]
    static bool CannotOverdrawLocked(int balance, int amountA, int amountB)
    {
        Prove.Assume(balance >= 0);
        Prove.Assume(amountA > 0);
        Prove.Assume(amountB > 0);
        var account = new Account(balance);
        var (a, b) = Prove.Concurrent(
            () => account.WithdrawLocked(amountA),
            () => account.WithdrawLocked(amountB));
        return account.Balance >= 0
            && account.Balance == (long)balance - (a ? amountA : 0) - (b ? amountB : 0);
    }

    static void TakeBoth(SharedCounter c, int key, bool reverse)
    {
        if (key == 42 && reverse) c.Reverse();
        else c.Both();
    }

    [ConcurrentProve]
    static bool DeadlockIfReversed(int key, bool reverse)
    {
        var c = new SharedCounter();
        Prove.Concurrent(c.Both, () => TakeBoth(c, key, reverse));
        return c.Count == 2;
    }

    [ConcurrentProve]
    static bool SharedOrder(int key, bool reverse)
    {
        var c = new SharedCounter();
        Prove.Concurrent(() => TakeBoth(c, key, reverse), () => TakeBoth(c, key, reverse));
        return c.Count == 2;
    }

    // Checks disjunctive preconditions on a smaller domain. SharedOrder
    // above is the fix for all inputs, including the original deadlock.
    [ConcurrentProve]
    static bool ConsistentWhenAllowed(int key, bool reverse)
    {
        Prove.Assume(key != 42 || !reverse);
        var c = new SharedCounter();
        Prove.Concurrent(c.Both, () => TakeBoth(c, key, reverse));
        return c.Count == 2;
    }

    [ConcurrentProve]
    static bool Impossible(int amount)
    {
        Prove.Assume(amount > 0);
        Prove.Assume(amount <= 0);
        var c = new SharedCounter();
        Prove.Concurrent(c.Plain, c.Plain);
        return c.Count == 2;
    }

    [ConcurrentProve]
    static bool BadInput(string value)
    {
        var c = new SharedCounter();
        Prove.Concurrent(c.Plain, c.Plain);
        return value == null;
    }

    [ConcurrentProve]
    static bool BranchSetup(bool high)
    {
        var c = new SharedCounter { Count = high ? int.MaxValue : -1 };
        var (a, b) = Prove.Concurrent(() => c.Increment(), () => c.Decrement());
        return c.Count == (high ? int.MaxValue : -1) && a != b;
    }

    [ConcurrentProve]
    static bool SetupError(int divisor)
    {
        var c = new SharedCounter { Count = 1 / divisor };
        Prove.Concurrent(c.Both, c.Both);
        return true;
    }

    [ConcurrentProve]
    static bool EmptyDomain(int initial)
    {
        Prove.Assume(false);
        var c = new SharedCounter { Count = initial };
        Prove.Concurrent(c.Plain, c.Plain);
        return false;
    }

    [ConcurrentProve]
    static bool NoWorkerAssume(int amount)
    {
        var c = new SharedCounter();
        Prove.Concurrent(() => { Prove.Assume(amount > 0); c.Plain(); }, c.Plain);
        return c.Count == 2;
    }
}
