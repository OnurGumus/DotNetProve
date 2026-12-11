// An ordinary class: state, a constructor, instance methods with contracts,
// and an object invariant that every method that changes it must keep.

using System.Diagnostics.Contracts;

public sealed class Account
{
    public int Balance { get; private set; }
    public int Limit { get; }

    [ContractInvariantMethod]
    void ObjectInvariant()
    {
        Contract.Invariant(Balance >= 0);
        Contract.Invariant(Balance <= Limit);
    }

    public Account(int limit)
    {
        Contract.Requires(limit >= 0);
        Contract.Ensures(Balance == 0 && Limit == limit);
        Limit = limit;
    }

    public void Deposit(int amount)
    {
        Contract.Requires(amount > 0 && amount <= Limit - Balance);
        Contract.Ensures(Balance == Contract.OldValue(Balance) + amount);
        Balance += amount;
    }

    public void Withdraw(int amount)
    {
        Contract.Requires(amount > 0 && amount <= Balance);
        Contract.Ensures(Balance == Contract.OldValue(Balance) - amount);
        Balance -= amount;
    }

    // No Requires about the balance: the invariant is all it needs.
    public bool TryWithdraw(int amount)
    {
        Contract.Requires(amount > 0);
        if (amount > Balance)
            return false;
        Withdraw(amount);
        return true;
    }

    // Forgets the limit: a deposit can push Balance past Limit.
    [ProveFails("breaks the invariant of Account")]
    public void DepositUnchecked(int amount)
    {
        Contract.Requires(amount > 0);
        Balance += amount;
    }

    // Breaks the invariant, then calls a method that relies on it.
    [ProveFails("breaks the invariant of Account before calling Account::Deposit")]
    public void Refill(int amount)
    {
        Contract.Requires(amount > 0 && amount <= Limit);
        Balance = -1;
        Deposit(amount);
    }

    [Prove]
    static bool DepositThenWithdraw(int limit, int a, int b)
    {
        Prove.Assume(limit >= 0 && a > 0 && a <= limit && b > 0 && b <= a);
        var acc = new Account(limit);
        acc.Deposit(a);
        acc.Withdraw(b);
        return acc.Balance == a - b;
    }

    // Any account anyone passes in: the invariant comes with it.
    [Prove]
    static bool NeverNegative(Account acc, int amount)
    {
        Prove.Assume(acc != null && amount > 0);
        acc.TryWithdraw(amount);
        return acc.Balance >= 0 && acc.Balance <= acc.Limit;
    }

    // Withdrawing more than was deposited breaks Withdraw's Requires.
    [ProveFails("breaks the Requires of Account::Withdraw")]
    static bool Overdraw(int a, int b)
    {
        Prove.Assume(a > 0 && b > 0);
        var acc = new Account(int.MaxValue);
        acc.Deposit(a);
        acc.Withdraw(b);
        return true;
    }
}
