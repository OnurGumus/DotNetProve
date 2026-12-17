using System;
using System.Diagnostics.Contracts;
using System.Linq;
using System.Threading;

static class ExceptionExits
{
    // The division throws before the equality can evaluate to false.
    [Throws(typeof(DivideByZeroException)), ProveFails("divides by zero")]
    static int UndefinedPostcondition()
    {
        Contract.Ensures(4 / Contract.Result<int>() == 4);
        return 0;
    }

    [Throws(typeof(DivideByZeroException)), ProveFails("relies on the contract of ExceptionExits::UndefinedPostcondition")]
    static void UsesUndefinedPostcondition()
    {
        if (UndefinedPostcondition() == 0) throw new ArgumentException();
    }

    [Throws(typeof(ArgumentOutOfRangeException))]
    static int GuardBeforeEnsures(int n)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(n);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return n;
    }

    [Throws(typeof(ArgumentOutOfRangeException))]
    static int UsesGuardBeforeEnsures(int n) => GuardBeforeEnsures(n);

    [Throws(typeof(ArgumentException)), ProveFails("throws System.ArgumentOutOfRangeException outside")]
    static int WrongGuardBeforeEnsures(int n)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(n);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return n;
    }

    [NoAlloc, Throws(typeof(ArgumentOutOfRangeException)), ProveFails("allocates: new System.ArgumentOutOfRangeException")]
    static int AllocatingEntryGuard(int n)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(n);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return n;
    }

    [NoAlloc, MustThrow(typeof(OperationCanceledException)), ProveFails("allocates")]
    static void AllocatingCancellation() => new CancellationToken(true).ThrowIfCancellationRequested();

    [NoAlloc, ProveFails("allocates")]
    static void AllocatingCatch(int n)
    {
        try { ArgumentOutOfRangeException.ThrowIfNegative(n); }
        catch (ArgumentOutOfRangeException) { }
    }

    [NoAlloc, Throws(typeof(ArgumentOutOfRangeException))]
    static void GuardNeverAllocates(int n)
    {
        Contract.Requires(n >= 0);
        ArgumentOutOfRangeException.ThrowIfNegative(n);
    }

    [Throws(typeof(OverflowException)), ProveFails("throws System.ArgumentException outside")]
    static void ShortSumCanReturn(int[] xs)
    {
        Contract.Requires(xs != null && xs.Length <= 2);
        _ = xs.Sum();
        if (xs.Length == 0) throw new ArgumentException();
    }

    [MustThrow(typeof(OverflowException))]
    static int OverflowingSum() => new[] { int.MaxValue, 1 }.Sum();

    [Throws(typeof(OverflowException))]
    static void UnreachableAfterSum()
    {
        _ = new[] { int.MaxValue, 1 }.Sum();
        throw new ArgumentException();
    }

    [Throws(typeof(OverflowException)), ProveFails("throws System.ArgumentException outside")]
    static void ReachableAfterSum(int n)
    {
        _ = new[] { int.MaxValue, n }.Sum();
        throw new ArgumentException();
    }
}

public sealed class ExceptionExitsAccount
{
    int balance;

    [ContractInvariantMethod]
    void Invariant() => Contract.Invariant(balance >= 0);

    [Throws(typeof(ArgumentException)), ProveFails("breaks the invariant of ExceptionExitsAccount")]
    public void CorruptReceiver()
    {
        balance = -1;
        throw new ArgumentException();
    }

    [MustThrow(typeof(ArgumentException)), ProveFails("breaks the invariant of argument")]
    public static void CorruptArgument(ExceptionExitsAccount account)
    {
        Contract.Requires(account != null);
        account.balance = -1;
        throw new ArgumentException();
    }

    [Prove, ProveFails("relies on the object checks in ExceptionExitsAccount::CorruptReceiver")]
    public bool ReadsBrokenInvariant() => balance >= 0;
}

public sealed class ExceptionExitsRecovery
{
    int balance;

    [ContractInvariantMethod]
    void Invariant() => Contract.Invariant(balance >= 0);

    [Throws(typeof(ArgumentException))]
    public void ValidExceptionalExit(bool reject)
    {
        balance = 1;
        if (reject) throw new ArgumentException();
        balance = 0;
    }

    [Throws(typeof(ArgumentException))]
    public void ForwardReceiver(bool reject) => ValidExceptionalExit(reject);

    [Throws(typeof(ArgumentException))]
    static void WriteArgument(ExceptionExitsRecovery account, bool reject)
    {
        Contract.Requires(account != null);
        account.balance = 1;
        if (reject) throw new ArgumentException();
        account.balance = 0;
    }

    [Throws(typeof(ArgumentException))]
    public void ForwardArgument(bool reject) => WriteArgument(this, reject);

    [Throws(typeof(ArgumentException))]
    public void RestoreInHandler()
    {
        try
        {
            balance = -1;
            throw new ArgumentException();
        }
        catch (ArgumentException) { balance = 0; }
    }
}

public sealed class ExceptionExitsSummary
{
    int balance;

    [ContractInvariantMethod]
    void Invariant() => Contract.Invariant(balance >= 0);

    [Throws(typeof(ArgumentException))]
    static void Validate(bool reject)
    {
        Contract.Ensures(!reject);
        if (reject) throw new ArgumentException();
    }

    [Throws(typeof(ArgumentException)), ProveFails("breaks the invariant of ExceptionExitsSummary")]
    public void CannotUseEnsuresOnThrow()
    {
        balance = -1;
        Validate(true);
        balance = 0;
    }
}

public sealed class InterruptedReplacement
{
    sealed class Account
    {
        public int Balance;
    }

    sealed class Ledger
    {
        public Account Current = new Account();
        public int Revision;
    }

    readonly Ledger ledger = new Ledger();

    [ContractInvariantMethod]
    void Invariant() =>
        Contract.Invariant(ledger != null && ledger.Current != null && ledger.Current.Balance >= 0);

    [Throws(typeof(DivideByZeroException))]
    static void Install(Ledger target, Account next, int divisor)
    {
        Contract.Requires(target != null && next != null && next.Balance == 0);
        target.Revision = 1 / divisor;
        target.Current = next;
    }

    // Only a normal return replaces the overdrawn account. On a zero
    // divisor the ledger still points to the overdrawn account.
    [Throws(typeof(DivideByZeroException)), ProveFails("breaks the invariant of InterruptedReplacement")]
    public void ReplaceAfterDivision(int divisor)
    {
        ledger.Current.Balance = -1;
        Install(ledger, new Account(), divisor);
    }
}
