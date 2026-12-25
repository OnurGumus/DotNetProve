using System.Diagnostics.Contracts;

[ContractClass(typeof(CreditContract))]
public interface ICredit
{
    int Apply(int amount);
}

[ContractClassFor(typeof(ICredit))]
abstract class CreditContract : ICredit
{
    public int Apply(int amount)
    {
        Contract.Requires(amount >= 0);
        Contract.Ensures(Contract.Result<int>() == amount);
        return default;
    }
}

public class Credit : ICredit
{
    public virtual int Apply(int amount) => amount;
}

public sealed class LostCredit : Credit
{
    [ProveFails("breaks the Ensures of ICredit::Apply")]
    public override int Apply(int amount) => amount == 1 ? 0 : amount;
}

public sealed class StrictCredit : ICredit
{
    [ProveFails("requires more than ICredit::Apply")]
    public int Apply(int amount)
    {
        Contract.Requires(amount > 0);
        return amount;
    }
}

public sealed class ExplicitCredit : ICredit
{
    int ICredit.Apply(int amount) => amount >= 0 ? amount : throw new System.ArgumentException();

    [Prove]
    public static bool AcceptZero() => ((ICredit)new ExplicitCredit()).Apply(0) == 0;

    [ProveFails("breaks the Requires of ICredit::Apply")]
    public static int RejectNegative() => ((ICredit)new ExplicitCredit()).Apply(-1);
}

public abstract class AccountBase
{
    protected int balance;
    protected AccountBase() { balance = 1; }
    public int Balance => balance;

    [ContractInvariantMethod]
    private void Valid() => Contract.Invariant(balance >= 0);
}

public class Savings : AccountBase
{
    public void Clear() => balance = 0;
}

public sealed class UnsafeSavings : AccountBase
{
    [ProveFails("breaks the invariant of UnsafeSavings")]
    public void Overdraw() => balance = -1;
}

public sealed class Capped : Savings
{
    [ContractInvariantMethod]
    private void UnderLimit() => Contract.Invariant(balance <= 10);

    [ProveFails("breaks the invariant of Capped")]
    public void BreakBase() => balance = -1;

    [ProveFails("breaks the invariant of Capped")]
    public void BreakCap() => balance = 11;

    [Prove]
    public static bool InRange(Capped account)
    {
        Prove.Assume(account != null);
        return account.Balance >= 0 && account.Balance <= 10;
    }
}

public class Adjustable : AccountBase
{
    [ProveFails("breaks the invariant of Restricted")]
    public void ResetHigh() => balance = 100;
}

public sealed class Restricted : Adjustable
{
    [ContractInvariantMethod]
    private void Low() => Contract.Invariant(balance < 10);
}

public sealed class BadStart : AccountBase
{
    [ProveFails("breaks the invariant of BadStart")]
    public BadStart() { balance = -1; }
}

[ContractClass(typeof(DebitContract))]
public interface IDebit
{
    int Apply(int amount);
}

[ContractClassFor(typeof(IDebit))]
abstract class DebitContract : IDebit
{
    public int Apply(int amount)
    {
        Contract.Requires(amount < 0);
        Contract.Ensures(Contract.Result<int>() == 0);
        return default;
    }
}

public sealed class Both : ICredit, IDebit
{
    public int Apply(int amount) => amount < 0 ? 0 : amount;
}

public sealed class IgnoresDebit : ICredit, IDebit
{
    [ProveFails("breaks the Ensures of IDebit::Apply")]
    public int Apply(int amount) => amount == -1 ? -1 : amount < 0 ? 0 : amount;
}

public sealed class ContractedCredit : ICredit
{
    public int Apply(int amount)
    {
        Contract.Requires(amount >= -1);
        return amount;
    }

    [Prove]
    public static bool UsesGuarantee(int amount)
    {
        Prove.Assume(amount >= 0);
        return ((ICredit)new ContractedCredit()).Apply(amount) == amount;
    }
}

public sealed class AssumesPositive : ICredit
{
    [ProveFails("an Assume restricts interface inputs")]
    public int Apply(int amount)
    {
        Prove.Assume(amount > 0);
        return amount;
    }
}

[ContractClass(typeof(ZeroContract))]
interface IZero
{
    bool IsZero(int i);
}

[ContractClassFor(typeof(IZero))]
abstract class ZeroContract : IZero
{
    public bool IsZero(int i)
    {
        Contract.Ensures(Contract.Result<bool>() == (Contract.OldValue(i) == 0));
        return false;
    }
}

sealed class CheckZero : IZero
{
    public bool IsZero(int i) => i == 0;
}

sealed class AlwaysTrue : IZero
{
    [ProveFails("breaks the Ensures of IZero::IsZero")]
    public bool IsZero(int i) => true;
}

public abstract class PositiveStart
{
    protected int amount;
    protected PositiveStart(int value)
    {
        Contract.Requires(value > 0);
        amount = value;
    }

    [ContractInvariantMethod]
    private void Valid() => Contract.Invariant(amount >= 0);
}

public sealed class InvalidStart : PositiveStart
{
    [ProveFails("breaks the Requires of PositiveStart::.ctor")]
    public InvalidStart() : base(0) { }
}

// Only the derived receiver promises this credit policy.
public class Offset
{
    protected int offset;
    public virtual int Apply(int amount) => offset == 0 ? amount : 0;
}

public sealed class ExactCredit : Offset, ICredit
{
    [ContractInvariantMethod]
    private void Exact() => Contract.Invariant(offset == 0);
}

public sealed class ZeroDebit : Offset, IDebit
{
    public ZeroDebit() { offset = 1; }
    [ContractInvariantMethod]
    private void Zero() => Contract.Invariant(offset == 1);
}

// A shared body still owes the policy on each implementing receiver.
public class SharedOffset
{
    protected int offset;
    [ProveFails("breaks the Ensures of ICredit::Apply")]
    public virtual int Apply(int amount) => amount + offset;
}

public sealed class ExactShared : SharedOffset, ICredit
{
    [ContractInvariantMethod]
    private void Exact() => Contract.Invariant(offset == 0);
}

public sealed class VariableShared : SharedOffset, ICredit { }

public class Resettable
{
    protected int value;
    public virtual void Reset() => value = 100;
}

public sealed class SmallReset : Resettable
{
    [ContractInvariantMethod]
    private void Small() => Contract.Invariant(value < 10);
    public override void Reset() => value = 0;

    [ProveFails("breaks the invariant of SmallReset")]
    public void DirectBaseCall() => base.Reset();
}

// Unannotated callers of an interface contract, for --check-callers.
public static class PlainCredit
{
    public static int Unguarded(int n) => ((ICredit)new ContractedCredit()).Apply(n);
    public static int Guarded(int n) => n >= 0 ? ((ICredit)new ContractedCredit()).Apply(n) : 0;

    public static int GuardedLocal(int n)
    {
        return n >= 0 ? Add(n) : 0;
        static int Add(int amount) => ((ICredit)new ContractedCredit()).Apply(amount);
    }
}
