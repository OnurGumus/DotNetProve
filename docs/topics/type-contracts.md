# Check interfaces and object invariants

Two promises are easy to break without noticing:

- **An interface says what its callers may do.** A new implementation rejects an
  input that the interface allows, or returns something the interface rules out.
  Code that worked with the old implementation fails with the new one.
- **A class has a rule about its own data**, such as "the balance is never negative".
  One method forgets the rule, and every other method that relied on it is now wrong.

You can write each promise down once, on the interface or the class. DotNetProve then
checks every implementation, or every method that changes the object.

| What do you want to state? | Section |
| --- | --- |
| What every implementation of an interface must do | [Interface contracts](#interface-contracts), with a [worked example](../how-to/check-substitution.md) |
| What is always true of an object between calls | [Object invariants](#object-invariants) |
| The same for a class hierarchy | [Inherited invariants](#inherited-invariants) |
| The same for a record or an F# union | [Records and unions](#records-and-unions) |

The examples use `Contract.Requires` and `Contract.Ensures`. If those are new to you, start
with [setting up contracts](../specs.md#set-up-contracts).

## Interface contracts

An interface method has no body, so there is no place in it for `Contract.Requires` or
`Contract.Ensures`. Put them in a separate abstract class instead, called the **companion**
here. Two standard Code Contracts attributes tie the pair together:

- `[ContractClass]` on the interface names the companion.
- `[ContractClassFor]` on the companion names the interface.

This C# excerpt is from the [hierarchy tests](../../tests/hierarchy/Specs.cs). A credit must
accept any amount from zero up, and must return the amount it was given:

```csharp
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
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<ContractClass(typeof<CreditContract>)>]
type ICredit =
    abstract Apply: int -> int

and [<AbstractClass; ContractClassFor(typeof<ICredit>)>] CreditContract() =
    interface ICredit with
        member _.Apply amount =
            Contract.Requires(amount >= 0)
            Contract.Ensures(Contract.Result<int>() = amount)
            0

type Credit() =
    interface ICredit with
        member _.Apply amount = amount
```

The companion exists only to hold the contract. The prover reads the contract calls in it, and the
value it returns doesn't matter. `Credit` is the code that gets checked. It needs no `[Prove]` marker.

The price example uses the same pattern for `Quote`. In F#, define the two types
together with `and` so their attributes can refer to each other.

```csharp
[ContractClass(typeof(PriceContract))]
public interface IPrice
{
    int Quote(int amount);
}

[ContractClassFor(typeof(IPrice))]
abstract class PriceContract : IPrice
{
    public int Quote(int amount)
    {
        Contract.Requires(amount >= 0);
        Contract.Ensures(Contract.Result<int>() == amount);
        return default;
    }
}

public class ExactPrice : IPrice
{
    public int Quote(int amount) => amount;
}
```

<div class="fs-alt"></div>

```fsharp
module Hierarchy

open System.Diagnostics.Contracts

[<ContractClass(typeof<PriceContract>)>]
type IPrice =
    abstract Quote: int -> int

and [<AbstractClass; ContractClassFor(typeof<IPrice>)>] PriceContract() =
    interface IPrice with
        member _.Quote amount =
            Contract.Requires(amount >= 0)
            Contract.Ensures(Contract.Result<int>() = amount)
            0

type ExactPrice() =
    interface IPrice with
        member _.Quote amount = amount
```

Compile the interface and the companion with `CONTRACTS_FULL`, or the compiler leaves the
contracts out. For a full example with a bug to fix, follow the
[stock feed walkthrough](../how-to/check-substitution.md).

### Check each implementation

Select the method by name:

```sh
dotnet prove Specs.dll --only Quote
```

`--only Quote` also selects implementations with qualified names, such as
`Hierarchy.IPrice.Quote`. `ExactPrice` passes. Here are two ways to break it:

| Change to `ExactPrice` | What the prover reports |
| --- | --- |
| Use `if amount = 5 then 0 else amount` as the body | `breaks the Ensures of Hierarchy/IPrice::Quote`, when `amount = 5` |
| Add `Contract.Requires(amount > 0)` to the original body | `requires more than Hierarchy/IPrice::Quote`, when `amount = 0` |

The first returns the wrong result. The second refuses an input that callers of the interface
are allowed to pass.

The rules behind these results:

- **Inputs.** An implementation must accept every input that its interface allows. It may
  accept more. Its own contract still applies to all the inputs it accepts.
- **Results.** Each normal return must satisfy the interface's `Ensures`, for the inputs
  the interface accepts.
- **Two interfaces, one method.** If two interfaces share a method, each promise is checked on
  the inputs of its own interface.
- **Inherited methods.** When a subclass implements an interface with a method it inherited,
  the subclass's [invariant](#object-invariants) applies to that check.
- **Contradictions.** Requirements that contradict each other leave no valid input, and the
  check fails.

Explicit implementations and overrides are checked too.

### Calls through the interface

If the prover knows which object is behind an interface call, the caller must establish the
interface's precondition. The proof also checks the implementation that the call selects. If you
call the method directly on the concrete type, that type's own rules apply.

If the object can be any implementation of a .NET interface, the prover can't list the classes it
might be. This is called [open dispatch](../reference/objects.md#runtime-types).

### What interface checks support

- Abstract instance members that aren't generic.
- Integer, Boolean or character parameters, and a result of one of those types or `void`.
- Contract conditions built from arguments, constants, `Contract.Result` and
  `Contract.OldValue`.

Companion fields, calls to arbitrary helpers, generic interfaces and default implementations are
outside this check.

### Interfaces in another DLL

Check each assembly that contains implementations. The result covers the implementations found
there. If one is missing or skipped, you have no guarantee for it.

If a separate DLL defines the interface, keep it beside the implementation DLL and the prover finds
it. To select a specific copy, use `--no-neighbours --ref path/to/Api.dll`. The first option turns
off the automatic search, so you must also supply any other references yourself. Loading two copies
of the interface makes the contract ambiguous.

## Object invariants

An **object invariant** is a rule that holds for every object of a class between calls. For an
account, it might be "the balance is at least zero and at most the limit". Write it in a method
marked `[ContractInvariantMethod]`, using `Contract.Invariant`, as in Code Contracts:

```csharp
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

    public void Withdraw(int amount)
    {
        Contract.Requires(amount > 0 && amount <= Balance);
        Contract.Ensures(Balance == Contract.OldValue(Balance) - amount);
        Balance -= amount;
    }

    public bool TryWithdraw(int amount)   // the invariant is all it needs
    {
        Contract.Requires(amount > 0);
        if (amount > Balance)
            return false;
        Withdraw(amount);
        return true;
    }

    [Prove]                               // any account anyone passes in
    static bool NeverNegative(Account acc, int amount)
    {
        Prove.Assume(amount > 0);
        acc.TryWithdraw(amount);
        return acc.Balance >= 0 && acc.Balance <= acc.Limit;
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

type Account(limit: int) =
    do Contract.Requires(limit >= 0)
    let mutable balance = 0

    [<ContractInvariantMethod>]
    member private this.ObjectInvariant() =
        Contract.Invariant(balance >= 0)
        Contract.Invariant(balance <= limit)

    member this.Balance = balance
    member this.Limit = limit

    member this.Withdraw(amount: int) =
        Contract.Requires(amount > 0 && amount <= balance)
        Contract.Ensures((balance = Contract.OldValue(balance) - amount))
        balance <- balance - amount

    member this.TryWithdraw(amount: int) =
        Contract.Requires(amount > 0)
        if amount > balance then false
        else
            this.Withdraw amount
            true

[<Prove>]
let neverNegative (acc: Account) (amount: int) =
    Prove.Assume(amount > 0)
    acc.TryWithdraw amount |> ignore
    acc.Balance >= 0 && acc.Balance <= acc.Limit
```

All of these checks pass. `TryWithdraw` shows what the invariant gives you. When the amount is more than
the balance, the method returns `false`. Otherwise it calls `Withdraw`, which needs
`amount <= Balance`, and the `if` has established that. No method has to ask its caller for a valid
balance.

`NeverNegative` is a spec about any account that anyone could pass in. It has no assumption about the
account's fields, because the invariant already covers them.

Now add a method that forgets the limit. This one is in the
[C# tests](../../tests/csharp/Account.cs), marked `ProveFails` because the failure is expected:

```csharp
// Forgets the limit: a deposit can push Balance past Limit.
[ProveFails("breaks the invariant of Account")]
public void DepositUnchecked(int amount)
{
    Contract.Requires(amount > 0);
    Balance += amount;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Member of the Account type above"
    [<ProveFails("breaks the invariant of Account")>]
    member this.DepositUnchecked(amount: int) =
        Contract.Requires(amount > 0)
        balance <- balance + amount
```

```text
breaks the invariant of Account ... when amount = 2147483417 (0x7FFFFF19), this = { Balance = 519, Limit = 262144 }
breaks the invariant of Account ... when amount = 1073709052 (0x3FFF7FFC), this = { Balance = 65541, Limit = 1073774591 }
```

There is one line for each half of the rule. `this` shows the account before the call, and in both cases it
is valid.

- In the first, 519 plus the amount is larger than an `int` can hold. The sum wraps around to a negative
  balance, which breaks `Balance >= 0`.
- In the second, the new balance is 1073774593. That is 2 over the limit, so it breaks `Balance <= Limit`.

### Who must establish the invariant?

Each part of the program has something to show, and something it can rely on in return:

| Code | Must show | Can rely on |
| --- | --- | --- |
| Constructor | The invariant holds when it finishes. | |
| Method that isn't private and changes the object | The invariant holds on every return. | It holds on entry. |
| Method that isn't private and changes nothing | | It holds on entry. |
| Caller of such a method | The invariant holds before the call. | It holds again after the call. |
| Private method | | Nothing about `this`, because it may run while the invariant is broken. |
| Spec or method that takes an object of the class | | The argument's invariant holds, with no `Prove.Assume` needed. |

A method of the class may break the invariant for a while, as long as it repairs it in time. If it calls
`Deposit` before the repair, the check fails with
`breaks the invariant of Account before calling Account::Deposit`.

#### Objects passed as arguments

A call that uses a contract must establish the invariant of each object it passes.

A method that can write memory must preserve the invariant of its arguments on every normal return. This holds
even if the method returns `void` or assigns a new object to the parameter. The prover also checks this for
methods without a contract that outside code can call. It still reads the bodies of those methods at calls.

#### Objects held in fields, and results

- A contract can rely on the invariant, on entry, of an object held directly in a field of `this` or of a
  reference argument. The caller must establish it before the call.
- Suppose the object is then changed through another reference to it (an **alias**). Reading the field again
  doesn't restore the invariant.
- A method with a contract must establish the invariant of its declared result type when it returns.
- If a call may change arbitrary memory, a field that you read for the first time afterward can need an explicit
  guarantee from that call.
- The prover makes no such assumption for longer chains of fields, such as an object inside an object inside `this`.

### What callers know after a call

Adding an invariant changes what callers can see. A spec that passed before can start failing, for this reason:

Each method that isn't private and changes the object is now proved on its own, and its callers no longer read its
code. They learn only its `Ensures` and the invariant. A method without an `Ensures` tells its callers nothing
about what it changed.

To fix it, give such methods an `Ensures` that says what they change. `Withdraw` above does so with
`Balance == Contract.OldValue(Balance) - amount`. Methods that change nothing, such as getters, are still read as
before.

The prover also assumes, as Code Contracts did, that no code outside the class writes the fields. Use private setters
or private fields so that this is true. An inline helper can still work on a half-updated `this` before its caller
restores the invariant.

### Calls that can re-enter the object

A callback can change an object long after the method that created the callback has returned. In this
[example](../../tests/broken/ObjectBoundaries.cs), `DecOne` returns a function and changes nothing itself. The function
breaks the rule when someone runs it:

```csharp
public sealed class DirectCounter
{
    int _n;
    [ContractInvariantMethod] void Inv() => Contract.Invariant(_n >= 0);
    public Action DecOne() => () => _n = -1;
    [Prove] public static bool DirectValid(DirectCounter c) => c._n >= 0;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<Sealed>]
type DirectCounter() =
    let mutable n = 0

    [<ContractInvariantMethod>]
    member private _.Inv() = Contract.Invariant(n >= 0)

    member _.DecOne() = System.Action(fun () -> n <- -1)
    member private _.Value = n

    [<Prove>]
    static member DirectValid(c: DirectCounter) = c.Value >= 0
```

The prover checks the function's body as a method of its own and reports
`breaks the invariant of DirectCounter`. `DirectValid` relies on that rule, so it isn't proved either.

The prover checks that the object satisfies its invariant when each of these returns:

- a method used as a delegate
- a lambda that captures (uses from outside itself) only `this`
- a C# or F# closure that captures one object with an invariant, plus simple integral values. A closure is a function
  together with the values it captured. The closure itself is always present, but an ordinary reference it captured may
  be null.

It reports these as skipped, when they may change an object with an invariant:

- a callback that may write through a captured holder object or a captured array
- a callback with more complex captures
- an iterator or an async state machine

Proofs that rely on the affected invariant then stay unproved, even if you select them with `--only`.

### Inherited invariants

A derived class inherits every invariant of its base classes, and can add its own. An object must satisfy all of them.
Suppose a base account requires `balance >= 0`, and a capped account also requires `balance <= 10`. Every method on the
capped account must keep both.

The surprise is that a correct base method can break a derived class. This excerpt is from the
[hierarchy tests](../../tests/hierarchy/Specs.cs):

```csharp
public abstract class AccountBase
{
    protected int balance;
    protected AccountBase() { balance = 1; }
    public int Balance => balance;

    [ContractInvariantMethod]
    private void Valid() => Contract.Invariant(balance >= 0);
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
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<AbstractClass>]
type AccountBase =
    val mutable internal balance: int
    new () = { balance = 1 }

    member this.Balance = this.balance

    [<ContractInvariantMethod>]
    member private this.Valid() = Contract.Invariant(this.balance >= 0)

type Adjustable() =
    inherit AccountBase()

    [<ProveFails("breaks the invariant of Restricted")>]
    member this.ResetHigh() = this.balance <- 100

[<Sealed>]
type Restricted() =
    inherit Adjustable()

    [<ContractInvariantMethod>]
    member private this.Low() = Contract.Invariant(this.balance < 10)
```

Setting the balance to 100 is fine for the base rule. A `Restricted` object inherits `ResetHigh`, though, and 100 breaks
its own rule that the balance is below 10. The prover reports `breaks the invariant of Restricted`. Change the method or
the hierarchy if a subclass can't honor what the base class offers.

What the prover does with a hierarchy:

- It runs the base initializer on the derived object and checks construction.
- It checks inherited methods that can write state against the stronger, combined rule.
- A virtual call uses the subclass's override, if there is one. A direct call to `base.Reset()` still runs the base
  method.
- An argument declared as the base type gives you only the base class's guarantee.

To get a result you can rely on:

- Keep the whole hierarchy in the specs assembly.
- Keep writes to its fields inside the hierarchy.
- Check the complete assembly, including constructors. A run with `--only` checks the methods you select and the proofs
  they depend on. It doesn't show that every method that could write is safe.

### Records and unions

An immutable object changes only when it is made. Its invariant is therefore a rule about who can make one. The usual
pattern is a private constructor and a factory method that checks the values:

```csharp
#nullable enable   // a plain `Interval` is never null

public sealed record Interval
{
    public int Lo { get; }
    public int Hi { get; }
    private Interval(int lo, int hi) { Lo = lo; Hi = hi; }

    public static Interval Create(int lo, int hi)
    {
        Contract.Requires(lo <= hi);
        return new Interval(lo, hi);
    }

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(Lo <= Hi);
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

type Interval =
    private { Lo: int; Hi: int }

    static member Create(lo: int, hi: int) =
        Contract.Requires(lo <= hi)
        { Lo = lo; Hi = hi }

    [<ContractInvariantMethod>]
    member private this.ObjectInvariant() =
        Contract.Invariant(this.Lo <= this.Hi)
```

`Create` requires `lo <= hi`, so every `Interval` satisfies `Lo <= Hi`. The [nullable
annotation](../reference/types-and-nullability.md#nullable-annotations) `Interval` also promises that `Create` never returns
null.

A positional record, `record Range(int Lo, int Hi)`, can't keep such a rule. Its constructor is public and its properties are
`init`, so anyone can write a wrong value. The prover reports `.ctor` (the constructor), `set_Lo` and
`set_Hi` (the setters).

#### What is checked when a record is made

- A private constructor that states no contract of its own is checked at each `new` that calls it. This is why the `Requires`
  on the factory is what establishes the invariant. The same goes for any non-public constructor of a sealed class.
- At `new`, the prover also follows direct field assignments from constructor arguments when the class has an invariant
  and the constructor has no explicit postcondition. It checks the preconditions at the call and the invariant on return.
- A constructor that a derived class may use as its base is proved on its own, as is a struct's constructor.
- A public method with no contract that makes such an object is proved too, because outside code may call it. It counts whether
  it makes the object directly, by an F# union's `NewX`, or through a method of its assembly that has no contract. (`NewX` is the
  method that F# compiles for a case named `X`.)
- The copy that C#'s `with` and F#'s `{ r with ... }` make is checked in the same way.
- An object that a method with a contract returns must satisfy its invariant. That is checked in the method's own proof, and
  callers rely on it.
- Setters are checked, because `init` and `with` can break an invariant.
- Members that the compiler writes for records and unions (`Equals`, `GetHashCode`, `ToString`, `CompareTo`, `<Clone>$`, ...) are
  left alone.

For F# records and unions, see the
[F# compiler and type rules](../reference/types-and-nullability.md#f-compiler-and-type-rules).
