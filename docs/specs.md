# Write a spec

[Argument guards](#argument-guards) · [C# example](#c-example) · [F# example](#f-example) · [Purity](#checking-purity) · [Allocations](#checking-allocations) · [Arena lifetimes](#checking-arena-lifetimes) · [Object invariants](#object-invariants) · [Nullability](#nullable-annotations)

A spec is a static method marked `[Prove]` that returns `bool`. It must hold for every input
allowed by `Prove.Assume`. Use `[ProveFails]` to test that the checker finds a counterexample.
With `[ProveFails("skipped: ...")]`, the checker must skip the spec for the stated reason.

## Argument guards

You can check a library that uses ordinary .NET guards. The library needs no
proof annotations, package reference or special build flags. For example,
here is the [library used in the cross-assembly test](../tests/ref-base/PathNames.cs).

```csharp
public static bool SameInitial(string source, string destination)
{
    ArgumentException.ThrowIfNullOrEmpty(source);
    ArgumentException.ThrowIfNullOrEmpty(destination);
    return source[0] == destination[0];
}
```

DotNetProve discovers this method in the compiled library and uses its two
preconditions to prove that both strings have a first character. A developer
who wants to check a caller can put a spec in a [separate project](../tests/reference/Specs.cs).

```csharp
[Prove]
static void ValidNames(string? source, string? destination)
{
    if (!string.IsNullOrEmpty(source) && !string.IsNullOrEmpty(destination))
        PathNames.SameInitial(source, destination);
}
```

Build the specs with a reference to the library. Run `dotnet prove Specs.dll`
with the library DLL beside it, or pass `--ref path/to/Library.dll`. Use the
implementation DLL because the guards live in the method body. A call such
as `PathNames.SameInitial("source", "")` fails the check for `destination`.
Only callers reached by a proof are checked. To let callers rely on a property
of the return value, state it with `Contract.Ensures`.

Consecutive guards at method entry become preconditions when each checks a
parameter directly and the parameter name is a literal or null. Conditional
guards and guards on computed values must be proved safe where they run.

| Guard | Caller must establish |
| --- | --- |
| `ArgumentNullException.ThrowIfNull(x)` (object overload) | `x is not null` |
| `ArgumentException.ThrowIfNullOrEmpty(s)` | `!string.IsNullOrEmpty(s)` |
| `ArgumentOutOfRangeException.ThrowIfNegative(n)` | `n >= 0` |
| `ArgumentOutOfRangeException.ThrowIfZero(n)` | `n != 0` |

The numeric guards support signed and unsigned 8-, 16-, 32-, 64-bit and native integers.

## Set up contracts

DotNetProve also checks methods with contracts in the assembly. `Contract.Requires`
states what callers must supply. `Contract.Ensures` states what the method promises in return.
The prover checks each caller against the preconditions and each method against its own promises.

Import `System.Diagnostics.Contracts` and add the following line inside a `PropertyGroup`
in your project file. Without `CONTRACTS_FULL`, the compiler omits the contract calls.

```xml
<DefineConstants>$(DefineConstants);CONTRACTS_FULL</DefineConstants>
```

### Combining explicit contracts with runtime guards

If you want to state a precondition explicitly, put it before the guard.

```csharp
Contract.Requires(!string.IsNullOrEmpty(path));
ArgumentException.ThrowIfNullOrEmpty(path);
```

Define `CONTRACTS_FULL` only for the build DotNetProve reads. The checker
verifies that the stated precondition makes the guard succeed. For example,
`Contract.Requires(path != null)` lets an empty string reach the guard and
produces a counterexample. The ordinary build keeps the guard. Test exception
types, parameter names and validation order there. The generic overload
`Contract.Requires<TException>` needs the Code Contracts rewriter on modern
.NET even when `CONTRACTS_FULL` is off.

## C# example

Copy [`annotations/Prove.cs`](../annotations/Prove.cs) into the project.

```csharp
using System.Diagnostics.Contracts;

public enum Tier { Basic, Silver, Gold }
public sealed record Order(int Total, Tier Tier);

public static class Pricing
{
    public static int Discount(Order o)
    {
        Contract.Requires(o is not null && o.Total >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= o.Total);
        return o.Tier switch { Tier.Gold => o.Total / 5, Tier.Silver => o.Total / 10, _ => 0 };
    }

    [Prove]
    static bool DiscountNeverExceedsTotal(int total, Tier t)
    {
        Prove.Assume(total >= 0);
        return Discount(new Order(total, t)) <= total;
    }

    [ProveFails("breaks the Requires of")]   // the caller forgot the precondition
    static bool NegativeTotal(int total) => Discount(new Order(total, Tier.Gold)) >= 0;
}
```

`o != null` on a record is a null test when the record is sealed (or internal, a closed hierarchy),
has no static constructor, and its equality is the generated one along its whole base chain; with an
`Equals` of its own, `!=` runs that. A member marked `[CompilerGenerated]` is taken
as the compiler's.

## F# example

Copy [`annotations/Prove.fs`](../annotations/Prove.fs) into the project, first in the compile order.

```xml
<Compile Include="Prove.fs" />
<Compile Include="Specs.fs" />
```

```fsharp
module Pricing

open System.Diagnostics.Contracts

type Tier =
    | Basic = 0
    | Silver = 1
    | Gold = 2

type Order = { Total: int; Tier: Tier }

let discount (o: Order) =
    Contract.Requires(o.Total >= 0)
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= o.Total)
    match o.Tier with
    | Tier.Gold -> o.Total / 5
    | Tier.Silver -> o.Total / 10
    | _ -> 0

[<Prove>]
let discountNeverExceedsTotal (total: int) (t: Tier) =
    Prove.Assume(total >= 0)
    discount { Total = total; Tier = t } <= total

[<ProveFails("breaks the Requires of")>]
let negativeTotal (total: int) = discount { Total = total; Tier = Tier.Gold } >= 0
```

## Run the check

Build your project in Release mode, then point the [CLI](cli.md) at its DLL.
For a project named `Specs` targeting .NET 10, run these commands in the project directory.

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll
```

The discount stays within the order total for every allowed input. The second spec omits
the assumption that the total is nonnegative, so the prover finds a call that violates
the precondition. Both checks should report `ok` because the second one expects that failure.

## F# compiler and type rules

- **No null checks on F# types.** F# code can't make a record, union or F# class null (but with
  `Unchecked.defaultof`), so the prover takes arguments of those types as non-null. Arrays and
  `[<AllowNullLiteral>]` classes may still be null.
- **`Prove` is in the global namespace** in `annotations/Prove.fs`. The prover finds `Prove.Assume` by
  that name, so the type can't sit inside a module or namespace.
- **`Prove.Assume` is `[<MethodImpl(MethodImplOptions.NoInlining)>]`.** fsc inlines an empty method,
  and then the call the prover looks for is gone.
- **Contract helpers: `inline`, in a project of their own.** If you wrap `Contract.Requires`
  (`let inline requires c = Contract.Requires c`), keep it `inline`, so the `Contract` call lands in
  the caller, where `CONTRACTS_FULL` decides whether it stays. Put the helpers in a separate library:
  the helper is still compiled as a method with a `Requires` of its own, and in the specs assembly
  the prover would try to prove it.
- **Classes and invariants** work with F# primary and explicit constructors.
  In [Account.fs](../tests/fsharp/Account.fs), `type Account(limit: int)` starts with
  `do Contract.Requires(limit >= 0)`. The prover runs the compiler's direct argument
  copies into fields of the new object once on entry. Postconditions see any changes
  the body made. Put computed field initializers after the contract block. Inside `Contract.Ensures(...)` write `((a = b))`: F# reads `f(a = b)` as a named
  argument `a`.
- **Records with an invariant** use a private representation and a checked creator
  ([`tests/fsharp/Records.fs`](../tests/fsharp/Records.fs)):

  ```fsharp
  type Range =
      private { lo: int; hi: int }
      [<ContractInvariantMethod>]
      member private r.ObjectInvariant() = Contract.Invariant(r.lo <= r.hi)
      static member Create(lo: int, hi: int) =
          Contract.Requires(lo <= hi)
          { lo = lo; hi = hi }
  ```

  A record F# code returns through a contract is taken as not null, the same rule as F# inputs, so
  `Create` needs no `Ensures` for that. The method is checked for it: one that returns
  `Unchecked.defaultof<Range>` is reported. A public record (`{ Lo: int; Hi: int }`) can't keep an invariant:
  anyone can write `{ Lo = 1; Hi = 0 }`.
- **Unions work.** Each case is a class of a closed hierarchy, so a `match` is proved case by case,
  with the case's fields as inputs:

  ```fsharp
  type Shape =
      | Square of side: int
      | Rect of w: int * h: int

  let area s = match s with Square a -> a * a | Rect (w, h) -> w * h

  [<ProveFails("returns false")>]          // a big Rect overflows w * h
  let anyAreaNonNegative (s: Shape) =
      match s with
      | Square a -> Prove.Assume(a >= 0 && a <= 46340)
      | Rect (w, h) -> Prove.Assume(w >= 0 && h >= 0)
      area s >= 0
  ```

  A union can have an invariant (`[<ContractInvariantMethod>]`, matching on `this`) when its cases
  are private (`type Temp = private | ...`): a case is checked where it is made (`Kelvin k`), and an
  input or `this` comes with it, as one of the cases
  ([`tests/fsharp/Unions.fs`](../tests/fsharp/Unions.fs)). With public cases any code, proved or not,
  can make `Kelvin -5`: each `NewX` is reported as breaking the invariant, and nothing takes it on
  trust ([`tests/broken-fsharp/Records.fs`](../tests/broken-fsharp/Records.fs)). A field-less case
  that breaks it makes every spec that reaches the union skipped. A lambda, closure or method made into
  a function that makes a case is proved on its own, as any code may call it; a function made of
  `NewX` itself (`let make : int -> Temp = Kelvin`) is reported. C#'s lambdas and local functions
  that capture values, and iterators and async methods, are reported skipped when they make such an
  object: alone their bodies would take what the method knew as anything, so call a factory with a
  contract from them. A static constructor that makes one is proved, as is any virtual method
  (explicit interface implementations too). (F# often compiles a closure that captures into one method
  taking the captured values first, which is then proved as any method.) A `[<Struct>]` union's invariant is neither checked nor
  taken on trust: `default` makes a case no code checked. An assembly the cases' assembly names in `[InternalsVisibleTo]` can make cases too, and
  only the specs assembly's code is proved: with any such friend, the invariant is never taken on trust.

  Objects made without a constructor (`RuntimeHelpers.GetUninitializedObject`, serializers that
  set readonly fields by reflection), and objects seen before their constructor finished (one that
  passes `this` out before it sets a readonly field), are outside what is checked: an invariant, a
  readonly field's value and a singleton case all assume every object came from a `new` that
  returned. For that, a private method that runs on a finished object (a lambda's body on the
  type, a method made into a function, an explicit interface implementation) takes `this`'s
  invariant on trust only when `this` doesn't leave the type's constructors: they don't store it
  (in any field, a static, an array or a local), pass it to any method or capture it in a delegate,
  call a virtual method or another assembly's code on it, or return it from a helper they call.

The F# compiler honours `[Conditional]` as C# does, so a contract compiles to the same IL in both
languages and the prover reads them the same way.

## Checking purity

Use `System.Diagnostics.Contracts.PureAttribute` to check that a method leaves pre-existing
state alone. Define `CONTRACTS_FULL` when compiling for the CLI so the compiler emits the
attribute.

```csharp
using System.Diagnostics.Contracts;

sealed class Counter
{
    int count;

    [Pure] public int Read() => count;
    [Pure] public int ReadAndAdvance() => ++count;
}
```

`Read` passes. `ReadAndAdvance` fails at the increment. A write counts even if the method
later restores the value. A method may initialize a new object or array. A constructor may
initialize its receiver, and a static constructor may initialize its own type's static fields.
Add `[NoAlloc]` separately if allocations are also forbidden.

```fsharp
open System.Diagnostics.Contracts

[<Pure>]
let singleton (n: int) =
    let a = Array.zeroCreate<int> 1
    a.[0] <- n
    a
```

The prover checks the marked method on its own, including when it returns `false` or has no
other contracts. A mark on a class covers its declared methods. Marks on properties and
events cover their accessors. The check follows inline helpers and reports writes to inputs,
fields, and supported collections, as well as recognized console output. It checks for
side effects within the [supported model](support.md). Reading mutable data is allowed,
so repeated calls may return different results.

At a call with a separate contract, the prover can infer that the implementation writes
nothing or use a purity promise that it also checks. If the callee's proof fails or is
skipped, callers depending on it cannot pass. If the call may write and the contract leaves
its effects uncertain, the purity check is skipped. A `Prove.Modifies` range grants permission
to write but does not establish that a write occurs. A verified range that is empty or
confined to a fresh array is compatible with purity.

### F# purity by convention

Run `dotnet prove MyLibrary.dll --fsharp-purity` to check ordinary F# functions and methods
without adding attributes. The option is off by default and applies to the assembly being
checked. The signature selects which implementations to verify. It never establishes purity
by itself.

| F# signature | Checked by convention |
| --- | --- |
| `int -> int` or `Counter -> bool` | Yes |
| Record instance query `meter.Current()` or computed property `meter.Doubled` | Yes |
| Module function `unit -> int` or `int -> unit -> int` | No |
| `int -> unit` | No |
| `int -> Task<int>`, `int -> ValueTask` or `int -> Async<int>` | No |

A record instance counts as an input, even when the record has mutable fields.
The checker includes handwritten instance queries and computed getters. It skips
compiler-generated members, other parameterless methods, compiled `unit` parameters
and `unit`, `Task`, `ValueTask` or `Async` results, including generic forms.

For an intentional side effect, use `[<Impure>]` from [Prove.fs](../annotations/Prove.fs)
on the function, method or property.

```fsharp
type Meter =
    { mutable Value: int }

    member m.Current() = m.Value

    [<Impure>]
    member m.Take() =
        let value = m.Value
        m.Value <- 0
        value
```

With `--fsharp-purity`, `Current` is checked and `Take` opts out. A pure caller that
invokes `Take` still has to account for its write. Explicit `[<Pure>]` on the method,
property or type takes precedence over `[<Impure>]`. Other contracts and proof
attributes still apply.

## Checking allocations

Both the CLI and the [VS Code extension](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove)
support allocation checks. The attribute is included in [Prove.cs](../annotations/Prove.cs)
and [Prove.fs](../annotations/Prove.fs).

Mark a method or constructor with `[NoAlloc]` in C# or `[<NoAlloc>]` in F#. The prover checks it
even without a contract or a `[Prove]` attribute. A Boolean method may return false. Add
`[Prove]` to require a true result as well.

```csharp
[NoAlloc]
static int ScratchSize(int n)
{
    Contract.Requires(n >= 0 && n <= 8);
    return n <= 8 ? 8 : new byte[n].Length;
}
```

The precondition rules out the allocation. The same applies to an initial `Prove.Assume` or
`Contract.Assume`. A later assumption cannot excuse an earlier allocation in the body.
Remove the upper bound and the prover reports an
input that reaches `new byte[n]`. An allocation in an inline helper is reported at the helper's
source line. A call proved through a contract needs a `[NoAlloc]` promise on the callee too,
and the prover checks that promise even with `--only`.

The check covers array and class creation, boxing a value, and known native allocators such as
`NativeMemory.Alloc`, `Marshal.AllocHGlobal` and native imports of `malloc`. Constructing a struct checks its
constructor. The prover conservatively counts operations that may allocate, including string
concatenation and collection growth. It checks the IL it models, excluding runtime overhead,
JIT optimizations and one-time type initialization. Unsupported code can still cause a skip.

## Checking arena lifetimes

In ZeroCSharp, disposing `arena.OpenObjectScope()` reclaims the objects created
inside the block. An ordinary string reference can still point at that storage.
Mark the entry point with the experimental `[NoEscape]` attribute
from [Prove.cs](../annotations/Prove.cs). In F#, use `[<NoEscape>]` from
[Prove.fs](../annotations/Prove.fs) with a [direct use binding](../tests/no-escape-fsharp/Rows.fs).
The method can allocate within the supported model. A separate `[NoAlloc]` check forbids allocations.

```csharp
[NoEscape]
static int Count(Arena arena, DbDataReader reader)
{
    int total = 0;
    while (reader.Read())
    {
        unsafe
        {
            using (arena.OpenObjectScope())
            {
                string name = reader.GetString(0);
                Console.WriteLine(name);
                total += name.Length;
            }
        }
    }
    return total;
}
```

The caller owns the arena and reader. The integer can cross the scope boundary.
Returning `name`, saving it to a field or array, or using it in the next iteration
can leave a dangling reference. To keep a string, copy it through the active scope
while the row is live.

```csharp
[NoEscape]
static string KeepCopy(Arena arena, DbDataReader reader)
{
    unsafe
    {
        using var scope = arena.OpenObjectScope();
        return scope.CopyOut(reader.GetString(0));
    }
}
```

The copy belongs to the previous allocator and follows **its** lifetime. That
allocator must outlive the row and allocate outside the storage being rewound.

### Following helper calls

Mark the entry point once. The checker follows helper bodies automatically,
including helpers in other assemblies. A helper can give its caller the row
string while the row is still live.

```csharp
static string Name(DbDataReader reader) => reader.GetString(0);
static int Measure(string text) => text.Length;

[NoEscape]
static int MeasureRow(Arena arena, DbDataReader reader)
{
    unsafe
    {
        using (arena.OpenObjectScope())
            return Measure(Name(reader));
    }
}
```

Here `Name` allocates in the caller's active scope. `Measure` consumes the
string and returns a number. A helper that stores the string in a static field
instead would fail at the store. The diagnostic names the helper and its
callers. With `--report msbuild` and the helper's PDB, it points to the write
in the helper's source file.

The checker tracks the receiver, each argument and the active allocator separately.
A helper called inside a row scope can publish a new row object even if it takes
no arguments. A helper called outside the scope can open its own scope. It must
copy out any string it creates there before returning it. Opening another scope
while one is active is unsupported.

For recursive calls, the checker revisits callers as more return lifetimes become
known. A result covers normal returns only. It does not establish termination.
A helper with no known normal return or more than 256 lifetime combinations
leaves the method unverified.

Use the implementation assembly for each dependency. The CLI searches neighboring
assemblies by default. Pass `--ref path/to/Library.dll` if needed. See the
[F# examples calling C# helpers](../tests/no-escape-fsharp/Rows.fs).

### What a lifetime result covers

The checker follows compiled IL through branches and loops until the set of
possible lifetimes stops changing. It tracks the evaluation stack, arguments
and locals. Each disposal expires the current row's references, even when
the next iteration opens a scope at the same instruction. It checks the
compiler's `finally` for a matching disposal. It supports consecutive scopes.

- **Proved** means no modeled row reference escapes or is read after disposal
  on any analyzed path. This check covers normal execution. It says nothing
  about exceptions escaping a scope, native memory usage or arithmetic overflow.
- **Possible arena escape** or **possible use after object scope disposal**
  fails the check. This analysis considers both sides of branches, even when a
  path is infeasible. It rejects all field and array stores of row references,
  including stores into another row object. There is no solver witness.
- **Skipped** also fails the check. Examples include missing helper bodies,
  calls with unresolved virtual dispatch, generic and by-reference helpers,
  custom constructors, manual disposal, nested scopes, other exception handlers,
  closures and async state machines. Combining attributes still requires each
  check to pass. The ordinary contract checker can skip a method containing
  `try/finally`.

The model assumes valid IL and the ZeroCSharp implementations of the named APIs.
It trusts `OpenObjectScope`, `Dispose`, `CopyOut(string)`, reader `Read()` outside
the scope, `GetString(int)`, string length, two-string concatenation and synchronous
`Console.WriteLine(string)`. It assumes these specific APIs, including reader
overrides, do not retain row references or publish internal allocations.
It does not inspect their implementations, type initializers or native code.
Do not apply the result to a custom reader or a redirected console that can retain the string. The checker also tracks arrays,
boxing, `new object()` and `new string(char, int)`. Keep the `unsafe` block and
review the runtime assumptions.

Try the [C# fixtures](../tests/no-escape/Rows.cs) with a build of this branch.
The fixture declares the arena signatures so it needs no database or ZeroCSharp
installation. The second check intentionally fails.

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only Count
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only ReturnRow
```

## Object invariants

An ordinary class with state works the same way. `[ContractInvariantMethod]` with `Contract.Invariant`
(as in Code Contracts) states what holds of every object between calls:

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
        Prove.Assume(acc != null && amount > 0);
        acc.TryWithdraw(amount);
        return acc.Balance >= 0 && acc.Balance <= acc.Limit;
    }
}
```

What the prover does with an invariant:

- **The constructor must establish it.** A method that isn't private and changes the object assumes
  it on entry and must leave it true on every return. A method that forgets the limit fails with
  `breaks the invariant of Account ... this = { Balance = 519, Limit = 262144 }`.
- **Calls:** a call to such a method must find the invariant true. A method of the class that broke it
  for a while and then calls `Deposit` fails with `breaks the invariant of Account before calling
  Account::Deposit`. After the call the caller may rely on the invariant again.
- **Inputs:** an argument of the class comes with its invariant, so a spec about "any account" needs
  no `Assume` about its fields. So does `this` of a method that isn't private. A private method may
  run while the invariant is broken, so its `this` doesn't.
- **Arguments.** A call that uses a contract must establish each object argument's invariant.
  A method that can write memory must preserve it on every normal return, even if the method
  returns `void` or reassigns the parameter. The prover also checks externally callable methods
  without a contract for this, while still reading their bodies at calls.
- **Fields and results.** A contract can rely on the entry invariant of an object held in a direct
  field of the receiver or a reference argument. The caller must establish it before the call.
  Reading the field again after a write through an alias does not restore the invariant.
  A contracted method must establish the declared result type's invariant on return.
  If a call may change arbitrary memory, a field first read afterward can require an explicit
  guarantee from that call. The prover also makes no such assumption for deeper field chains.

Two things change once a class has an invariant:

- **Callers see only contracts.** Each method that isn't private and changes the object is proved on
  its own, and its callers no longer read its code. They learn only its `Ensures` and the invariant.
  A method without an `Ensures` tells its callers nothing about what it changed, so specs that
  passed before you added an invariant can start failing. Give such methods an `Ensures` that says
  what they change. Methods that change nothing, such as getters, are still read as before.
- **Only the class changes its fields.** The prover assumes, as Code Contracts did, that no other code
  writes the fields. Use private setters or private fields. An inline helper can still work on a
  half-updated `this` before its caller restores the invariant.

A callback can change an object long after its creator returns. The prover checks
the receiver on return from a method used as a delegate or a lambda that captures
only `this`. It also checks C# and F# closures that capture one object with an
invariant and simple integral values. An ordinary captured reference may be null,
even though the closure itself is always present. If a callback may write through a captured holder or array, has more
complex captures, or uses an iterator or async state machine, the prover reports the
unsupported writer as skipped. Proofs that rely on the affected invariant stay
unproved, including when selected with `--only`.

An invariant isn't inherited from a base class yet.

**Records.** An immutable type changes only when it is made, so its invariant is a rule about who can
make one. A private constructor (or any non-public one of a sealed class) that states no contract of
its own is checked where `new` calls it, so a factory with a `Requires` is what establishes the
invariant. A public method with no contract that makes such an object (directly, by an F# union's
`NewX`, or through a contract-less method of its assembly) is proved too, as code outside may call it.
A constructor that may be a derived class's base, or a struct's, is proved on its own. The copy behind C#'s `with` and F#'s `{ r with ... }`
is checked the same way. An object a contracted method returns must hold its invariant (checked in
that method's proof), and callers rely on it. The members the compiler writes for records and unions
(`Equals`, `GetHashCode`, `ToString`, `CompareTo`, `<Clone>$`, ...) are left alone. Setters stay checked, because `init` and `with` can break an invariant:

```csharp
#nullable enable   // `Interval`, not `Interval?`: see Nullable annotations below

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

A positional record (`record Range(int Lo, int Hi)`) can't keep one: its constructor is public and
its properties are `init`, so the prover reports `.ctor` and `set_Lo`. F# unions' invariants are
in the [F# compiler and type rules](#f-compiler-and-type-rules).

## Nullable annotations

With `<Nullable>enable</Nullable>` (or `#nullable enable`), a type without `?` is a promise the
prover keeps both ways. With it, `Create` above needs no `Contract.Ensures(Contract.Result<Interval>() != null)`,
and a spec needs no `Prove.Assume(x is not null)`:

- a parameter typed `Interval` is taken as non-null, and so is a contracted call's `Interval` result;
- a call that may pass null to such a parameter fails (`passes null to ...`), and so does a contracted
  method that may return null from it (`returns null, but its return type ... says it can't`), `null!`
  included;
- an `Interval?` stays nullable: using it without a check fails (`calls get_Lo of null`);
- a non-null object, string or array field in a class must be initialized on every
  normal constructor return. A constructor that omits an assignment is checked
  even without a contract. An object initializer runs after the constructor,
  so initialize these fields inside the constructor or at their declaration.
  Before passing `this` to a contracted method, the constructor must establish
  the non-null fields that method may rely on. The prover also checks individual
  stores for null.

When you select a proof with `--only`, the prover includes the constructors it
relies on in the same assembly. Code outside the proof can still violate an
annotation, for example by storing `null!` in an unchecked method or sharing
`this` before construction finishes.

Oblivious code (no annotations, `#nullable disable`) is handled as before: anything may be null.
F# writes the same annotations for `T | null` when `<Nullable>enable</Nullable>` is on. See
[`tests/csharp/Nullable.cs`](../tests/csharp/Nullable.cs).
