# DotNetProve

`dotnet prove` asks the [Z3](https://github.com/Z3Prover/z3) theorem prover whether a property of your
C# or F# code holds for **every** input, not a sample of them. When it doesn't, it names an input that
breaks it.

```text
ok   DiscountNeverExceedsTotal (nint 64): proved (with the contracts of Pricing::Discount)
ok   NegativeTotal (nint 64): fails, as it must: breaks the Requires of Pricing::Discount
     at Pricing::NegativeTotal IL_0007 when total = -2147483648 (0x80000000)
```

## Why

Unit tests and property tests try some inputs. Overflow guards, bit tricks and off-by-one bounds fail on
one input in billions, and a business rule like "a discount never exceeds the total" has to hold for
all of them. A prover checks every one.

The second reason is **contracts that move along calls**. A method states what it needs
(`Contract.Requires`) and what it promises (`Contract.Ensures`). Each method is proved on its own, and
each call is checked against what the callee needs. So "the index must be 3..5" travels up the call
chain to the code that reads the input, the way the old Code Contracts static checker worked.

## How it works

It reads the compiled IL (so C# and F# alike), runs your spec on symbolic inputs, inlines the methods
it calls (yours and the runtime's `System.Private.CoreLib`), and turns each path into formulas for Z3.
Bit vectors model integer overflow, `MinValue / -1` and shifts. Floating-point and decimal operations
use their own rounding rules.

## Use

Needs the .NET 10 SDK or newer.

```sh
dotnet tool install -g DotNetProve      # once it is on nuget.org (first release)
dotnet prove path/to/bin/Release/net10.0/MySpecs.dll
```

The package for each platform (macOS arm64/x64, Linux x64/arm64, Windows x64/arm64) ships its own z3,
taken from the `z3-solver` wheels on PyPI. Linux needs glibc 2.27 (x64) or 2.38 (arm64). On other
platforms the tool uses a `z3` on PATH (`pip install z3-solver`, `brew install z3`, `apt install z3`).
`--z3` or `Z3=` picks another one. z3 is MIT-licensed; its licence is in the package as
`z3/z3-LICENSE.txt`, and the Windows packages carry the Visual C++ runtime DLLs z3.exe needs.

From source:

```sh
scripts/fetch-z3.sh                     # z3 for every platform, into z3/<rid>/
dotnet pack src/DotNetProve -c Release -o packages
dotnet tool install -g --add-source packages DotNetProve
```

or `dotnet run -c Release --project src/DotNetProve -- MySpecs.dll` with z3 on PATH.

### Example: a small bank

[`examples/bank/Bank.fs`](examples/bank/Bank.fs) is about 140 lines of ordinary F#: accounts with a
balance cap, a daily withdrawal limit and a freeze (the class invariant ties them together), a
`transfer` that charges a fee to a third account, and a command union. All of it proves in under a
second. Its report (counterexample cut short):

```text
ok   transfer (nint 64): proved (with the contracts of Bank/Account::Deposit, Bank/Account::Withdraw)
ok   otherAccountsUntouched (nint 64): proved (with the contracts of Bank::transfer)
ok   frozenStays (nint 64): proved (with the contracts of Bank::transfer, Bank/Account::Freeze)
ok   enoughMeansDone (nint 64): fails, as it must: returns false at Bank::enoughMeansDone when x = 8388610 (0x800002), a = { balance = 8388610, ... }, ...
```

`transfer`'s contract says where every cent goes; `enoughMeansDone` is a wrong belief about it
("if `a` can afford `x`, the transfer goes through"), and the counterexample is an `a` holding exactly
`x`, which the fee on top makes too little. `tests/run.sh` proves the example on every change.

### Proving quicksort in C#

[QuickSort.cs](examples/quicksort/QuickSort.cs) sorts a non-null `byte[]` of any length in place.
Its public method has two postconditions:

```csharp
Prove.EnsuresPermutation(a);
Contract.Ensures(Contract.ForAll(0, a.Length, i => i == 0 || a[i - 1] <= a[i]));
```

The first says that each byte occurs exactly as often as it did on entry. The second says the
result is in ascending order. Changing `[1, 1, 2]` into `[1, 2, 2]` would satisfy the second
and fail the first, as [LostDuplicate](tests/csharp/ForAll.cs) demonstrates.

`Partition` places the original pivot between the two ranges. Each recursive sort carries
lower and upper bounds so it can prove that its elements stay on the correct side of the pivot.
Both methods declare `Prove.Modifies(a, lo, hi)`. This lets each recursive call rely on the
pivot and the other partition staying untouched when they lie outside the call's range.
Each recursive call decreases the range length. This proves termination in the model. Deep
recursion can still exhaust the runtime stack, especially with an already sorted array and a
first-element pivot.

```sh
dotnet build examples/quicksort -c Release
dotnet prove examples/quicksort/bin/Release/net10.0/QuickSort.dll
```

### Write a spec

A spec is a static method marked `[Prove]` that returns `bool`; it must be true for every input.
`Prove.Assume(c)` limits the inputs, and `[ProveFails]` marks a spec that must fail, which checks the
checker. `[ProveFails("skipped: ...")]` marks one the checker can't decide: it must be skipped for
that reason, never proved. Every method in the specs assembly that has a contract is proved too.

Contracts are `System.Diagnostics.Contracts`. `Contract.Requires`/`Ensures` are
`[Conditional("CONTRACTS_FULL")]`, so define that symbol in the project you prove; builds without it
contain no trace of them:

```xml
<DefineConstants>$(DefineConstants);CONTRACTS_FULL</DefineConstants>
```

#### C#

Copy [`annotations/Prove.cs`](annotations/Prove.cs) into the project.

```csharp
public enum Tier { Basic, Silver, Gold }
public sealed record Order(int Total, Tier Tier);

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
```

`o != null` on a record is a null test when the record is sealed (or internal, a closed hierarchy),
has no static constructor, and its equality is the generated one along its whole base chain; with an
`Equals` of its own, `!=` runs that. A member marked `[CompilerGenerated]` is taken
as the compiler's.

#### Classes and object invariants (C#)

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

Two things change once a class has an invariant:

- **Callers see only contracts.** Each method that isn't private and changes the object is proved on
  its own, and its callers no longer read its code. They learn only its `Ensures` and the invariant.
  A method without an `Ensures` tells its callers nothing about what it changed, so specs that
  passed before you added an invariant can start failing. Give such methods an `Ensures` that says
  what they change. Methods that change nothing, such as getters, are still read as before.
- **Only the class changes its fields.** The prover assumes, as Code Contracts did, that no other code
  writes the fields. Use private setters or private fields. A private method that passes a
  half-updated `this` to other code isn't caught.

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
under F# below.

#### Recursion is induction (C# and F#)

A call to a method with a contract takes its `Ensures` and doesn't run its body, and that holds when
the method calls itself too. So proving a recursive method is a proof by induction: the path
that doesn't recurse is the base case, and at the recursive call the method's own `Ensures` is the
hypothesis. Induction is sound only if the recursion ends, so a method that calls itself says how
with `Prove.Decreases(measure)` in its contract block: at each call to itself the measure must be
smaller, and not below 0.

```csharp
public static int Sum(int n)
{
    Prove.Decreases(n);
    Contract.Requires(n >= 0 && n <= 1000);
    Contract.Ensures(Contract.Result<int>() == n * (n + 1) / 2);
    return n == 0 ? 0 : n + Sum(n - 1);      // proved for every n, no unrolling
}
```

Without it the prover reports `calls itself, with no Prove.Decreases to show the recursion ends`: a
method that calls itself forever would otherwise "prove" any `Ensures` (`Forever` in
[`tests/csharp/Recursion.cs`](tests/csharp/Recursion.cs) returns 42 by induction). Not yet checked:
mutual recursion (A calls B calls A, each with a contract), orders other than one number (a
measure of two arguments is their sum, not a lexicographic pair), and F# tail calls: F# turns a
call to itself in tail position into a jump back to the start, which the prover refuses (`a branch
from the body back into the contract block`). Write the call so it isn't the last thing done
(`1 + f (n - 1)`), or put the recursion in C#.

#### Quantified contracts: `Contract.ForAll`, `Contract.Exists` (C# and F#)

`Contract.ForAll(lo, hi, i => p(i))` says p holds for every index from lo up to hi; `Exists`, for
one. In a contract they are proved and used like any condition, for every length, with no loop
unrolled:

```csharp
public static bool Sorted(int[] a, int from)
{
    Contract.Requires(a != null && from >= 0 && from <= a.Length);
    Prove.Decreases((long)a.Length - from);
    Contract.Ensures(Contract.Result<bool>()
        == Contract.ForAll(from, a.Length, i => i == a.Length - 1 || a[i] <= a[i + 1]));
    if (from >= a.Length - 1) return true;
    return a[from] <= a[from + 1] && Sorted(a, from + 1);
}
```

`Sorted` is proved for arrays of any length: by induction (`Prove.Decreases`), with its own
`Ensures` at the recursive call. Nested ones state sortedness (`ForAll(0, n, i => ForAll(i, n, j =>
a[i] <= a[j]))`), and `Contract.Result<T>()` may be used inside the lambda. More in
[`tests/csharp/ForAll.cs`](tests/csharp/ForAll.cs) and [`tests/fsharp/ForAll.fs`](tests/fsharp/ForAll.fs).

In an `Ensures`, use `Contract.OldValue(a[i])` inside `ForAll` or `Exists` to read the element
as it was on entry to this call. For example, clearing a suffix can leave the prefix untouched:

```csharp
public static void ClearFramed(int[] a, int from)
{
    Contract.Requires(a != null && from >= 0 && from <= a.Length);
    Prove.Decreases((long)a.Length - from);
    Contract.Ensures(Contract.ForAll(0, from, i => a[i] == Contract.OldValue(a[i])));
    Contract.Ensures(Contract.ForAll(from, a.Length, i => a[i] == 0));
    if (from == a.Length) return;
    a[from] = 0;
    ClearFramed(a, from + 1);
}
```

The recursive call starts **after** the write. Its first postcondition preserves the zero
at `from`, so the caller can prove the entire suffix is zero. Without that postcondition,
the recursive call could change the element again.

The index can be an expression, as in `Contract.OldValue(a[hi - 1 - (i - lo)])` in the
[reversal proof](tests/csharp/ForAll.cs). Keep the operand to array reads, arguments,
captured values and simple arithmetic. Calls, predicate locals and branches inside the
operand are skipped as unsupported. A guard outside it, such as
`i == k || a[i] == Contract.OldValue(a[i])`, works.

How: the lambda's body is run once on a fresh index, and the result is a quantifier over it. Z3 is
asked first with each quantifier replaced by a Boolean that is held only by its instances at the
indices in play (every bound, and each quantifier's witness): a weaker question, so its "no
counterexample" holds for the real one, and the fast bit-vector solver settles it. What that
can't settle is asked again with the real quantifiers; "unknown" fails the proof, it is never
taken as proved.

As in .NET, a range given backwards (`ForAll(1, 0, ...)`) throws, and is reported. Limits: the
lambda must capture something (one that captures nothing is cached in a static field, which the
prover refuses); it must not write memory; it captures arrays and values (not spans, which C#
can't capture: copy the span's facts into a `Requires` over an array, or use `Prove.UpTo`); the
index is an `int`. `ForAll<T>(IEnumerable<T>, ...)` isn't read.

#### Checking array elements with LINQ and F#

For a numeric array of any length, C# `All` and `Any` and F# `Array.forall` and
`Array.exists` can express a rule directly on the elements. For example, an
order passes a per-line credit check exactly when no line exceeds the limit.

```csharp
[Prove]
static bool WithinLimit(int[] amounts, int limit, int i)
{
    Prove.Assume(amounts != null && i >= 0 && i < amounts.Length);
    return !amounts.All(x => x <= limit) || amounts[i] <= limit;
}
```

```fsharp
[<Prove>]
let withinLimit (amounts: int[]) (limit: int) (i: int) =
    Prove.Assume(i >= 0 && i < amounts.Length)
    not (Array.forall (fun x -> x <= limit) amounts) || amounts.[i] <= limit
```

Here `i` is any valid line index. The prover checks that a successful validation
guarantees the limit for that line. The [C#](tests/csharp/ArrayPredicates.cs) and
[F#](tests/fsharp/ArrayPredicates.fs) tests also use decimal amounts.

On an empty array, `All` and `Array.forall` return true, while `Any` and
`Array.exists` return false. LINQ's parameterless `Any()` checks for a nonempty
array. A predicate can capture a limit or other values. It must be read-only.
Put assumptions and `Prove.UpTo` bounds outside the predicate.
The prover checks for exceptions only up to and including the first element
that decides the result.

Use a numeric array and a lambda defined at the call site. General enumerable
sources and LINQ pipelines are unsupported. F# may compile these calls into
loops. The prover recognizes the standard optimized loops with simple predicates.
Other loop shapes use the usual bounded execution. The restriction on reading
array elements in object invariants still applies, since aliases can change them.

#### Loop invariants and termination (C# and F#)

Put one or more `Prove.Invariant` calls followed by `Prove.Decreases` first in a
`while` or `for` body in C# or F#. This loop clears every element for any
array length. The prover uses induction to check it.

```csharp
public static void ClearLoop(int[] a)
{
    Contract.Requires(a != null);
    Contract.Ensures(Contract.ForAll(0, a.Length, k => a[k] == 0));
    for (int i = 0; i < a.Length; i++)
    {
        Prove.Invariant(0 <= i && i <= a.Length);
        Prove.Invariant(Contract.ForAll(0, i, k => a[k] == 0));
        Prove.Decreases((long)a.Length - i);
        a[i] = 0;
    }
}
```

Here the invariants describe the state **before the condition is tested**, even for an
empty array. The first one includes `i == a.Length` because that is how the loop
exits. The second says the prefix already visited is zero.

F# also supports inclusive integer ranges with `to` and `downto`. This example
counts the iterations, including the case where `n` is zero.

```fsharp
[<Prove>]
let countDown (n: int) =
    Prove.Assume(n >= 0)
    let mutable total = 0
    for i = n downto 1 do
        Prove.Invariant(1 <= i && i <= n && total = n - i)
        Prove.Decreases(int64 i)
        total <- total + 1
    total = n
```

When F# emits a separate empty-range check and a final equality test, the
invariants apply at each body entry. An empty range skips the body. The last
iteration can exit even if the index wraps at an integer limit. Optimized
ranges such as `for i in 0 .. a.Length - 1 do` can instead use the same
pre-test form as the C# example, so include the exit index in the invariant.

The prover checks the invariants on entry, then considers an arbitrary loop
head satisfying them. When the condition holds, the signed 64-bit measure
must be nonnegative. Every path back to the test, including `continue`, must
preserve the invariants and strictly decrease the measure. A false condition,
`break` or `return` carries its own facts to the code that follows.

Assigned scalar locals and arguments up to 64 bits get fresh values. If the method can
write memory, the prover forgets writable memory at the loop head. You can limit
this with `Prove.Modifies`. State facts about the writable part as invariants. A failure marked
`under invariant` can describe an unreachable state allowed by a weak invariant.
When a report says `memory (under invariant)`, the array or object contents
shown are the original inputs. The loop may see different contents allowed
by its invariants. Compare `WeakInvariant` and `Lockstep` in [C#](tests/csharp/Loops.cs). The
[F# tests](tests/fsharp/Loops.fs) include the same array proof with a mutable index.

Use Release builds. The prover recognizes the tests described above in
sequential and nested loops. It skips switches in the same method and
assignments to captured variables. Keep conditions and annotations read-only.
The arguments to `Prove` markers can still be evaluated at runtime.

#### Nested loops (C# and F#)

Give each loop its own invariant and decreasing measure. This example counts
every cell in a rectangle for any nonnegative pair of `int` dimensions,
including zero rows or columns. The 64-bit counters can hold the product.

```csharp
public static long CountCells(int rows, int cols)
{
    Contract.Requires(rows >= 0 && cols >= 0);
    Contract.Ensures(Contract.Result<long>() == (long)rows * cols);
    long count = 0;
    for (long i = 0; i != rows; i++)
    {
        Prove.Invariant(0 <= i && i <= rows);
        Prove.Invariant(count == i * cols);
        Prove.Decreases(rows - i);
        for (long j = 0; j != cols; j++)
        {
            Prove.Invariant(0 <= j && j <= cols);
            Prove.Invariant(count == i * cols + j);
            Prove.Decreases(cols - j);
            count++;
        }
    }
    return count;
}
```

The outer invariant counts completed rows. The inner invariant adds the
columns already visited in the current row. When the inner loop exits,
`j == cols`, so incrementing `i` restores the outer invariant. Each loop
proves termination separately.

The [F# version](tests/fsharp/NestedLoops.fs) uses a `while` loop for rows
and `downto` for columns. Its inner invariant counts `cols - j` visited
columns. Both [C#](tests/csharp/NestedLoops.cs) and F# also prove a nested
array update with `Contract.ForAll` at both levels.

An outer loop must account for variables assigned by its inner loops. A
write must satisfy every enclosing `Prove.Modifies` declaration. An inner
`break` resumes the enclosing body, and a `return` leaves the method.
Annotate every loop inside an annotated loop. An unannotated inner back
edge causes the proof to be skipped. Fully unannotated loops retain their
existing unrolling limit.

#### Array frame conditions (C# and F#)

`Prove.Modifies(a, lo, hi)` permits writes to the elements of `a` from `lo`
through `hi - 1`. The verifier checks that the array exists on entry and that
`0 <= lo <= hi <= a.Length`. Equal bounds permit no writes. Define
`CONTRACTS_FULL` so the compiler includes the declaration.

Put it after the method's preconditions. Here a caller knows that clearing a
segment leaves every element outside it untouched. The postcondition tells
the caller what happens inside.

```csharp
public static void ClearSegment(int[] a, int lo, int hi)
{
    Contract.Requires(a != null && 0 <= lo && lo <= hi && hi <= a.Length);
    Prove.Modifies(a, lo, hi);
    Contract.Ensures(Contract.ForAll(lo, hi, k => a[k] == 0));
    for (int i = lo; i < hi; i++)
    {
        Prove.Invariant(lo <= i && i <= hi);
        Prove.Invariant(Contract.ForAll(lo, i, k => a[k] == 0));
        Prove.Decreases((long)hi - i);
        a[i] = 0;
    }
}
```

For a single loop, put the declaration between `Prove.Invariant` and
`Prove.Decreases`. Here the loop frame is enough to prove the first element
is unchanged for every nonempty array.

```fsharp
[<Prove>]
let loopOnly (a: int[]) =
    Prove.Assume(not (isNull (a : _ array | null)) && a.Length > 0)
    let old = a.[0]
    for i = a.Length - 1 downto 1 do
        Prove.Invariant(1 <= i && i < a.Length)
        Prove.Modifies(a, 1, a.Length)
        Prove.Decreases(int64 i)
        a.[i] <- 0
    a.[0] = old
```

The frame is fixed on entry to the method or loop. Repeat the declaration to
permit several segments on one or more arrays. A loop must respect its own
frame, any enclosing loop frames and its method's frame. Writes through aliases count, even if the
code restores the original value. Local scalar updates and new allocations
are allowed.

A helper with a contract that may write memory needs its own frame inside a
framed method or loop. The verifier checks that the helper's permissions fit
the caller's and skips the proof if those permissions are missing. Helpers
without contracts are checked inline. See the [C#](tests/csharp/Modifies.cs)
and [F#](tests/fsharp/Modifies.fs) proofs and counterexamples.

#### Permutations of byte arrays (C# and F#)

`Prove.EnsuresPermutation(a)` is a postcondition on a whole, non-null `byte[]` present on
entry. Put it beside the other contracts. For a subrange, use
`Prove.Modifies(a, lo, hi)` to protect elements outside it, as in [QuickSort.cs](examples/quicksort/QuickSort.cs).

The prover chooses an arbitrary byte value and tracks its count through writes. A write
subtracts one if it replaces that value and adds one if it stores that value. The initial
count can be unknown because only the change matters. At a call the caller can rely on a
callee's permutation contract. Without it a call that may write the array can lose the
count information. Other element types are currently unsupported.

#### Nullable annotations

With `<Nullable>enable</Nullable>` (or `#nullable enable`), a type without `?` is a promise the
prover keeps both ways. With it, `Create` above needs no `Contract.Ensures(Contract.Result<Interval>() != null)`,
and a spec needs no `Prove.Assume(x is not null)`:

- a parameter typed `Interval` is taken as non-null, and so is a contracted call's `Interval` result;
- a call that may pass null to such a parameter fails (`passes null to ...`), and so does a contracted
  method that may return null from it (`returns null, but its return type ... says it can't`), `null!`
  included;
- an `Interval?` stays nullable: using it without a check fails (`calls get_Lo of null`);
- a field typed `Interval` (or `string`, in a class) is read as non-null (until a call writes its
  object and the prover no longer knows it: then it may be null), and a store of what may be null into it fails
  (`stores null in ...`) in the code the prover proves. It trusts the rest, as it trusts callers it
  doesn't prove to pass non-null arguments: code it never proves (a method with no contract that
  stores `null!`), a constructor that never sets the field (C# warns, CS8618), or one that hands
  `this` to another method before setting it.

Oblivious code (no annotations, `#nullable disable`) is handled as before: anything may be null.
F# writes the same annotations for `T | null` when `<Nullable>enable</Nullable>` is on. See
[`tests/csharp/Nullable.cs`](tests/csharp/Nullable.cs).

#### F#

Copy [`annotations/Prove.fs`](annotations/Prove.fs) into the project, first in the compile order.

```xml
<Compile Include="Prove.fs" />
<Compile Include="Specs.fs" />
```

```fsharp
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

What differs from C#:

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
- **Classes and invariants** work as in C#, with an explicit constructor for now
  ([`tests/fsharp/Account.fs`](tests/fsharp/Account.fs)). A primary constructor stores its arguments
  in fields before `do Contract.Requires`, and the prover doesn't yet allow writes inside a contract
  block (issue #9). Inside `Contract.Ensures(...)` write `((a = b))`: F# reads `f(a = b)` as a named
  argument `a`.
- **Records with an invariant** use a private representation and a checked creator
  ([`tests/fsharp/Records.fs`](tests/fsharp/Records.fs)):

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
  ([`tests/fsharp/Unions.fs`](tests/fsharp/Unions.fs)). With public cases any code, proved or not,
  can make `Kelvin -5`: each `NewX` is reported as breaking the invariant, and nothing takes it on
  trust ([`tests/broken-fsharp/Records.fs`](tests/broken-fsharp/Records.fs)). A field-less case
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

### Options

```text
dotnet prove <specs.dll> [--ref a.dll] [--corelib p.dll] [--no-neighbours] [-v] [--z3 path]
                         [--only name] [--widths 32,64] [--timeout s] [--replay] [--report msbuild]
```

Use `--replay` **only with trusted assemblies and dependencies**. It runs the compiled spec on
each supported counterexample in a fresh .NET process with your permissions. The process has
a five-second timeout and can have side effects. By default the prover only reads the IL.

```text
dotnet prove Specs.dll --only SignedZero --replay
FAIL SignedZero (nint 64): returns false at Specs::SignedZero when d = -0 [275 ms]
       replay #1 confirmed (returned false)
```

Replay numbers follow the problems listed for each method. A confirmation means .NET returned
`false` or threw the predicted exception type. Replay checks the outcome only, without checking
the exact throw site. A mismatch shows what happened instead. The proof verdict, exit code and
MSBuild errors stay the same. A timeout or a worker failure is reported as inconclusive.

Replay supports static `[Prove]` and `[ProveFails]` methods at the host's native integer width.
Inputs can include integers, enums, bools, chars, `Half`, `float`, `double`, `decimal`, nulls,
strings up to 16 UTF-16 code units and one-dimensional scalar arrays up to 16 bytes.
Longer inputs have only a prefix in the model. Replay skips those, unsupported signatures and
methods that need runtime contract rewriting. It also skips states introduced by loop induction,
since the input alone may never reach the state allowed by the invariant.

`--report msbuild` also prints each problem as a compiler error at its source line, read from the
portable PDB (beside the assembly or embedded), so an editor's error list and `dotnet build` output
show it:

```text
Failures.cs(16,9): error PROVE001: Add (nint 64): breaks the invariant of Counter (IL_000c) ...
Failures.cs(51,38): error PROVE001: CallsBadly (nint 64): breaks the Requires of D::Half ...
```

A broken invariant or `Ensures` points at its own line, a broken `Requires` at the call, a spec that
returns false or is skipped at the method. A missing z3 is `error PROVE002`; nothing to prove (no spec,
no contract: was `CONTRACTS_FULL` defined?) is `error PROVE003`.

By default it reads every assembly beside the specs that has IL, plus the `System.Private.CoreLib` of
the .NET version the specs target (the newest installed patch of it, a release before any preview: a `net8.0` library is
proved against 8.0.x's CoreLib). A .NET Standard library, or a version that isn't installed, gets the CoreLib
the tool runs on, with a note on stderr. A missing minor version rolls forward to the lowest higher
minor of the same major, as the host's default does; a `rollForward` setting isn't followed, so pass
`--corelib` for that. A
self-contained build's own `System.Private.CoreLib.dll` beside the specs is the one used. `-v` lists
the assemblies read. Exit code 0 if every spec holds, 1 if any fails or is skipped.

## What it covers

Integers, bools, chars, enums, spans and arrays of numbers, structs and classes (C# and F# records too)
whose fields hold those or other objects, C# and F# unions, null, contracts and object invariants,
closed class hierarchies (C# 15's `closed class` too), bounded loops and loops proved by induction.

Only the specs assembly's own code is proved. A type with an invariant (or an F# union with private
cases) defined in another assembly that is read is taken on trust: the factories and constructors there
that make its objects aren't checked. Put the types whose invariants matter in the specs assembly, or
prove their assembly on its own.

A `closed class` is taken as closed because C# 15 marks its constructors
`[CompilerFeatureRequired("ClosedClasses")]`, which C# 11 and later (and VB) refuse to call. A class derived from it by
an older compiler, or in IL, is outside what is checked.

Interfaces are never closed (an `IDynamicInterfaceCastable` or COM object may be cast to any), nor are
`Array`, `Enum`, `ValueType`, delegates, `[ComImport]` types and types read from a reference assembly
(their objects have classes not in the metadata read).

A C# `union` is a struct holding its case in an `object` field: a `switch` over it is proved case by
case, a struct case boxed. On a target framework without the union and `closed` support types, declare
them as [`tests/csharp/Union.Support.cs`](tests/csharp/Union.Support.cs) does and set
`<LangVersion>preview</LangVersion>`.

Arrays of numbers can be held in fields of classes and structs (C# and F#). A field read gives
one of the arrays it can hold: an array passed in, one met in another field, one the spec made and
stored, or one not seen before (any length and contents), or null as the field's type allows. Two
fields, or a field and an argument, may hold one array, and a write through one is seen through the
other. Two array arguments may be one array, even in a spec that only reads (`xs != ys` isn't proved)
unless the spec is marked `[SeparateInputs]`. F#'s `Array.zeroCreate` may reuse an empty array.
The prover skips reference comparisons and separation checks when this could matter.

Object invariants can use an array's length. Reading its elements in an invariant is unsupported
because another reference can change them without calling a method on the owner.

- A spec that only reads more than 4 arrays takes them as separate (every way they could be one is
  too many to run), and comparing two of them by reference is skipped.
- A call to a `[SeparateInputs]` method must not pass it one array twice (even an empty one), nor a
  span over an array next to an argument that may hold it.

- At most 4 arrays of each element type are met in fields; a spec that reaches more fails ("reaches
  more int[] arrays").
- A span argument may be over an array a field holds: with a span argument, a spec that writes memory
  and reads an array field is skipped unless it is marked `[SeparateInputs]`.
- A constructor replayed to learn a `readonly` field (see objects) that reads an array field gives no
  facts: those fields are then any value (false failures only).
- Arrays of strings, objects or structs aren't modelled.

Spans of numbers are modelled with their members as .NET defines them: the indexer, `Length`,
`Slice` and ranges, `Span<T>.Empty`, `new Span<T>(array[, start, length])`, `AsSpan` (of arrays and
strings), `Fill`, `Clear`, `CopyTo`/`TryCopyTo` (as memmove), `ToArray`, `Reverse`, `SequenceEqual`,
`StartsWith`, `IndexOf` and `Contains` (integers and chars), and `Array.Copy` of arrays of one element
type. Each throw .NET has (a range past the end, a destination too short, null) is reported.

- `SequenceEqual`/`StartsWith` compare element by element when a length is known and at most 64;
  otherwise equal spans are known to have equal lengths and unequal ones to differ somewhere.
- `IndexOf` of a span whose length isn't a known constant of at most 64 is -1 or an index holding the
  value: not that it is the first, nor that -1 means none holds it (false failures only).
- `ToArray` reports spans that may exceed `Array.MaxLength`. It can reuse an empty array.
  Reference comparisons and separation checks that depend on
  the identity of a possibly shared empty array are skipped.
- `stackalloc` isn't modelled (#2).

For `List<T>` (F# `ResizeArray`) with numeric elements up to 64 bits, the prover supports
empty and capacity constructors, collection initializers, `Count`, indexing, `Add`, `Insert`,
`RemoveAt`, `Clear` and `ToArray`. Two references can point to the same list. A write through
either reference changes what both observe and must respect `Prove.Modifies`.

- Capacity and count must fit in `Array.MaxLength`. Before `Add` or `Insert` on an input
  list, use a guard or a precondition that leaves room for another element.
- `Contains` and `IndexOf` support integral elements. The search is exact for a known
  count of at most 64. Otherwise a reported index must hold the element, but the
  prover may miss a match or report a later one.
- An input list may share its backing array with a shallow copy or with an array retained
  by a custom collection during construction. The prover skips element accesses when
  other list or array inputs or fields of the same element width could share that storage.
  It also skips writes when a span input could view list storage, even through a union.
- The prover skips list reads in object invariants because an alias can change the
  list. It also skips `foreach`, interface calls, `Capacity`, `Sort`, `CollectionsMarshal`
  and classes derived from `List<T>`.

Strings are values that never change: inputs, fields, literals, `string.Empty`, `Length`, the indexer,
`==`/`!=`/`Equals` (ordinal, as .NET's are), `string.IsNullOrEmpty`, `Concat` (`+` of two to four),
`Substring`, and F#'s `String.length`.

- Two strings compare char by char when one has a known length of at most 64 (a literal, say).
- Otherwise two whole strings (inputs, fields, literals, contracted results, a made string once
  stored) are equal exactly when their texts are: equal ones have the same length and chars,
  equality is symmetric and transitive, and unequal ones differ somewhere. Two strings made by `+`
  or `Substring` that were never stored compare only by length, so a spec that needs more about them
  fails rather than proves.
- `Substring` and `Concat` give a new string, but where the code shows the result is the whole
  string (`s.Substring(0)`) or empty: then .NET's (`s` itself, or `""`), as .NET does. `s.Substring(k)`
  with `k` 0 at run time is a new string here, though .NET returns `s` (false failures only).
- A made string stored in a field keeps its length, and its text only when its length is a known
  constant of at most 64 (one made of literals, not `s + "!"`).
- A made string that meets a string of other memory where two paths join (`c ? a + b : "x"`) can't be
  used after it (skipped); one that meets another made string of the same memory is a new string
  when stored (not either of the two). In a `Contract.ForAll`'s lambda no two strings join, and a comparison of
  strings at its index is skipped.
- Literals with one text are one string, and `""` is `string.Empty`: CoreCLR and NativeAOT intern
  literals, though ECMA doesn't promise it (`CompilationRelaxations.NoStringInterning`).
- A literal longer than 256 chars is known by its first 256 when compared with or joined to a string
  of unknown length (its text past them is any: false failures only).
- A string is at most .NET's longest (0x3FFFFFDF chars). A `+` that may go past it fails
  (`makes a string longer than .NET allows`), as `new T[n]` with `n` too big does: bound the lengths
  with a Requires or `Prove.Assume`.
- Other members of `String` (`StartsWith`, `IndexOf`, `Format`, interpolation) are skipped.

### Floating point and decimal

`float`, `double` and `System.Half` inputs include subnormals, both signs of zero, infinities and
`NaN`. The prover uses Z3's IEEE floating-point operations for arithmetic and comparisons.
`Half` arithmetic runs in `float` and rounds back to `Half`. Division by zero can produce infinity
or `NaN`. You can use `IsFinite`, `IsInfinity` and `IsNaN` in assumptions and contracts.

```csharp
[Prove]
static bool Ordered(float x, float y)
    => (x < y || x >= y) == !(float.IsNaN(x) || float.IsNaN(y));

[ProveFails("returns false")]
static bool FloatRounding(float x)
{
    Prove.Assume(x == 16777216f);
    return x + 1 > x;
}
```

`decimal` uses a 96-bit coefficient and a scale from 0 to 28. The prover checks `+`, `-`, `*`,
`/`, `%`, comparisons, integer conversions and rounding to even. Overflow and division by zero
fail a proof. Values such as `1m` and `1.00m` compare equal.

The prover skips operations that inspect the decimal encoding (including `GetBits` and `Scale`),
conversions between decimal and binary floating point, and unchecked floating-point casts to
integers smaller than 32 bits. Arithmetic can produce a quiet NaN with any sign and payload,
so properties that depend on those bits can fail. See the [C#](tests/csharp/Numbers.cs) and
[F#](tests/fsharp/Numbers.fs) specs for more examples.

### Dictionaries, maps and sets

The prover tracks which keys are present, the value at each key and the collection's count.
For example, the second insertion below succeeds exactly when the keys differ.

```csharp
[Prove]
static bool Unique(long x, long y)
{
    var s = new HashSet<long>();
    bool first = s.Add(x);
    bool second = s.Add(y);
    return first && second == (x != y) && s.Count == (x == y ? 1 : 2) && s.Contains(x) && s.Contains(y);
}
```

Use the default or capacity constructor for `Dictionary<TKey,TValue>` and `HashSet<T>`.
For a parameter, write `[DefaultComparer] Dictionary<int,int> d` or
`[<DefaultComparer>] s: HashSet<int>` to promise that callers use the default comparer.
The prover skips mutable inputs without that promise. Two compatible parameters can be the
same collection. A change through either reference then affects both. A method or loop
with an array-only `Prove.Modifies` declaration cannot write to a collection it received
on entry. It can still create and fill a new collection.

F# `Map` and `Set` updates produce a new value. You can start from a parameter, an empty
collection, `Set.singleton`, or a list literal with `Map.ofList`, `Set.ofList` or `set`.

```fsharp
[<Prove>]
let tryFind (m: Map<int,int>) k =
    match Map.tryFind k m with
    | Some v -> m.ContainsKey k && m.[k] = v
    | None -> not (m.ContainsKey k)
```

| Collection | Supported operations |
| --- | --- |
| Dictionary | `Count`, `ContainsKey`, indexer get/set, `Add`, `TryAdd`, `TryGetValue`, `Remove`, `Clear` |
| HashSet | `Count`, `Contains`, `Add`, `Remove`, `Clear` |
| F# Map | count, isEmpty, containsKey, add, remove, find, indexer and tryFind |
| F# Set | count, isEmpty, contains, add and remove |

Keys can be integers through 64 bits, enums, bools, chars or strings. Values can also be
`Half`, `float` or `double`. Dictionary `out` parameters require scalar values. Duplicate
dictionary adds, missing indexer keys, null dictionary keys and negative capacities fail
the proof. A dictionary indexer assignment replaces an existing value.

For collection parameters, the count covers at least the distinct keys found on entry.
For bools and 8- or 16-bit keys, each distinct missing key also lowers the maximum count.
The solver leaves other entries unspecified, so a reported count alone may be insufficient
to reconstruct a counterexample. Replay skips non-null collection parameters. Specs that
build their own collections can be replayed.
Custom comparers, iteration and collection operations inside quantified predicates are
unsupported. See the [C#](tests/csharp/Collections.cs) and [F#](tests/fsharp/Collections.fs) tests.

### F# lists, options and results

An immutable list input has a symbolic length and an element at each index.
To prove structural equality the prover checks equal lengths and equal values at
every valid index. This covers all input lengths representable by a nonnegative
`Int32`, without choosing an unrolling limit.

```fsharp
[<Prove>]
let reverseTwice (xs: int list) =
    List.rev (List.rev xs) = xs

[<Prove>]
let filteredPositive (xs: int list) =
    xs |> List.filter (fun x -> x > 0) |> List.forall (fun x -> x > 0)
```

- List inputs support integral elements through 64 bits, enums, chars and bools.
  Use `[]`, `::`, `@`, pattern matching, length, emptiness, indexing, head, tail,
  `List.tryHead` and `List.rev`. Guard partial operations. When adding elements,
  ensure the resulting length fits in `Int32`.
- `option`, `voption` and `Result` support the same input payloads and strings.
  Constructors, pattern matching and structural equality retain the case and
  payload. Reading the value of `None` or `ValueNone` fails a proof.
- `List.forall`, `List.exists` and LINQ `All` and `Any` on integral arrays
  and `List<T>` use quantified checks. Use pure predicates. For `All` and `Any`, a predicate
  is checked only until the first decisive element. Filters visit every element. For optimized F# loops it recognizes
  simple comparisons on the head with an unchanged environment and a tail step.
- A filtered list can feed another filter or a predicate. Its length and
  indexing are unsupported. Nested collection predicates, arbitrary recursive
  list functions and replay of non-null functional inputs are outside this model.

See the [F# cases](tests/fsharp/Functional.fs) and [LINQ cases](tests/csharp/Quantifiers.cs).

### Other limits

It **skips** a spec that reaches other members of `String`, unsupported collections, other unsupported
generic types, `stackalloc`, a virtual call on an open hierarchy, a static constructor that does more than store
constants, null, an F# union's field-less cases and the compiler's lambda caches (C#'s `<>c`, F#'s
`@_instance`) (so an F# union with an invariant and a `static let` that makes a case is reported
skipped), or a static field that isn't `readonly` and that an
assembly not read could set (public, or protected in a type seen from outside, or internal when the
assembly has a friend that isn't read). CoreLib's
throw paths hit that last one through `System.SR`, which is why `Math.Abs(int)` is skipped for now. A
skipped spec counts as a failure and is reported with what stopped it.

Hardware intrinsics: `IsSupported` is taken as false, so what is proved is CoreLib's software path,
not the AVX/NEON one your machine runs.

## Origin

The engine started as `scripts/prove` in [zero-csharp](https://github.com/OnurGumus/zero-csharp), which
proves its own core library with it, at the state of zero-csharp PR #538. It is developed here from now on.

## Releasing

Set `<Version>` in `src/DotNetProve/DotNetProve.csproj`, then push a tag `v<version>`. The release
workflow runs the tests, packs every package and pushes it to nuget.org through trusted publishing:
the nuget.org policy names this repository and `release.yml`, so no API key is stored.

## Tests

```sh
tests/run.sh            # builds tests/csharp and tests/fsharp, compares with tests/*.expected
tests/run.sh --update   # after an intended change of the report
```

Counterexamples depend on the Z3 version; CI pins `z3-solver==5.5.0.0`.

## Licence

MIT
