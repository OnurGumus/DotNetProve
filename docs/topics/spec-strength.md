# Check that your specs are strong enough

A spec can prove and still miss a bug. It may ask too little, or it may cover no
inputs at all. This page shows how to find both problems.

**Mutation testing** is the main tool. You make a small, deliberate mistake in
the code, such as changing `<=` to `<`, and check your specs again. If a spec
now fails, it would have caught that bug. If every spec still passes, you have
found a kind of mistake that your specs don't notice. Each changed version is
called a mutation, or a mutant. DotNetProve makes the changes for you and never
touches your source files or your DLL.

| Question | Check | How to run it |
| --- | --- | --- |
| Does this proof cover any input at all? | [Vacuous proofs](#checking-for-vacuous-proofs) | Automatic, with every proof |
| Which lines and decisions do my checks reach? | [Proof coverage](../cli.md#proof-coverage-and-crap) | `--coverage` or `--with-mutations` to compare coverage with mutation results |
| Would my specs notice a mistake in the code? | [Mutations of the code](#checking-spec-strength-with-mutations) | `--mutate` |
| Could this method promise more? | [Stronger postconditions](#could-the-method-promise-more) | `--strengthen-contracts` |
| Which promises of a method do its callers rely on? | [Mutations of the contract](#which-guarantees-do-callers-need) | `--mutate-contracts` |

## Checking for vacuous proofs

A proof searches for an allowed input that breaks the claim. If your conditions
rule out every input, there is nothing to find, so any claim would pass. Such a
proof is called **vacuous**, which means empty.

Here is an example. The two assumptions contradict each other, because no
number is both 1 and 2:

```csharp
[Prove]
static bool Empty(int n)
{
    Prove.Assume(n == 1);
    Prove.Assume(n == 2);
    return false;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/vacuity-fsharp/Specs.fs"
[<Prove>]
let empty (n: int) =
    Prove.Assume((n = 1))
    Prove.Assume((n = 2))
    false
```

This spec always returns `false`, so it should never pass. Yet no allowed input
makes it return `false`, because no input is allowed. (F# needs the inner
parentheses. Otherwise it reads `n = 1` as a named argument.) DotNetProve checks for
this automatically in C# and F#, and fails the spec:

```text
FAIL empty (nint 64): contradictory preconditions: no allowed input reaches the method body
```

Real cases are harder to spot, because the conditions look reasonable one at a
time. Contracts can contradict each other in the same way:

```csharp
static int Next(int n)
{
    Contract.Requires(n > 100);
    Contract.Requires(n < 50);
    Contract.Ensures(Contract.Result<int>() > n);
    return n + 1;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let next (n: int) =
    Contract.Requires(n > 100)
    Contract.Requires(n < 50)
    Contract.Ensures(Contract.Result<int>() > n)
    n + 1
```

No integer is above 100 and below 50. The check fails with the same message. In
[build diagnostics](../reference/reports.md#build-diagnostics), it has the code
`PROVE004` and points at `Contract.Requires(n < 50)`, the first condition that
leaves no input.

Changing the upper bound to `n < 150` admits inputs from 101 through 149 and
proves the postcondition.

A spec marked `[ProveFails]`, which expects a failure, fails here too. It needs
an input that breaks the claim, and an empty input set supplies no
counterexample.

### Warnings about conditions that do nothing

Three warnings help you review an otherwise successful proof. They don't fail it.

| Code | What it flags | Example |
| --- | --- | --- |
| `PROVE005` | A later condition that earlier ones already imply. | After `n > 100`, adding `n > 0` rules out no more inputs. |
| `PROVE006` | An assertion that no allowed input can reach. | After `n > 100`, the check in `if (n <= 100) Contract.Assert(false);` never runs. |
| `PROVE013` | An F# return case that no allowed input can produce. | A parser always returns `Error`, so a condition on `Ok` never applies. |

When an F# postcondition reads a `Result`, option or value option, the prover
also checks whether each case can occur. For a quantified return condition,
it tries a short search even with `--timeout 0`. If the solver cannot decide,
the proof stands and no warning is issued for that case. Check intended
examples separately to confirm that a success and a rejection are possible.

### What these checks cover

You can skip this section unless a result surprises you.

The checks look at:

- the method's contracts at entry
- `Prove.Assume` and `Contract.Assume` calls at the start of the method
- `Contract.Assert` and `Debug.Assert` calls in the compiled method

The compiled method can differ from your source. The compiler may inline a
helper's conditions, or remove a debug assertion entirely.

An assumption later in the body can affect which assertions are reachable. It
doesn't restrict which inputs may enter the method.

The prover checks each native width (32-bit and 64-bit `nint`) separately. One
allowed input is enough to show that something can be reached. That includes an
input where two arguments refer to the same array.

For a loop with a numeric dictionary and quantified predicates, the prover
may first look for a witness using arrays of up to four elements. If that
search finds none, the prover retries with the full input domain. This
shortcut only establishes reachability. See [Max Number of K-Sum Pairs](../leetcode/prover-gaps.md#finding-an-input-for-a-dictionary-loop).

If the solver can't establish whether any input is allowed, the proof is
[skipped](../reference/reports.md#build-diagnostics). If a counterexample exists,
you see that instead: it takes priority over these checks.

## Checking spec strength with mutations

A policy accepts everyone earning at most 10,000 and rejects everyone earning
more. Would your spec catch a bug that rejects someone earning exactly 10,000?

In this F# example, `eligible` decides who qualifies. The spec
`rejectsHighIncome` checks only that applicants earning **more than** 10,000 are
rejected.

```csharp
static bool Eligible(decimal income) => income <= 10000m;

[Prove]
static bool RejectsHighIncome(decimal income) =>
    income <= 10000m || !Eligible(income);
```

<div class="fs-alt"></div>

```fsharp
[<NoCompilerInlining>]
let eligible (income: decimal) = income <= 10000m

[<Prove>]
let rejectsHighIncome (income: decimal) =
    income <= 10000m || not (eligible income)
```

`[<NoCompilerInlining>]` tells the F# compiler to keep `eligible` as a separate
call. Otherwise it may copy the body into the spec, and there would be no call
left to test.

### Prove the spec, then test what it catches

From the repository root, build the [F# example](../../tests/mutation-fsharp/Specs.fs)
and check `rejectsHighIncome`. Expect `proved`.

```sh
dotnet build tests/mutation-fsharp -c Release -o out/rules
dotnet prove out/rules/Mutation.dll --only rejectsHighIncome
```

Now ask DotNetProve to make mistakes in `eligible`. You leave the source as
written. `--mutate` turns mutation testing on, and `--only` names the function
to change.

```sh
dotnet prove out/rules/Mutation.dll --mutate --only eligible
```

The output has one entry per mistake. Look for `decimal <= -> <`:

```text
survived  Rules::eligible(System.Decimal)Boolean (nint 64) IL_000f decimal <= -> <
    ...
    differs from original (original returned true, mutant returned false) at Rules::eligible when income = 10000
    still proved: Rules::rejectsHighIncome(System.Decimal)Boolean
```

"Survived" is the result to look into. The change altered what the code does, and
the spec still passed.

Both functions contain `<=`. For this mutation, **DotNetProve changes only the
comparison inside `eligible`**. It works through the code with symbols instead of
running it, and at that point it tries `income < 10000m` in place of
`income <= 10000m`. The spec, source files and DLL stay unchanged.

### Why the bug survives at 10,000

1. DotNetProve compares the two versions of `eligible` at the same income.
   At 10,000 the original returns `true` and the version with `<` returns `false`.
2. DotNetProve checks `rejectsHighIncome` again with the modified `eligible`.
   At 10,000 the left side of `||` is already `true`. F# skips the right
   side, so the spec never calls `eligible` for that applicant.
3. Above 10,000 the spec does call `eligible`, but both versions reject
   those applicants. The spec still passes for every income. DotNetProve
   reports `survived`.

DotNetProve tries four mistakes in `eligible`, each one separately. The run ends
with `4 mutations: 2 survived, 2 killed` and exit code 1. "Killed" means that a
spec caught the mistake.

| Expression in `eligible` | Shown in the report as | Example of a wrong decision | Does `rejectsHighIncome` catch it? |
| --- | --- | --- | --- |
| `income < 10000m` | `decimal <= -> <` | Rejects 10,000 | No (`survived`) |
| `income <= 9999m` | `10000 -> 9999` | Rejects 9,999.50 | No (`survived`) |
| `income <= 10001m` | `10000 -> 10001` | Accepts 10,001 | Yes (`killed`) |
| `income >= 10000m` | `decimal <= -> >=` | Accepts 10,001 | Yes (`killed`) |

The two survivors reject people who should qualify. The spec says nothing about
those people.

### Require the spec to catch wrongful rejections

The same file already contains `exact`, a copy of `eligible` with a
different spec. `cutoff` compares the decision with the policy for
every income, including incomes at or below 10,000.

```csharp
static bool Exact(decimal income) => income <= 10000m;

[Prove]
static bool Cutoff(decimal income) => Exact(income) == (income <= 10000m);
```

<div class="fs-alt"></div>

```fsharp
[<NoCompilerInlining>]
let exact (income: decimal) = income <= 10000m

[<Prove>]
let cutoff (income: decimal) =
    exact income = (income <= 10000m)
```

```sh
dotnet prove out/rules/Mutation.dll --only cutoff
dotnet prove out/rules/Mutation.dll --mutate --only exact
```

`cutoff` proves with the original `exact`. When DotNetProve tries `<`
inside `exact`, the spec compares `false` with `true` at 10,000 and fails.
Expect `4 mutations: 4 killed` and exit code 0.

For the [C# examples](../../tests/mutation/Rules.cs), build `tests/mutation`
and select `Eligible` or `Exact` in that project's `Mutation.dll`.

### Reading a mutation result

| Result | What it means | What to do |
| --- | --- | --- |
| **killed** | The change breaks the method's own contract or a previously proved spec. | Nothing. Your specs caught it. |
| **survived** | Z3, the solver, found an input where the two versions behave differently, and the specs that reach the method still prove. | Look at that input. If your method should handle it, add a requirement. A spec may deliberately exclude it. |
| **equivalent** | Both versions give the same result for every modeled input. | Nothing. There is no wrong result to catch. |
| **uncovered** | The behavior differs, and no compiled call path from a `[Prove]` spec was found in the assembly. | Write a spec that calls it. In F#, a small function can be inlined into its spec. Keep the call visible with `[<NoCompilerInlining>]`. |
| **inconclusive** | The run could not settle the comparison or a required check. | Check whether a spec already fails before mutation, or whether its assumptions contradict each other. |

A `null` substitution can make a string access throw. It counts as a difference
when the same input reaches the access in the changed body and returns normally
in the original. The report names the failing access. A crash shared by both
versions cannot establish a difference.

An example of an equivalent change is `x < y ? y : x` becoming
`x <= y ? y : x`. Both return the larger number. The only difference is which of
two equal operands is chosen.

Even when your specs catch every generated change, other mistakes remain
possible.

### Scope

DotNetProve checks the original implementation and the specs that reach it
before trying any mutations. For each mutation, every call to the
selected method in a spec uses the same modified body.

**Choosing what to change.** Use `--only` with the method name, `Type::Method`
or a full signature as it appears in the report. Without `--only`, the command
scans the eligible implementations in the input assembly and omits those it
doesn't support. If you select an unsupported one explicitly, the report says
why it can't be checked.

**Methods it can change.** Start with methods like these:

- static and non-generic
- parameters of any type the prover can model, such as integers, decimals,
  records and options
- an integer, enum, Boolean, string, immutable F# reference record, option or `Result` with
  supported immutable payloads. Examples include records with `DateTimeOffset`
  fields, pairs in `Ok` and lists of records in `Error`. When both results
  have the same list length, the prover must establish that it is at most
  eight. The length can vary across paths, as in an F# validation that
  collects one or two errors
- no loops in the selected method. It can call static helpers in the same
  assembly directly, including helpers with concrete generic arguments. The ordinary interpreter checks
  library calls, including reads such as `DateTimeOffset.UtcTicks`. An
  unmodeled operation can leave the trial inconclusive.

Use `--jobs 4` to check up to four independent body edits at once. The
workers share the time budget. Each solver has its own
[memory limit](../cli.md#set-limits). Results stay in edit order.

A named predicate in `Requires` or `Ensures` stays fixed. For example,
[`note`](../../tests/mutation-fsharp/Helpers.fs) promises that
`fits` holds for its result. Running `--mutate --only note` reverses the
branch in one trial and leaves `fits` alone. The change survives because
`fits` allows blank text in an `Ok` result.

DotNetProve tries the method's own contract and previously proved specs
before comparing the two bodies. A failing spec supplies its own example.
If the failure relies on a helper's postcondition, the prover retries the
check using the helper body. A weak promise can allow an output the helper
never returns. That alone cannot kill the edit.

To report a survivor, DotNetProve still needs an input that distinguishes
the results. It runs the helper body on both sides and checks its preconditions.
This avoids treating two possible results of the same weak promise as
evidence of a difference. If no check catches the edit and the comparison
is inconclusive, the edit stays inconclusive.

A [trusted contract](trusted-contracts.md) can support a conditional kill.
In the [label example](../../tests/mutation-coverage/Specs.fs), `twiceLabel`
calls `label` twice. Changing either argument to null breaks the precondition
of `label`. The original proof relies on `upperKeepsTheLength` through
`label`, so both rows name that contract and the assumption that `upper` is
pure, total and deterministic. The prover checks the witness against its
clauses and leaves the real helper unchecked. A failed witness leaves the
trial inconclusive.

For [F# examples](../../tests/mutation-fsharp/Specs.fs), see `bump` and
`judge`. A change to `bump` affects the returned record's `Version`. A change
to `judge` can change which case it returns. The comparison checks the case
and its active payload. You can select a method marked `Deterministic`.
Run the ordinary proof separately to check determinism.

**Specs it can use.** A spec must be:

- a static `[Prove]` method that returns a Boolean
- one whose parameters the prover can model
- in the same assembly as the method, with a compiled call path to it

The report lists excluded specs separately under `excludedSpecs` in JSON.
For example, a unit-returning assertion cannot serve as a Boolean detector.
The prover still follows calls through it to find eligible specs.
A spec that reaches the method through helpers is also excluded if it fails or
is skipped before any change. The reason starts with `original failed`. A spec
that calls the method directly must prove first. Until it does, every change to
that method is `inconclusive`.

A helper without a contract may fail on its own even though its callers
supply safe inputs. For example, a spec can pass a short label to a helper
that appends text and could overflow the string length limit for longer
labels. When the prover finds such a failure in the helper, it still tries
the proving callers. Look for `Standalone original failed` in the report.
A survivor needs a distinguishing input where the original returns safely.
The prover does not report equivalence in this case. Run the ordinary
proof separately to investigate the standalone failure.

A spec may also rely on the contracts of other methods. Each of those methods
is proved again with the same change. If one no longer keeps its contract, the
change counts as detected, as it would be in a proof run.

For example, [`smallHasSizeOne`](../../tests/mutation-fsharp/Specs.fs) calls
`size`, which calls `isSmall`. Changing `n < 10` to `n <= 10` breaks that spec
at 10. Direct specs run first. If they miss the change, the prover also tries
specs that call through helpers. It follows resolved calls within this assembly.
If F# inlines `isSmall`, changing its compiled body leaves the copied code in
`size` unchanged. Mark the helper with `[<NoCompilerInlining>]` or rebuild the
proof project with `dotnet build -c Release --no-incremental -p:Optimize=false`
to keep ordinary calls visible. Delegate targets and specs in separate assemblies
can fall outside the search.

**Changes it makes:**

- comparisons, including the boundary and direction of operators on
  `decimal`, `DateTime`, `DateTimeOffset` and `TimeSpan`
- conditional branches
- forward IL `switch` tables. A case can jump to a different case or
  the default. The default can jump to a case. Case numbers are table
  indices after any subtraction the compiler inserted
- reads of neighboring fields of the same type in an F# record, including
  swaps of adjacent reads from the same argument
- simple call arguments replaced by up to two same-type parameters or
  previously assigned locals, swaps of adjacent loads, and substitutions
  of `None` for an option or `null` for a string
- swaps of string arguments captured in an F# interpolated string. The
  compiler's capture array sizes and indexes stay fixed when the initializer
  is recognized. Expressions inside the braces can still change
- edits inside recognized compiler-generated lambdas, and exchanges between
  F# `Seq.forall` and `Seq.exists` on supported sequences
- `Ok` and `Error` swapped when both arms take the same payload type
- integer addition, subtraction and multiplication
- bitwise operations. IL `And` and `Xor` change to `Or`, and `Or` changes to
  `And`. A compiler can also use these instructions for Boolean expressions
- 32-bit constants changed by one, excluding −1 to 1 unless the constant
  is subtracted immediately before a `switch`
- a constant divisor, which can also double when the new value fits
- a zero return value for a straight-line wrapper with an explicit contract
  that returns a direct call's fixed-width integer result. This applies when
  the wrapper has no other edits or only integer literal edits. The call
  still runs, including its precondition checks

For example, [`copyFields`](../../tests/mutation-coverage/Specs.fs) promises
only that three output fields are nonnegative. Swapping `First` and `Second`
survives because both inputs must already be nonnegative. To catch that mistake,
specify which input supplies each output. In the same project, `noTabs` promises
the correct length on success. Replacing `Seq.forall` with `Seq.exists` can
change which strings pass without breaking that promise.

The report names compiled operations, which can differ from your source. A
compiler may implement `<=` by negating `>`, or build a decimal from several
integer constants. Review the reported location and the input before you change a
spec.

Use `--budget 30000` to give the whole run 30 seconds. All mutation modes
keep finished rows and mark unfinished trials `inconclusive`. Check `partial`
in JSON before interpreting the counts. The tool can still spend time listing
the remaining sites after the deadline.

For body mutations, each edit gets a share of the remaining time based on
the number of edits left and the worker count. A harder edit can use time
saved by earlier edits. After three consecutive timeouts on one worker,
the prover lets that worker use up to three shares for the next edit.
The overall deadline still applies. Later edits may run out of time. An edit that runs out
of time can leave a partial report even when later edits finish.
To investigate that edit, select its method with `--only` and give it a
larger budget.

A helper contract can allow an outcome that its implementation never
produces. When confirmation with the helper bodies is inconclusive, the
row keeps the reason and labels the candidate example as unconfirmed.
It does not count as a kill.

See [mutation reports](../reference/reports.md#mutation-reports) for JSON fields
and exit codes.

### Workflow guard mutations

You can also test the rules of a [workflow](state-machines.md): a function that
takes a state and a command and returns the next state (the **transition**), with
`StateMachine` rules about it. The mistakes here are in the transition's
**guards**, the conditions that decide whether a command has an effect.

The [queue example](../business-rules.md#radio-playlists-and-a-bounded-queue)
uses `--mutate --only step`. Select the transition named by one or more
`StateMachine` rules in the same type.

The checker first verifies each original rule. It then takes each conditional
branch it supports and forces it to go one way every time, then the other way.
The operands of the condition are still evaluated.

In the queue example, a locked playlist must refuse new tracks. Forcing the lock
guard to allow another track gives the history `[Lock, Cue(0)]`: someone locks
the playlist, and a track is added anyway. Several rules notice:

```text
    detected by Radio::lockBlocksCue(Radio/Playlist,Radio/Command,Radio/Playlist)Boolean
    detected by Radio::corresponds(Radio/Playlist,Radio/Command,Radio/Playlist)Boolean
    detected by Radio::fifo(Radio/Playlist,Radio/Command,Radio/Playlist)Boolean
```

With `--report json`, the same list is called `killedBy`. Read every rule in it,
and check `unresolved` separately. That list holds the rules whose checks could
not be settled.

An `undetected` change passed every selected rule. It could be equivalent, or
the rules could be too weak to catch it. The report doesn't tell you which.

What this check covers:

- It covers compiled guards in transitions without loops and without contracts.
- It leaves out branches of a compiled `switch`, branches immediately after a
  type test, and guards inside other methods.
- Rules that are expected to fail are excluded.
- If several transitions share the name, a three-argument rule (before, command,
  after) selects its transition by the state and command types. A state-only
  rule needs a unique matching transition.

## Could the method promise more?

The [F# example](../../tests/strengthen-fsharp/Specs.fs) returns the smaller
of `n` and 100. Its contract only promises one of the two bounds.

```csharp
static int Cap(int n)
{
    Contract.Ensures(Contract.Result<int>() <= 100 || Contract.Result<int>() <= n);
    return n > 100 ? 100 : n;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let cap (n: int) : int =
    Contract.Ensures(Contract.Result<int>() <= 100 || Contract.Result<int>() <= n)
    if n > 100 then 100 else n
```

Build with `CONTRACTS_FULL` and run the optional check on the implementation.

```sh
dotnet build tests/strengthen-fsharp -c Release -o out/strengthen
dotnet prove out/strengthen/Strengthen.dll --strengthen-contracts --only cap
```

Look for `stronger contract also holds` and `|| -> &&`. Both bounds hold
on every allowed input. If both are part of the intended guarantee, change
the disjunction to a conjunction and run the ordinary proof again.

Each hint is independent. For example, with the original `||`, either bound
can also become an equality. Applying both equalities **and** changing the
operator to `&&` would incorrectly require `n` to equal 100.

The check tries these changes in supported compiled expressions.

- Change a short-circuit OR to AND.
- Tighten an integer `<=` or `>=` to a strict comparison or equality.
- Replace a branch returning `true` with `false`. If the proof still holds,
  check whether that case is unreachable.

The search follows up to four direct calls to static Boolean predicates
in the same assembly, including closed generic calls. Each predicate must
supply the result of the clause or its enclosing predicate and have no
contract of its own. Only that call in that postcondition changes during the
trial. The implementation, preconditions and other uses stay fixed.
An `Assume` in the method or a dependency makes these trials inconclusive.
An edited loop must prove with its changed branches. A loop summary for
the original expression cannot justify a hint.

A hint describes the current implementation. A deliberately weaker public
contract can be the right choice. No hints can also mean the compiler emitted
an unrecognized expression. Read the [trial results](../reference/reports.md#stronger-postconditions)
to distinguish refuted changes from inconclusive trials.

## Which guarantees do callers need?

A **guarantee** is what a method promises in `Contract.Ensures`. When the prover
checks a caller, it relies on that promise and doesn't look at the method's code.
So a contract can fail you in two ways. It may allow a wrong result, or it may
promise things nobody uses.

Consider a discount of ten percent, rounded down to whole units. This
contract promises a nonnegative amount for a nonnegative price.

```csharp
using System.Diagnostics.Contracts;

static class Discounts
{
    public static int Discount(int price)
    {
        Contract.Requires(price >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return price / 10;
    }

    [Prove]
    static bool Nonnegative(int price)
    {
        Prove.Assume(price >= 0);
        return Discount(price) >= 0;
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let discount (price: int) =
    Contract.Requires(price >= 0)
    Contract.Ensures(Contract.Result<int>() >= 0)
    price / 10

[<Prove>]
let nonnegative (price: int) =
    Prove.Assume(price >= 0)
    discount price >= 0
```

There are two different mistakes to try:

- `--mutate` changes the **code** and keeps the contract. It asks whether the
  contract and specs would notice a wrong discount.
- `--mutate-contracts` keeps the code and removes one **promise** at a time. It
  asks whether any caller needed that promise.

Build with `CONTRACTS_FULL` so the compiler emits the contract calls.
The [C# project](../../tests/mutation/Discounts.cs) already sets this flag.
Run each command separately from the repository root. Expect `--mutate`
to exit with code 1 and `--mutate-contracts` to exit with code 0.

```sh
dotnet build tests/mutation -c Release -o out/discounts
dotnet prove out/discounts/Mutation.dll --mutate --only Discount
dotnet prove out/discounts/Mutation.dll --mutate-contracts --only Discount
```

### Changing the implementation

`--mutate --only Discount` changes the calculation inside `Discount`.
For example, DotNetProve tries `return price / 20;` in place of
`return price / 10;`. At a price of 100 the customer gets 5 off instead
of 10. Both the `Ensures` clause and `Nonnegative` require only that the
discount be at least zero. Both accept 5, so this mutation survives.

A stronger promise catches it. Try `--mutate --only ExactDiscount` in the C#
project. That method promises the exact result:

```csharp
public static int ExactDiscount(int price)
{
    Contract.Requires(price >= 0);
    Contract.Ensures(Contract.Result<int>() == price / 10);
    return price / 10;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let exactDiscount (price: int) =
    Contract.Requires(price >= 0)
    Contract.Ensures(Contract.Result<int>() = price / 10)
    price / 10
```

DotNetProve changes the divisor in the return statement to 20 and leaves the
divisor in `Contract.Ensures(Contract.Result<int>() == price / 10)` at 10.
Returning 5 now breaks the guarantee.

How this analysis treats contracts:

- It compares the two versions only on inputs that the original `Requires`
  allows.
- It checks the changed method against its own contract.
- Inside the selected specs, it then follows the method's **body**, and checks its
  preconditions at each call. This lets a spec detect differences that a weak
  contract would hide.

An ordinary proof of a caller sees only the contract. Run ordinary proofs separately to check
that the published contract alone is enough for callers.

### Changing a guarantee

`--mutate-contracts --only Discount` keeps `return price / 10;` intact.
It works in two steps:

1. DotNetProve first proves `Nonnegative` using the full contract of `Discount`.
2. Then it checks `Nonnegative` again without letting the caller assume
   `Contract.Result<int>() >= 0`.

The remaining `Requires` clause restricts the price but says nothing about the
result. The proof fails because the weaker contract allows a negative discount.
DotNetProve reports the omitted clause as `required`:

```text
required  Discounts::Discount(Int32)Int32 (nint 64) omit Ensures IL_0017
```

Now try `--mutate-contracts --only TwoGuarantees` in the C# project. This method
makes two promises:

```csharp
public static int TwoGuarantees(int price)
{
    Contract.Requires(price >= 0);
    Contract.Ensures(Contract.Result<int>() >= 0);
    Contract.Ensures(Contract.Result<int>() <= Contract.OldValue(price));
    return price / 10;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let twoGuarantees (price: int) =
    Contract.Requires(price >= 0)
    Contract.Ensures(Contract.Result<int>() >= 0)
    Contract.Ensures(Contract.Result<int>() <= Contract.OldValue(price))
    price / 10
```

Its two callers, `Receipt` and `Limit`, both claim that the discount is at most
the price. DotNetProve withholds one clause at a time:

- Without the guarantee that the discount is nonnegative, both callers still
  prove. That clause is `preserved`.
- Without the guarantee that the discount is at most the price, both lose their
  proof. That clause is `required`.

| Status | Interpretation |
| --- | --- |
| `required` | At least one caller lost its proof under the weaker contract. |
| `preserved` | The direct callers still prove without this clause. Other clauses may imply it. |
| `uncovered` | No direct checked caller was found in the assembly. Inspect the `unchecked` lines or JSON `uncheckedCallers` for callers outside the analysis. |
| `inconclusive` | A baseline, dependency or changed proof could not be settled. Inspect individual caller results. (The baseline is the proof with the full contract.) |

`preserved` isn't an instruction to delete the clause. Two guarantees that can
each be removed independently may still be needed together, because each omission
starts from the full contract. Check callers outside the assembly and the
intended API before removing any guarantee.

### Limits of contract mutation

To check a callee in a referenced assembly, pass the callers’ assembly
as input and select the callee with `--only Namespace.Type::Method` or its
full signature. If no local method matches, the prover follows direct calls
from the input assembly. A qualified name selects every referenced overload.
If a selected reference is missing, ambiguous or points to a different
assembly identity, the scan reports an error even when other overloads
are `required`. Supply the matching library with `--ref`. Check
`CONTRACTS_FULL` in the project that defines the callee.
An overload used only by unchecked callers reports
`uncovered` when its baseline proves. Use the full signature to select
just that overload. Unfiltered scans and simple names select only local
methods.

This mode considers:

- direct calls from the input assembly’s static, non-generic Boolean specs,
  [checked async callers](trusted-contracts.md#check-call-sites-across-an-await)
  and methods with contracts
- parameters and results of any type the prover can model, such as records,
  options and maps as well as integers, strings and enums. When a proof takes a
  type's objects as built by its constructors, the prover checks them in
  the assembly that defines the type. If it cannot verify initialization,
  the trial is `inconclusive`.

A proof using `[AssumeContract]` can still show which clauses a caller needs.
For example, `twice` needs the length bound from `size`, whose proof relies on
the [trusted escape contract](../../tests/mutation-coverage/Specs.fs). The
report names that assumption even through intermediate calls. If removing a
clause requires a new trusted contract, the result is inconclusive.

The result can be inconclusive when methods depend on each other recursively.
When two arguments of a caller can refer to the same object, the caller is
checked each way, and it keeps its proof only if it does so every way.

See the [prover's own contracts](../self-verification.md#which-postconditions-support-a-caller-proof)
for a worked example.

#### Callers with loops

You can skip this section unless a caller with a loop comes back as
`inconclusive`.

To check a loop, the prover uses its **invariant**: a condition that holds each
time the loop starts another round. It considers every state the invariant
allows, and that can include states the running program never visits. A failure
found only in such a state may not be real.

When a weakened contract fails only in that way, the analyzer retries the
failed checks from the real starting state, for up to two iterations per loop.
This retry applies to callers without nested loops. If it finds a failure, the
clause is `required`. If it finds none in those iterations, the original
uncertainty stays, and so does `inconclusive`.

[`Walk`](../../tests/mutation/Discounts.cs) is a case the retry settles. Its
helper `StepSize()` promises to return 1:

```csharp
[Prove] static bool Walk(int length)
{
    Prove.Assume(length >= 0);
    int i = 0;
    while (i < length)
    {
        Prove.Invariant(i >= 0 && i <= length);
        Prove.Decreases((long)length - i);
        i += i == 0 ? 1 : StepSize();
    }
    return i == length;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the stepSize helper under test"
[<Prove>]
let walk (length: int) =
    Prove.Assume(length >= 0)
    let mutable i = 0
    while i < length do
        Prove.Invariant(i >= 0 && i <= length)
        Prove.Decreases(int64 length - int64 i)
        i <- i + (if i = 0 then 1 else stepSize ())
    i = length
```

The first step is fixed at 1, and the second one calls `StepSize()`. Omit the
guarantee that the step equals one, and the cursor `i` can jump past `length` on
that second step. The retry reaches it, so the clause is `required`.

`EvenSteps` in the same file is a case it can't settle. The loop starts at zero
and adds two, so `i` is always even. The invariant also permits an odd index, and
the failure appears only at an odd index. It remains `inconclusive`.

See the [type-name parser](../self-verification.md#why-check-two-iterations) for a
case involving a string slice.
