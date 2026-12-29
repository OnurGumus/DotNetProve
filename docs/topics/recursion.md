# Prove a recursive function

A recursive function calls itself. How can you check that it's right for every
input, when each input leads to a different number of calls? This page shows how
to prove a recursive C# or F# function, how to show that it always stops, and
when the prover can infer a measure from a string or an F# list.

## Start with a sum

This function adds the integers from 1 through `n`. Its contract promises the
well-known formula `n * (n + 1) / 2`:

```csharp
public static int Sum(int n)
{
    Prove.Decreases(n);
    Contract.Requires(n >= 0 && n <= 1000);
    Contract.Ensures(Contract.Result<int>() == n * (n + 1) / 2);
    return n == 0 ? 0 : n + Sum(n - 1);
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let rec sum (n: int) : int =
    Prove.Decreases(int64 n)
    Contract.Requires(n >= 0 && n <= 1000)
    Contract.Ensures((Contract.Result<int>() = n * (n + 1) / 2))
    if n = 0 then 0 else n + sum (n - 1)
```

The one new line is `Prove.Decreases`. It names a number that gets smaller with
every recursive call. That number is called the **measure**. Here it's `n`
itself: `Sum(3)` calls `Sum(2)`, then `Sum(1)`, then `Sum(0)`.

The prover doesn't follow that chain of calls. It checks the body once, for an
arbitrary `n`, in two cases:

1. **The base case.** When `n` is 0, the function returns 0, and the formula
   gives `0 * 1 / 2`, which is also 0.
2. **The recursive case.** For a positive `n`, the prover uses the function's
   own `Ensures` for the smaller call without running the body again. Take
   `n = 3`. The contract says that `Sum(2)` returns `2 * 3 / 2`, which is 3.
   Adding `n` gives 6, and the formula for 3 gives `3 * 4 / 2`, also 6. The
   prover shows that this step works for every allowed `n`.

This way of reasoning is called **induction**: show that the smallest case is
right, then show that each case is right if the smaller one is. The proof covers
every `n` from 0 through 1000 without unrolling the calls, that is, without
working through them one at a time.

## Check a small finite domain

If the full domain fits, a Boolean proof can give each input an explicit
range. Put the generators first in a parameterless method and store each
value in a separate local. For example, the following check visits every
pair in the two inclusive intervals.

```csharp
[Prove, NoThrow, NoOverflow]
static bool EveryPair()
{
    int x = Prove.EachInt(-3, 3);
    int y = Prove.EachInt(1, 4);
    return x == (x / y) * y + x % y;
}
```

<div class="fs-alt"></div>

```fsharp
[<Prove; NoThrow; NoOverflow>]
let EveryPair () =
    let x = Prove.EachInt(-3, 3)
    let y = Prove.EachInt(1, 4)
    x = (x / y) * y + x % y
```

`Prove.EachString("ab", 0, 2)` visits the empty string, `a`, `b`,
`aa`, `ab`, `ba` and `bb`. Use distinct UTF-16 code units and literal
bounds. Compile with optimization. The verifier interprets the compiled
method and its local calls for every input. It can follow recursion,
indexed reads and writes, and supported operations on strings, arrays
and lists. The target assembly never runs in the verifier process.

Use `--widths 32,64` for finite checks. The interpreter counts elements
and cannot verify the storage limits of a 16-bit target, so it reports
`skipped` at that width.

The combined domain is limited to 100,000 cases, eight generators and
string lengths up to 64. Unsupported operations, empty ranges, budget
exhaustion or recursion beyond 64 calls leave the check open.
A false result or a modeled exception reports the failing tuple. For example,
`new int[n]` fails at `n = -1` with `OverflowException`. Exceeding the
verifier's storage budget at a positive length leaves the check open.

With `NoOverflow`, the finite checker uses the
[compiled signedness](integer-overflow.md#signed-or-unsigned) of 32-bit
integers, including values read from arrays and generic lists. Adding 1 to
`uint.MaxValue` fails even though the same bits interpreted as −1 and 1
would sum to zero.

A passing result covers exactly
the ranges you wrote. Compare them with the actual input constraints.
See [both backtracking examples](../leetcode/proof-steps.md#backtracking)
for complete result checks with independent reference calculations.

## Show that the recursion ends

Using a function's own promise is safe only if the calls eventually stop. This
test shows what could go wrong. The function never returns, yet it promises 42:

```csharp
// Loops forever, yet its Ensures "holds" by induction: caught.
[ProveFails("doesn't go down|breaks the Requires")]
public static int Forever(int n)
{
    Prove.Decreases(n);
    Contract.Requires(n >= 0);
    Contract.Ensures(Contract.Result<int>() == 42);
    return Forever(n);
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<ProveFails("doesn't go down|breaks the Requires")>]
let rec forever (n: int) : int =
    Prove.Decreases(int64 n)
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() = 42)
    forever n
```

If the prover trusted the inner call, it would conclude that `Forever(n)`
returns 42 because `Forever(n)` returns 42. A method that calls itself forever
could "prove" any postcondition this way.

The measure prevents that. At each recursive call, the prover checks that the
measure

- is still zero or more, and
- is smaller than it was in the current call.

A whole number can't keep getting smaller without going below zero, so the calls
must end. In `Forever` the measure stays at `n`, and the check fails:

```text
calls itself with a Prove.Decreases measure that doesn't go down to a value >= 0
```

When a recursive function has a contract, the prover needs a measure.
It can infer one for [a string](#string-induction), [a saved counter](#a-saved-counter) or
[an F# list](#f-list-induction). Otherwise, omitting `Prove.Decreases`
produces this failure even if the function stops.

```text
calls itself, with no Prove.Decreases to show the recursion ends
```

More failing examples are in the [C#](../../tests/csharp/Recursion.cs) and
[F#](../../tests/fsharp/Recursion.fs) tests. They're marked `ProveFails`, which
says that a failure is the expected result.

A measure shows that the recursion ends. It doesn't show that the program has
enough stack space at run time to get there.

### Choose a measure

Look for the number that brings the function closer to its base case.

| The function | A measure that works |
| --- | --- |
| Counts down from `n` | `Prove.Decreases(n)`, or `Prove.Decreases(int64 n)` in F# |
| Works through an array from index `from` to the end | `Prove.Decreases((long)a.Length - from)`, the number of elements left |
| Lowers either `a` or `b` at each call and leaves the other unchanged | `Prove.Decreases((long)a + b)` |

Each measure is a single signed 64-bit integer. The last row combines two
arguments into one number by adding them.

### String induction

Suppose a function returns the last UTF-16 code unit of any nonempty
string. For a one-character string, read the first character. Otherwise,
discard the first character and ask the same question about the rest.

```csharp no-check reason="Excerpt from tests/csharp/Recursion.cs"
[NoThrow, NoOverflow]
public static char LastUnit(string text)
{
    Contract.Requires(text.Length > 0);
    Contract.Ensures(Contract.Result<char>() == text[text.Length - 1]);
    return text.Length == 1 ? text[0] : LastUnit(text.Substring(1));
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/fsharp/Recursion.fs"
[<NoThrow; NoOverflow>]
let rec lastUnit (text: string) : char =
    Contract.Requires(text.Length > 0)
    Contract.Ensures(Contract.Result<char>() = text[text.Length - 1])
    if text.Length = 1 then text[0] else lastUnit (text.Remove(0, 1))
```

For `"cat"`, the recursive call sees `"at"`. Its last position, 1, reads
position 2 of the original input. The verifier checks this index relation
for every allowed length. It also checks that the recursive argument
is nonempty and strictly shorter. Changing `Remove(0, 1)` to `Remove(0, 0)`
fails the decrease check. Removing the last character instead makes
progress but breaks the postcondition on inputs such as `"ab"`.

This inference applies to a contracted method with one string parameter.
The string must be non-null when a recursive call uses its length. Other
scalar parameters may change. An explicit `Prove.Decreases` takes priority,
and F# list inputs and method-level write frames keep their existing
rules. For multiple strings, choose an explicit measure.

See [range removal](../reference/text-and-numbers.md#removing-a-range)
and the [Senate exchange proof](../leetcode/proof-steps.md#dota2-senate)
for a recursive step that removes a character in the middle.

### Reusing a recursive result

Suppose you want to show that replacing each character leaves the parity
of a string's length unchanged. Start with a function that flips one bit
for each character removed. Then state the relationship between two calls
as a postcondition.

```csharp no-check reason="Excerpt from tests/determinism/Specs.cs"
[Deterministic, NoThrow]
static bool Odd(string text)
{
    Contract.Requires(text.Length <= 10000);
    return text.Length != 0 && !Odd(text.Substring(1));
}

[Prove, NoThrow]
static void SameParity(string a, string b)
{
    Prove.Decreases(a.Length);
    Contract.Requires(a.Length == b.Length && a.Length <= 10000);
    Contract.Ensures(Odd(a) == Odd(b));
    if (a.Length > 0) SameParity(a.Substring(1), b.Substring(1));
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<Deterministic; NoThrow>]
let rec odd (text: string) =
    Contract.Requires(text.Length <= 10000)
    text.Length <> 0 && not (odd (text.Substring(1)))

[<Prove; NoThrow>]
let rec sameParity (a: string) (b: string) =
    Prove.Decreases(int64 a.Length)
    Contract.Requires(a.Length = b.Length && a.Length <= 10000)
    Contract.Ensures(odd a = odd b)
    if a.Length > 0 then sameParity (a.Substring(1)) (b.Substring(1))
```

For `"cat"` and `"dog"`, the recursive call proves that `Odd("at")`
equals `Odd("og")`. The verifier reads one step of each original call.
Both flip their suffix's result, so they agree. If both strings are
empty, both return false. A caller can now use `SameParity(a, b)` and
`SameParity(b, c)` to show that `Odd(a) == Odd(c)`. The two occurrences
of `Odd(b)` describe the same answer. See [the C# caller](../../tests/determinism/Specs.cs)
and [an F# example counting marks](../../tests/determinism-fsharp/Specs.fs).

A query can also run a loop. In the [Senate proof](../leetcode/proof-steps.md#dota2-senate),
`QueueWinner` runs the public method and `RadiantWins` recurses on the
remaining seats. The proof evaluates `QueueWinner(next)` before calling
`Agreement(next)`. The recursive postcondition then refers to that same
answer. This connects the queue execution to the shorter game.

This works for contracted static queries with one string argument and a
Boolean or 32-bit signed integer result, marked `Deterministic` and
`NoThrow`. Use the implicit string length measure on the query. The proof
comparing two strings can have its own explicit measure. The verifier
checks the preconditions and the decrease before relying on the recursive
result, and checks [determinism](side-effects.md#checking-determinism)
separately. A skipped comparison leaves any caller relying on equal
results unresolved. If a potential counterexample depends on an unknown
recursive answer, the verifier tries to find one that avoids that call.
An inconclusive result leaves the claim open.

### A saved counter

```csharp no-check reason="Excerpt from tests/csharp/Recursion.cs"
public static long DrainLong(long[] a, int i)
{
    Contract.Requires(a != null && i >= 0 && i < a.Length && a[i] >= 0);
    Prove.Modifies(a, i, i + 1);
    Contract.Ensures(Contract.Result<long>() == Contract.OldValue(a[i]));
    if (a[i] == 0) return 0;
    a[i]--;
    return 1 + DrainLong(a, i);
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let rec drainLong (a: int64[]) (i: int) =
    Contract.Requires(not (isNull a) && i >= 0 && i < a.Length && a[i] >= 0L)
    Prove.Modifies(a, i, i + 1)
    Contract.Ensures(Contract.Result<int64>() = Contract.OldValue(a[i]))
    if a[i] = 0L then 0L
    else
        a[i] <- a[i] - 1L
        1L + drainLong a i
```

`DrainLong` promises to return the original counter. With an initial
value of 2, the first recursive call sees 1 and the next sees 0.
Removing `a[i]--` leaves the counter at 2. The check fails because
the measure stays the same.

A method with a method-level `Prove.Modifies` can use a single
`Contract.OldValue` in its postconditions as its measure. The saved
value must be a signed 32-bit or 64-bit integer. Each recursive call
must see a smaller, nonnegative value. The prover checks the
postconditions separately. For example, [miscount](../../tests/fsharp/Recursion.fs)
decrements the counter but returns the wrong count.

Use `Prove.Decreases` to choose another measure, or when the contract
saves multiple values. An explicit measure takes priority. Functions
with F# list parameters retain the list rules below.

## Run the examples

You need a clone of the repository, the .NET 10 SDK and the Z3 solver. See
[Run from source](../cli.md#run-from-source). From the repository root:

```sh
dotnet build tests/csharp -c Release
dotnet run -c Release --project src/DotNetProve -- \
  tests/csharp/bin/Release/net10.0/Specs.dll --only Sum
```

`--only Sum` checks the method with that name and leaves out the rest. Times
will vary.

```text
ok   Sum (nint 64): proved (with the contracts of Recursion::Sum) [380 ms]
```

"With the contracts of `Recursion::Sum`" says that the proof used the method's
own contract, as described above. Try `--only Forever` to see the failure. It
prints `ok` followed by `fails, as it must`, because the test expects to fail.

## Functions that call each other

Two functions can also be recursive together, when each one calls the other.
This is called **mutual recursion**. Here `even` and `odd` take turns:

```csharp
static bool Even(int n)
{
    Prove.Decreases(n);
    Contract.Requires(n >= 0);
    Contract.Ensures(Contract.Result<bool>() == (n % 2 == 0));
    return n == 0 || Odd(n - 1);
}

static bool Odd(int n)
{
    Prove.Decreases(n);
    Contract.Requires(n >= 0);
    Contract.Ensures(Contract.Result<bool>() == (n % 2 != 0));
    return n != 0 && Even(n - 1);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/fsharp/Induction.fs"
let rec even (n: int) =
    Prove.Decreases(int64 n)
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<bool>() = (n % 2 = 0))
    if n = 0 then true else odd (n - 1)
and odd (n: int) =
    Prove.Decreases(int64 n)
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<bool>() = (n % 2 <> 0))
    if n = 0 then false else even (n - 1)
```

`even 3` calls `odd 2`, which calls `even 1`, which calls `odd 0`. The measure
goes 3, 2, 1, 0.

Every call in the cycle must decrease the measure, so both functions need one.
Both can use `Prove.Decreases(int64 n)` because each passes `n - 1` to the other
when `n` is positive.

You can't hide a cycle by accident:

- The prover follows the chain of contracts even when part of it runs through an
  inline helper. That is a helper with no contract of its own, whose body is
  checked as part of the caller.
- It also does so when you check a single method with `--only`.

## F# list induction

The C# examples work with the same immutable lists. Reference `FSharp.Core`
and import `Microsoft.FSharp.Collections` to use `FSharpList<int>`. The
inference rules below describe F# compiler output.

Many F# functions work through a list: they handle the first element, then call
themselves on the rest. The length of the list gets smaller with each call, so
it makes a natural measure.

You can leave `Prove.Decreases` out when a recursive F# function has a contract
and exactly one immutable list parameter. The prover then uses the list length
as the measure automatically. This function copies a list, and its contract says
that every element stays in order:

```csharp
static FSharpList<int> Copy(FSharpList<int> xs)
{
    Contract.Ensures(Contract.Result<FSharpList<int>>().Equals(xs));
    if (xs.IsEmpty) return FSharpList<int>.Empty;
    return FSharpList<int>.Cons(xs.Head, Copy(xs.Tail));
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let rec copy (xs: int list) =
    Contract.Ensures(Contract.Result<int list>() = xs)
    match xs with
    | [] -> []
    | h :: t -> h :: copy t
```

The proof has the same two cases as the sum:

1. **The empty list.** `copy []` returns `[]`, which equals the input.
2. **A list with a first element.** Take `[5; 6]`, where `h` is 5 and `t` is
   `[6]`. The tail is shorter, so the proof can use `copy t = t`. Putting `h`
   back in front gives `h :: copy t = h :: t`, which is the original list.

This works for every supported length.

If the function has more than one list parameter, the prover doesn't choose
between them. Name the measure yourself, for example
`Prove.Decreases(int64 xs.Length)`. A measure you write always takes priority
over the automatic one.

### List helpers without a contract

Some small helpers need no contract at all. If a simple, pure recursive function
takes one list and returns an integer, the prover can try to prove that the
result equals the length of the list. Pure means that it only computes a result
and changes nothing else.

```csharp
static int Length(FSharpList<int> xs) =>
    xs.IsEmpty ? 0 : 1 + Length(xs.Tail);

[Prove]
static bool LengthCorrect(FSharpList<int> xs) => Length(xs) == xs.Length;
```

<div class="fs-alt"></div>

```fsharp
let rec length xs =
    match xs with
    | [] -> 0
    | _ :: tail -> 1 + length tail

[<Prove>]
let lengthCorrect (xs: int list) = length xs = xs.Length
```

The prover guesses that `length xs` equals `xs.Length`. It checks the guess for
an arbitrary list, about which it knows nothing, before using it anywhere. Here
the guess holds: the empty list gives 0, and each further element adds 1.

This works for functions made only of:

- simple pattern matches
- list reads
- integer addition or subtraction

If that check doesn't succeed, the prover falls back to ordinary inlining:
it works through the function's body at the call. For any property other than the
length, write an explicit contract.

See [Induction.fs](../../tests/fsharp/Induction.fs) for more examples, including
mutual recursion, accumulators and reversing a list twice.

## F# tail calls

You can skip this section unless an F# check is reported as skipped.

A **tail call** is a recursive call that is the very last thing a function does,
as in this function:

```csharp
static int Countdown(int n)
{
    Prove.Decreases(n);
    Contract.Requires(n >= 0);
    Contract.Ensures(Contract.Result<int>() == 0);
    return n == 0 ? 0 : Countdown(n - 1);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/fsharp/Induction.fs"
let rec countdown (n: int) =
    Prove.Decreases(int64 n)
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() = 0)
    if n = 0 then 0 else countdown (n - 1)
```

In an optimized build, the F# compiler can turn such a call into a loop. It
assigns the new arguments and jumps back to the start of the method. The prover
reads the compiled code, so it recognizes this shape. It still checks that the
new arguments meet the method's preconditions and that the measure decreases,
and only then uses the postcondition.

It recognizes unconditional jumps to the start of functions that are static and
not generic. A method can still be skipped, which leaves its claim unchecked, if
it has any of these:

- a local or argument whose address is taken
- a loop with `Prove.Invariant` or `Prove.Decreases` annotations
- a switch, an exception handler or a backward jump to an interior instruction
- a local that some path reads before assigning it in this invocation

A local can cross a branch. For example, [`countUnits`](../../tests/fsharp/Induction.fs)
binds `tail` before testing whether it is empty. Both the test and the recursive
call use that local. Every path to either read passes through the assignment,
so neither can pick up a value from the previous call.
