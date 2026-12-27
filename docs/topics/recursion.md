# Prove a recursive function

A recursive function calls itself. How can you check that it's right for every
input, when each input leads to a different number of calls? This page shows how
to prove a recursive C# or F# function, how to show that it always stops, and
what F# lists let you leave out.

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
It can infer one for [a saved counter](#a-saved-counter) or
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

Many F# functions work through a list: they handle the first element, then call
themselves on the rest. The length of the list gets smaller with each call, so
it makes a natural measure.

You can leave `Prove.Decreases` out when a recursive F# function has a contract
and exactly one immutable list parameter. The prover then uses the list length
as the measure automatically. This function copies a list, and its contract says
that every element stays in order:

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
- a switch
- a local that is carried across basic blocks. A basic block is a run of
  compiled instructions with no jumps into or out of the middle.

## Backtracking with a shared buffer

Two checks follow a public C# or F# method through a recursive search and
compare the entire returned collection to the requested result. Use a
separate static Boolean spec with `[Prove, NoThrow, NoOverflow]` or
`[<Prove; NoThrow; NoOverflow>]`. See the [walkthroughs](../leetcode/proof-steps.md#backtracking)
for the implementations and the independent runtime oracles.

| Domain marker in `Prove.Assume` | Result marker to return | Guarantee |
| --- | --- | --- |
| `Prove.KeypadDigits(digits)` | `Prove.KeypadWords(digits, result)` | Zero to four digits from 2 through 9. Empty input yields no words. Otherwise each possible spelling occurs once in lexicographic order. |
| `Prove.DigitSumInput(k, n)` | `Prove.DigitSubsets(k, n, result)` | For sizes 2 through 9 and targets 1 through 60, each increasing selection of distinct digits 1 through 9 with that size and sum appears once. Each row has its own storage. |

Pass the public call directly as the last argument. For example, the
[C# specification](../../examples/algorithms/LetterCombinations/Proof.cs) uses
`Prove.KeypadWords(digits, new Solution().LetterCombinations(digits))`.
The [F# specification](../../examples/algorithms/CombinationSum/Proof.fs)
uses `Prove.DigitSubsets(k, n, Solution().CombinationSum3(k, n))`.

The reader checks optimized code for a fresh stateless receiver, a new
result list, a shared buffer and a static recursive helper. The helper
writes the next slot, visits its child and advances the choice by one.
The checker interprets the scalar mapping and pruning helpers symbolically.
For digit subsets it follows the choices to take or skip each digit from
the initial call. It checks the guard only along reachable paths and
requires every active scan to stop by 10. A scan that continues beyond
nine falls outside this proof rule.
At a leaf it recognizes the string constructor that copies a character
array or `AsSpan().ToArray()` over the full integer array. Assume sufficient
stack and allocation space and the usual framework copy and list semantics.
Keep helper boundaries visible in F# with `MethodImplOptions.NoInlining`.

These markers throw at runtime. Use them only in a proof build. The
reader supports the two search patterns above. An unsupported traversal
leaves the public result open even if the scalar helper proofs pass.
