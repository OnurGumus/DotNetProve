# Compare two implementations

You replaced a clear piece of code with a faster one. Does the new version
return the same answer for every input? Tests compare the two on the inputs you
picked. `EquivalentTo` compares them on every input the new version accepts.

## Compare a method with a reference

Keep the old version next to the new one. Mark the new one with `EquivalentTo`
and give the name of the old one, the **reference**. Both must be in the same
type or F# module. Here, a bit shift replaces a division by two:

```csharp
static class Halves
{
    static int Half(int x) => x / 2;

    [EquivalentTo(nameof(Half))]
    static int Shift(int x) => x >> 1;
}
```

<div class="fs-alt"></div>

```fsharp
module Halves

let half (x: int) = x / 2

[<EquivalentTo(nameof half)>]
let shift (x: int) = x >>> 1
```

Your project needs the latest [C#](../../annotations/Prove.cs) or
[F#](../../annotations/Prove.fs) annotations.
[Run the check](../specs.md#run-the-check) as you would for a spec. This one
fails, and the report shows the input and both results. For the C# version in
the [test project](../../tests/equivalence/Specs.cs), the line is:

```text
FAIL Shift (nint 64): differs from Equivalence::Half (returned -1, reference returned 0) at Equivalence::Shift when x = -1 (0xFFFFFFFF)
```

At `x = -1`, the shift returns `-1` and division returns `0`. Division rounds
toward zero, and the shift rounds down. The two agree on every nonnegative
number and every even negative number, so a test with `x = 10` or `x = -4` would
pass.

There are two ways to fix this. Which one is right depends on whether negative
inputs matter to you.

### Fix the code

To keep the behavior of division for negative odd numbers, add one before you
shift a negative number:

- In C#, use `(x < 0 ? x + 1 : x) >> 1`.
- In F#, use `(if x < 0 then x + 1 else x) >>> 1`.

At `x = -1` this shifts 0 and returns 0, the same as division.

### Limit the inputs

If the API only accepts nonnegative inputs, state that requirement on the
annotated method. The original shift then proves for the allowed inputs.

```csharp
[EquivalentTo(nameof(Half))]
static int NonNegative(int x)
{
    Contract.Requires(x >= 0);
    return x >> 1;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses half from the first example"
open System.Diagnostics.Contracts

[<EquivalentTo(nameof half)>]
let nonNegative (x: int) =
    Contract.Requires(x >= 0)
    x >>> 1
```

```text
ok   NonNegative (nint 64): proved (equivalent to Half)
```

## Rules for the two methods

- Both must be static and non-generic, with identical parameter and return
  types. If the name has several overloads, the checker picks the one with the
  matching signature.
- The types can be integers up to 64 bits, native integers, `char` or `bool`.
- F# module functions compile to static methods, so they qualify. If the
  compiled name differs from the name in the source, use the compiled name.
- Neither may have side effects. DotNetProve checks
  [purity](side-effects.md#checking-purity) on both bodies.

## What counts as the same

DotNetProve compares the results of the two methods on the same inputs.

- **Booleans.** Two Boolean methods agree when they return the same value.
  If both return `false`, the check passes for that input.
- **Exceptions.** An exception that an allowed input can reach fails the check,
  even if both methods would throw.
- **Overflow.** Equality follows the compiled arithmetic. If both methods wrap
  around to the same number, they agree. Add [`NoOverflow`](integer-overflow.md)
  to check the annotated implementation for overflow as well.

## Which inputs are compared

The annotated method decides. Its `Contract.Requires` calls and the assumptions
at its start define the input range.

The reference must accept that whole range. Its own preconditions and
assumptions can't hide a difference. For example, if the reference requires
`n != 0` and the annotated method accepts 0, the check fails:

```text
FAIL Wider (nint 64): breaks the Requires of Equivalence::Restricted in [EquivalentTo] at Equivalence::Restricted IL_0004 when n = 0 (0x0)
```

If the conditions on the annotated method contradict each other, no input is
left to compare, and [the proof fails](spec-strength.md#checking-for-vacuous-proofs).

## When the result is inconclusive

Suppose both methods call a helper that has a contract. The prover then relies
on what the contract promises, and doesn't look at the helper's code. If the
contract promises too little, two calls to the same helper may be allowed to
return different results. A loop invariant can leave the same kind of gap.

A mismatch that depends on such a gap may not be real, so the result can be
inconclusive. The report then reads `skipped: contracts or loop invariants allow
different results for the same arguments`. Strengthen the helper's
postcondition (its `Ensures`) or the loop invariant before you treat the
difference as a counterexample.

The [self-checks](../self-verification.md#equivalence) show three comparisons
used in DotNetProve itself.
