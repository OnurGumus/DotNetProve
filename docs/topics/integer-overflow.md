# Check for integer overflow

An `int` can't hold a number above 2,147,483,647. By default, C# and F# don't
complain when a calculation goes past that. The result wraps around, and a large
positive total turns negative. `[NoOverflow]` asks the prover whether any
allowed input can make that happen in a method.

## Mark a method

Use `[NoOverflow]` on a method or constructor, or `[<NoOverflow>]` on an F#
function. Copy the [C#](../../annotations/Prove.cs) or
[F#](../../annotations/Prove.fs) annotations into your project.

```csharp
[NoOverflow]
static int Total(int price, int quantity)
{
    Contract.Requires(price >= 0 && price <= 1_000_000);
    Contract.Requires(quantity >= 0 && quantity <= 2_000);
    return price * quantity;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<NoOverflow>]
let total (price: int) (quantity: int) =
    Contract.Requires(price >= 0 && price <= 1_000_000)
    Contract.Requires(quantity >= 0 && quantity <= 2_000)
    price * quantity
```

The attribute selects the method for checking on its own, so you don't need
`[Prove]` as well. It leaves the running program as it was: arithmetic that was
unchecked stays unchecked. [Run the check](../specs.md#run-the-check) as usual.

This example proves. The largest permitted total is
1,000,000 × 2,000 = 2,000,000,000, which fits in an `int`.

## What a failure looks like

Without the upper bounds, 46,341 × 46,341 is one possible failure. The
mathematical result is 2,147,488,281 and an unchecked `int` wraps to
−2,147,479,015. The C# tests check that exact pair of inputs in a method named
[`LargeTotal`](../../tests/csharp/NoOverflow.cs), and the message is:

```text
overflows (unchecked mul, Int32) at OverflowChecks::LargeTotal IL_001a when price = 46341 (0xB505), quantity = 46341 (0xB505)
```

It names the operation (`mul` is multiplication), the type and the inputs. For
your own method the prover may pick different numbers.

You have two ways to fix a failure like this:

- **Reject the inputs.** Add upper bounds, as in `Total`.
- **Accept them and use a wider type.** Widen an operand before you multiply:
  `(long)price * quantity`. Casting the product afterward, as in
  `(long)(price * quantity)`, leaves the overflow in place. The multiplication
  has already wrapped by the time the cast runs.

## What the check looks at

The prover checks each of these operations that the method can execute:

- integer addition, subtraction and multiplication
- negation (`-int.MinValue` doesn't fit in an `int`)
- conversions to a smaller integer type, such as `(byte)n`

It checks them in the compiled code it models (IL, the instructions in your
DLL), and intermediate results count too. In `(n + 1) / 2`, the sum can overflow
even though the final result would be small.

### Restricting the inputs

A `Contract.Requires`, or a `Prove.Assume` at the start of the method, can
restrict the inputs. An assumption that comes later can't erase a failure that
happened before it.

### Helper methods

If the prover reads a helper's code as part of the method (inline), it checks
the helper's arithmetic too.

A helper used through its contract must also promise `[NoOverflow]`. The prover
verifies that promise separately. Without it you see a message such as
`calls OverflowChecks::OtherTotal, whose contract doesn't say [NoOverflow]`.

### Checked arithmetic and exceptions

`NoOverflow` asks whether the arithmetic overflows. It doesn't matter what the
method does about it afterward. If a checked operation, a conversion or a signed
division (such as `int.MinValue / -1`) overflows, the check fails even when you:

- catch the overflow in the method
- allow `OverflowException` in a [`Throws`](exceptions.md#allowing-specific-exceptions) list

An explicit `throw new OverflowException()` alone doesn't count as numeric
overflow.

### Native integers

`nint` and `nuint` are 32 or 64 bits wide depending on the process. Use
`--widths 32,64` to check both targets.

## Limits

### What the check leaves out

The mark does not check:

- bits discarded by shifts
- pointer arithmetic
- floating-point rounding
- operations optimized away by the compiler

### Signed or unsigned

You can skip this section unless a warning about overflow surprises you.

Unchecked compiled code uses the same instruction for signed and unsigned
addition, subtraction and multiplication. The checker has to work out which one
you meant. It looks at the types of the operands and at where the result is
directly stored or returned.

- When the types conflict or none are known, it checks both interpretations.
  This can produce conservative warnings, about an overflow that can't
  happen in the interpretation you meant.
- A cast between types of the same width can disappear during compilation. A
  proof therefore covers the interpretation inferred from the compiled code.

Use explicit `checked` arithmetic where the interpretation in your source matters.
