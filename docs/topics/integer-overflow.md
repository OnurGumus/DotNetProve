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

### Full-width products

On managed .NET the prover recognizes the two 32-bit overloads of
[`Math.BigMul`](https://learn.microsoft.com/en-us/dotnet/api/system.math.bigmul).
Two `int` factors give a `long`. Two `uint` factors give a `ulong`.
The rule extends both operands before multiplying, including when the
call appears in an explicit loop invariant.

```csharp
long exact = Math.BigMul(x, y);
Prove.Assume(int.MinValue <= exact && exact <= int.MaxValue);
return unchecked(x * y) == exact;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Inside the product spec with two int inputs"
let exact = System.Math.BigMul(x, y)
Prove.Assume(int64 System.Int32.MinValue <= exact && exact <= int64 System.Int32.MaxValue)
int64 (x * y) = exact
```

In [Product of Array Except Self](../leetcode/product-of-array-except-self.md),
the problem supplies that bound for each multiplication. Without such a
guarantee, check the range in the code or prove it from the actual inputs.
Converting an already wrapped product to `long` cannot recover lost bits.
For example, multiplying 65,536 by itself gives 4,294,967,296, but the
unchecked 32-bit product is zero.

### Dividing a product

If a product fits in its type, dividing it by one factor gives the other. The prover
knows this rule when the operands are widened first, as in
[Division.cs](../../tests/csharp/Division.cs) and
[Numbers.fs](../../tests/fsharp/Numbers.fs):

```csharp
[Prove] static bool ProductDivided(int a, int b)
{
    Prove.Assume(b != 0);
    return (long)a * b / b == a;
}
```

<div class="fs-alt"></div>

```fsharp
[<Prove>]
let productDivided (a: int) (b: int) =
    Prove.Assume(b <> 0)
    int64 a * int64 b / int64 b = int64 a
```

With `unchecked(a * b) / b == a` the claim fails, because the 32-bit product can wrap
before the division. The prover also knows that `(a % m) * b` and `a * b` leave the
same remainder after division by `m`, again when neither product can wrap. Other
claims that multiply or divide two unknown numbers can still end as
`could not decide`. Limiting the inputs often helps.

### Comparing products in a loop

For nonnegative factors, increasing either one cannot decrease the
mathematical product. Check that both products fit before relying on this
rule for `int`. In [Container With Most Water](../leetcode/container-with-most-water.md),
the greatest width needs 17 bits and the greatest depth needs 14. Even
together they fit in the 31 non-sign bits. With `[NoOverflow]` the prover
can use [these bounds](../leetcode/prover-gaps.md#comparing-areas) to
compare the areas without expanding every multiplication.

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
