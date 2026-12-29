# Check a rounding rule

A shop gives customers 20% off, rounded down to a whole cent. The code looks
right and stays within budget, yet some customers get less than they are owed.
This guide shows how to write a check that notices the missing cents.

The obvious check is that the discount stays between zero and the total. That
check is too weak. It would accept a store that never gives anyone a discount.

## Describe the answer independently

A useful spec says what the right answer is without repeating the calculation.
Amounts are nonnegative whole cents, and 20% is one fifth. So a discount of `d`
cents is right when both of these hold:

- **It isn't too large.** Five times `d` is at most the total.
- **It isn't too small.** Five times the **next** cent, `d + 1`, is more than the
  total.

For example, totals from 35 through 39 all earn 7 cents. At 40 the discount
becomes 8.

In a [proof project](index.md#set-up-a-proof-project), replace
`Class1.cs` or `Library.fs` with this file. The implementation tries to avoid overflow, a result too big for
an `int`, by dividing first.

```csharp
public static class Pricing
{
    public static int Discount(int total) => total / 100 * 20;

    [Prove]
    static bool DiscountRoundsDown(int total)
    {
        Prove.Assume(total >= 0);
        long discount = Discount(total);
        return 5 * discount <= total && total < 5 * (discount + 1);
    }
}
```

<div class="fs-alt"></div>

```fsharp
module Pricing

let Discount (total: int) = total / 100 * 20

[<Prove>]
let DiscountRoundsDown (total: int) =
    Prove.Assume(total >= 0)
    let discount = int64 (Discount total)
    5L * discount <= int64 total && int64 total < 5L * (discount + 1L)
```

The last line of the spec is the two rules above, joined with `&&`. Two other
details matter:

- `Prove.Assume(total >= 0)` limits the check to totals that aren't negative.
  That limit comes from the checkout policy. If refunds use this API, decide how
  to round negative amounts before including them.
- `discount` is a `long` (`int64` in F#), which holds much larger numbers than an `int`. Even a
  faulty `int` result can then be multiplied by five safely.

## Find where cents disappear

Build the project, then check the spec. `--only` picks one spec by name.

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only DiscountRoundsDown
```

Expect a counterexample, with the words `returns false`, and exit code 1. Your
total may differ from this one:

```text
FAIL DiscountRoundsDown (nint 64): returns false at Pricing::DiscountRoundsDown when total = 1216348160 (0x48800000)
```

The number in brackets is the same total in hexadecimal. To see what went
wrong, put the reported total into each half of the rule. A failure on the left
means the discount is too large. A failure on the right means the customer
earned at least one more cent.

A small total is easier to follow, so try 39 by hand:

1. `39 / 100` is integer division, which drops the remainder. It gives 0.
2. `0 * 20` is 0, so `Discount` returns 0.
3. The left half asks whether `5 * 0` is at most 39. It is.
4. The right half asks whether 39 is less than `5 * 1`. It isn't, so the spec
   returns `false`.

The customer should have received 7 cents.

### Run the counterexample

So far the prover has only read the compiled code. If you trust the project and
its dependencies, you can also [replay](../topics/replay.md) the reported input.
This executes the compiled code with your permissions.

```sh
dotnet prove bin/Release/net10.0/Specs.dll --only DiscountRoundsDown --replay
```

Look for `replay #1 confirmed (returned false)`. This means the compiled
spec also failed on that input. The command still exits with code 1.

## Keep the whole input range

Multiplying first, as in `total * 20 / 100`, would introduce a different bug. At
107,374,183 cents, multiplication by 20 exceeds `int.MaxValue`. Reduce the
fraction 20/100 to 1/5 before doing any arithmetic. Then there is one division
and nothing to overflow.

```diff
-    public static int Discount(int total) => total / 100 * 20;
+    public static int Discount(int total) => total / 5;
```

<div class="fs-alt"></div>

```diff
-let Discount (total: int) = total / 100 * 20
+let Discount (total: int) = total / 5
```

Rebuild and rerun `dotnet prove bin/Release/net10.0/Specs.dll --only DiscountRoundsDown`.
Expect the spec to report `proved`:

```text
ok   DiscountRoundsDown (nint 64): proved
```

For 39 cents, `39 / 5` is 7. Five times 7 is 35, which is at most 39, and five
times 8 is 40, which is more than 39. Both halves hold. The proof says the same
for every nonnegative `int`, including zero, partial dollars and `int.MaxValue`.

Be careful with assumptions here. Adding one that totals are multiples of 100
would have made the original code pass and hidden the mistake.

## Use this for your own rounding rule

Identify the point at which the policy rounds. Two separate 4-cent items each
earn zero if rounded per item. A single 8-cent order earns one cent if rounded
after summing. Call the method at the level where your policy applies.

If you are only rewriting a calculation and already trust the old version, you
can also [compare both results](../topics/compare-implementations.md).
