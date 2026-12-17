# Check a rounding rule

A customer gets 20% off a nonnegative total in cents. Round the discount
down to a whole cent. A check that the discount stays between zero and the
total would accept a store that never gives anyone a discount.

## Describe the answer independently

For a discount of `d` cents, the total must cover five times `d`. It must
also fall short of five times the **next** cent. For example, totals from
35 through 39 all earn 7 cents. At 40 the discount becomes 8.

In a [C# proof project](index.md#set-up-a-proof-project), replace `Class1.cs`
with this file. The implementation tries to avoid overflow by dividing first.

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

The assumption comes from the checkout policy. If refunds use this API,
decide how to round negative amounts before including them. The spec uses
`long` so even a faulty `int` result can be multiplied by five safely.

## Find where cents disappear

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only DiscountRoundsDown
```

Expect a `returns false` counterexample and exit code 1. Substitute the
reported total into each inequality. A failure on the left means the
discount is too large. A failure on the right means the customer earned
at least one more cent.

Try 39 by hand. Integer division by 100 gives zero, so the implementation
returns zero. The second inequality asks whether 39 is less than 5.
If you trust the project and its dependencies, you can also
[replay](../cli.md#replay-counterexamples) the reported input. This executes
the compiled code with your permissions.

```sh
dotnet prove bin/Release/net10.0/Specs.dll --only DiscountRoundsDown --replay
```

Look for `replay #1 confirmed (returned false)`. This means the compiled
spec also failed on that input. The command still exits with code 1.

## Keep the whole input range

Multiplying first would introduce a different bug. At 107,374,183 cents,
multiplication by 20 exceeds `int.MaxValue`. Reduce the fraction 20/100 to
1/5 before doing any arithmetic.

```diff
-    public static int Discount(int total) => total / 100 * 20;
+    public static int Discount(int total) => total / 5;
```

Rebuild and rerun `dotnet prove bin/Release/net10.0/Specs.dll --only DiscountRoundsDown`. Expect the spec to
report `proved`. The spec still covers zero, partial dollars and
`int.MaxValue`. Adding an assumption that totals are multiples of 100
would have hidden the original mistake.

When adapting the spec, identify the point at which the policy rounds.
Two separate 4-cent items each earn zero if rounded per item. A single
8-cent order earns one cent if rounded after summing. Call the method at
the level where your policy applies. For a pure rewrite with an established
reference implementation, you can also [compare both results](../specs.md#comparing-two-implementations).
