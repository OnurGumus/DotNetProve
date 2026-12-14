# C# proof example

Include [Prove.cs](https://github.com/OnurGumus/DotNetProve/blob/main/annotations/Prove.cs)
from the matching DotNetProve checkout in the project once. If the project
already defines the markers, reuse them.

Suppose the discount is 20% of a nonnegative total in cents, rounded down.
Checking only the bounds would let an implementation that always returns
zero pass. Specify the rounding rule independently with wider arithmetic.

```csharp
public static class Pricing
{
    public static int Discount(int total) => total / 5;

    [Prove]
    static bool DiscountRoundsDown(int total)
    {
        Prove.Assume(total >= 0);
        long amount = Discount(total);
        return 5 * amount <= total && total < 5 * (amount + 1);
    }
}
```

Build and check `--only DiscountRoundsDown`. In an unchecked build, replacing
`total / 5` with `total * 20 / 100` breaks the property. For example,
`total = 107374183` overflows the intermediate multiplication. Keep that
input in scope when fixing the implementation.
