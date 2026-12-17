# C# proof example

Reuse existing markers if the project already defines them. Otherwise,
include `annotations/Prove.cs` once.
Use the file from the checkout matching your prover. For CLI 0.1.7,
use [Prove.cs from that release](https://github.com/OnurGumus/DotNetProve/blob/v0.1.7/annotations/Prove.cs).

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
