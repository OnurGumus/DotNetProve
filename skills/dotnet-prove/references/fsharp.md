# F# proof example

Before files that use the markers, include `annotations/Prove.fs` once.
Use the file from the checkout matching your prover. For CLI 0.1.6,
use [Prove.fs from that release](https://github.com/OnurGumus/DotNetProve/blob/v0.1.6/annotations/Prove.fs).

Keep its `namespace global` and `NoInlining` annotations so the prover can
recognize `Prove.Assume` in the compiled IL.

```xml
<ItemGroup>
  <Compile Include="Prove.fs" />
  <Compile Include="Pricing.fs" />
</ItemGroup>
```

Suppose the discount is 20% of a nonnegative total in cents, rounded down.
Checking only the bounds would let a constant zero pass. Use explicit
integer types and express the rounding rule in wider arithmetic.

```fsharp
module Pricing

let discount (total: int) = total / 5

[<Prove>]
let discountRoundsDown (total: int) =
    Prove.Assume(total >= 0)
    let amount = int64 (discount total)
    5L * amount <= int64 total && int64 total < 5L * (amount + 1L)
```

Build and check `--only discountRoundsDown` with that exact capitalization.
In an unchecked build, replacing `total / 5` with `total * 20 / 100` breaks the
property at `total = 107374183` because the product overflows. Fix the
calculation while preserving the input domain.
