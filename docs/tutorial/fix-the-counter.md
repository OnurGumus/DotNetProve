# Fix the counter

The largest possible answer is 2147483648. A signed 64-bit result can hold
it. Convert the input before adding one. A conversion after the addition
would preserve the wrapped value.

Replace the [failing example](find-the-overflow.md) with this version.
Keep the same precondition and the promise that the result is larger.

```csharp
using System.Diagnostics.Contracts;

public static class Counter
{
    public static long Next(int n)
    {
        Contract.Requires(n >= 0);
        Contract.Ensures(Contract.Result<long>() > n);
        return (long)n + 1;
    }
}
```

<div class="fs-alt"></div>

```fsharp
module Counter

open System.Diagnostics.Contracts

let next (n: int) =
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int64>() > int64 n)
    int64 n + 1L
```

[Check again](index.md#follow-along-in-a-terminal). Look for a **proved**
result on `Next` or `next`. The proof covers inputs from 0 through 2147483647.
The return type changed, so callers that store the result also need room
for a 64-bit value.

## Would adding two pass?

Change only the calculation in `Next` or `next`. Use `return (long)n + 2;`
in C# or `int64 n + 2L` in F#. Rebuild and check again. The proof still
passes because adding two also gives a result greater than `n`.

Keep the calculation that adds two. Replace only the `Ensures` line
so the contract requires an increment of exactly one.

```csharp
Contract.Ensures(Contract.Result<long>() == (long)n + 1);
```

<div class="fs-alt"></div>

```fsharp
Contract.Ensures(Contract.Result<int64>() = int64 n + 1L)
```

Rebuild and run the prover. At `n = 0`, the method returns 2 and the
contract requires 1. Restore `+ 1` in C# or `+ 1L` in F# and keep the
equality in `Ensures`. Rebuild and check again. DotNetProve now proves
the exact result for every nonnegative 32-bit input.

Next, [read a proof result](../concepts/proof-results.md) or
[write a spec for a discount calculation](../specs.md).
