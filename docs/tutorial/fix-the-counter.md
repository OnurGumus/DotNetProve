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

Try changing the last line to add two. The contract still holds. The
requirement that a counter advance by exactly one needs a stronger
postcondition. Replace the `Ensures` line with the one below.

```csharp
Contract.Ensures(Contract.Result<long>() == (long)n + 1);
```

<div class="fs-alt"></div>

```fsharp
Contract.Ensures(Contract.Result<int64>() = int64 n + 1L)
```

Check the version that adds two. Even zero breaks the new promise.
Restore the increment of one and check again. Now the exact result is
proved for the same range of inputs.

Next, [read a proof result](../concepts/proof-results.md) or
[write a spec for a discount calculation](../specs.md).
