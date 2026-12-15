# Find the overflow

In the [scratch project](index.md#set-up-a-scratch-project), replace
`Class1.cs` or `Library.fs` with the example for your language.

```csharp
using System.Diagnostics.Contracts;

public static class Counter
{
    public static int Next(int n)
    {
        Contract.Requires(n >= 0);
        Contract.Ensures(Contract.Result<int>() > n);
        return n + 1;
    }
}
```

<div class="fs-alt"></div>

```fsharp
module Counter

open System.Diagnostics.Contracts

let next (n: int) =
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() > n)
    n + 1
```

## Predict the result

`Requires` admits zero and every positive 32-bit integer. `Ensures` promises
that the return value exceeds the input. Try the calculation for 0 and 42.
What happens at the largest allowed input?

Save the file and check the result above the method, or
[build and run the CLI](index.md#follow-along-in-a-terminal).

![VS Code shows a failing postcondition for n = 2147483647.](../images/counter-overflow.png)

In the default unchecked build, the input `2147483647` makes the sum wrap
to `-2147483648`. The CLI exits with code 1. The counterexample gives you
a concrete way to reproduce the failure.

## Decide what the API owes callers

If a caller must always leave space for the next value, you can
[require an upper bound](../../vscode/README.md#find-and-fix-the-overflow).
That changes which calls are legal. Here the counter must accept **every**
nonnegative 32-bit integer, including the one that failed.

[Keep that promise and fix the counter →](fix-the-counter.md)
