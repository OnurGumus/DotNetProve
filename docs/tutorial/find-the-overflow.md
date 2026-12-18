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

The two `Contract` lines are the method's **contract**:

- `Contract.Requires(n >= 0)` is a **precondition**: what a caller must pass.
  Here, zero or any positive `int`. DotNetProve only considers inputs that meet it.
- `Contract.Ensures(...)` is a **postcondition**: what the method promises to
  return. `Contract.Result<int>()` stands for the return value, so this promises
  a result greater than `n`.

## Predict the result

Try the calculation for 0 and for 42. What happens at the largest allowed
input, `int.MaxValue`?

Save the file and look at the `Contract.Ensures` line in VS Code, or
[build and run the CLI](index.md#check-in-vs-code-or-in-a-terminal).

![VS Code shows a failing postcondition for n = 2147483647.](../images/counter-overflow.png)

In a terminal, the result is one line per method (in F#, `next`; the time varies):

```text
FAIL Next (nint 64): breaks its Ensures (IL_0014) at Counter::Next when n = 2147483647 (0x7FFFFFFF) [138 ms]
```

- `FAIL` and `breaks its Ensures`: some allowed input makes the postcondition false.
- `when n = 2147483647`: that input. An input that breaks a check is called a
  **counterexample**. Call the method with it from a Debug build or a test run in Debug, and
  you'll see the wrong result yourself.
- `nint 64`: the check assumed a 64-bit process. Code that uses native-sized
  integers (`nint`, F# `nativeint`) can behave differently in a 32-bit one.

C# and F# don't check `int` arithmetic for overflow unless you ask them to, so
`2147483647 + 1` quietly wraps around to `-2147483648`, which is smaller than `n`.
The command exits with code 1, so a CI job running it fails.

## Decide what the method owes callers

There are two honest fixes. You could
[narrow the precondition](../../vscode/README.md#find-and-fix-the-overflow) to
`n < int.MaxValue`. That changes which calls are allowed, and every caller under
proof must then stay below the limit. Here, the counter must accept **every**
nonnegative `int`, including the one that failed, so the code has to change.

[Keep that promise and fix the counter →](fix-the-counter.md)
