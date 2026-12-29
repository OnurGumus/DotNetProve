# Check a stock import

<a id="check-an-f-computation-expression"></a>

A warehouse accepts a count of zero and rejects every negative count.
A validation bug lets one negative value through. C# returns a nullable
count and stops on `null`. F# uses a custom `result { ... }` computation
expression and stops on `Error`.

In F#, the code after `let!` runs only when validation succeeds, so there are two places
to check. This guide first checks what reaches the code after `let!`, then checks
the result returned to the caller.

## Write the workflow and its checks

Create a [proof project](index.md#set-up-a-proof-project) named
`Specs` beside your DotNetProve checkout. Keep `CONTRACTS_FULL` enabled
so the compiler includes `Contract.Assert`. Replace `Class1.cs` or `Library.fs`
with the following code.

```csharp
using System.Diagnostics.Contracts;

static class Stock
{
    static int? validate(int count) => count < -1 ? null : count;

    static int? importCount(int count)
    {
        if (validate(count) is not int accepted) return null;
        Contract.Assert(accepted >= 0);
        return accepted;
    }

    [Prove]
    static bool importPolicy(int count)
    {
        var actual = importCount(count);
        return count < 0 ? actual is null : actual == count;
    }
}
```

<div class="fs-alt"></div>

```fsharp
module Stock

open System.Diagnostics.Contracts

type ResultBuilder() =
    member _.Return value = Ok value
    member _.Bind(input, next) =
        match input with
        | Ok value -> next value
        | Error reason -> Error reason

let result = ResultBuilder()

let validate count =
    if count < -1 then Error "negative" else Ok count

let importCount count =
    result {
        let! accepted = validate count
        Contract.Assert(accepted >= 0)
        return accepted
    }

[<Prove>]
let importPolicy (count: int) =
    let actual = importCount count
    if count < 0 then actual = Error "negative"
    else actual = Ok count
```

`ResultBuilder` gives `result { ... }` its meaning. F# turns each `let!` into a call
to `Bind`, which passes an `Ok` value on and stops at an `Error`.

`Contract.Assert(accepted >= 0)` asks DotNetProve to check that **every
count that gets past validation is nonnegative**. The assertion runs
only when `validate` accepts the input. Here are the F# results.

| Input | What `validate` returns | What happens at the assertion |
| --- | --- | --- |
| `-2` | `Error "negative"` | `Bind` returns the error before reaching the assertion. |
| `-1` | `Ok -1` | The assertion fails because `-1 >= 0` is false. |
| `0` | `Ok 0` | The assertion passes and `importCount` returns `Ok 0`. |

The spec `importPolicy` also checks what `importCount` returns to its
caller. If `validate` rejected every count, the assertion would never
run. `importPolicy` would still catch the rejection of zero.

## Find the bad count

From `Specs`, run the prover from your checkout with Z3, the solver it uses, on
your path. [Run from source](../cli.md#run-from-source) explains the setup. If you
installed the tool, write `dotnet prove` in place of `dotnet run` through the last
`--`.

```sh
dotnet build -c Release
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only importPolicy
```

Look for `fails a Contract.Assert` and `count = -1`. The C# assertion is in
`importCount`. F# reports the generated method shown here.

```text
FAIL importPolicy (nint 64): fails a Contract.Assert at Stock/importCount@20::Invoke IL_0007 when count = -1 (0xFFFFFFFF)
       returns false at Stock::importPolicy when count = -1 (0xFFFFFFFF)
```

The comparison `-1 < -1` is false, so `validate` accepts the count. Both checks
notice. The first line is the assertion inside the workflow. The second is the
spec, which expected a refusal for a negative count.

### Why the report names `Invoke`

F# compiles the code after `let!` into a function called a continuation, meaning
"what to do next". The builder receives that function as `next`. When `Bind` sees
`Ok -1`, it calls `next -1`. The assertion fails inside the generated function's
`Invoke` method.

## Repair the validation rule

Change the comparison in `validate` and run both commands again.

```diff
-    static int? validate(int count) => count < -1 ? null : count;
+    static int? validate(int count) => count < 0 ? null : count;
```

<div class="fs-alt"></div>

```diff
-    if count < -1 then Error "negative" else Ok count
+    if count < 0 then Error "negative" else Ok count
```

Expect `proved`. The proof now covers every `int` count. Negative counts return
the expected error, and zero and positive counts come back unchanged.

Keep the assertion as an assertion. `Contract.Assert` asks the prover to check a
condition, while `Prove.Assume` tells it to take the condition for granted.
Replacing the assertion with `Prove.Assume(accepted >= 0)` would remove the
failing path from consideration and hide the original bug.

## Use your own builder

- Keep the builder and its helpers available to the prover.
- Use an assertion for a condition that must hold inside the workflow and a
  Boolean spec for the result visible to callers.
- For a workflow with several `let!` steps, check which error should win when more
  than one step could fail.

The prover reads the compiled methods, including non-inlined callbacks.
An unknown function supplied as a spec input leaves the proof open, because there
is no code to read. See
[function and builder support](../reference/fsharp.md#f-functions-and-computation-expressions)
for the limits and [the tests](../../tests/functions-fsharp/Specs.fs) for
examples using `Delay`, `Run`, `return!` and `option`.
