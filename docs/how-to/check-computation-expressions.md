# Check an F# computation expression

A warehouse accepts a count of zero and rejects every negative count.
Its import workflow uses a custom `result { ... }` builder. A validation
bug lets one negative value through. Find it by checking what reaches
the code after `let!`, then check the result returned to the caller.

## Write the workflow and its checks

Create an [F# proof project](index.md#set-up-a-proof-project) named
`Specs` beside your DotNetProve checkout. Keep `CONTRACTS_FULL` enabled
so the compiler includes `Contract.Assert`. Replace `Specs/Library.fs`
with the following code.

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

The compiler passes the code after `let!` to `Bind` as the function
`next`. This function is called a continuation. In this builder the
`Error` branch returns immediately. The assertion runs only when
`validate` returns `Ok`.

The outer check covers both branches. It also catches a builder that
rejects every count, even though that builder never reaches the assertion.

## Find the bad count

From `Specs`, run the prover from your checkout with Z3 on your path.

```sh
dotnet build -c Release
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only importPolicy
```

Look for `fails a Contract.Assert` and `count = -1`. The failure may point
to a generated method named `Invoke`. That is where F# put the continuation.
For this input, `validate` returns `Ok -1`, so `Bind` calls `next -1`.
The assertion catches the negative count.

## Repair the validation rule

Change the comparison in `validate` and run both commands again.

```diff
-    if count < -1 then Error "negative" else Ok count
+    if count < 0 then Error "negative" else Ok count
```

The proof now covers every `int` count. Negative counts return the expected
error, and zero and positive counts come back unchanged. Replacing the
assertion with `Prove.Assume(accepted >= 0)` would remove the failing path
from consideration and hide the original bug.

## Use your own builder

Keep the builder and its helpers available to the prover. Use an assertion
for a condition that must hold inside the workflow and a Boolean spec for
the result visible to callers. For a workflow with several `let!` steps,
check which error should win when more than one step could fail.

The prover reads the compiled methods, including non-inlined callbacks.
An unknown function supplied as a spec input leaves the proof open. See
[function and builder support](../support.md#f-functions-and-computation-expressions)
for the limits and [the tests](../../tests/functions-fsharp/Specs.fs) for
examples using `Delay`, `Run`, `return!` and `option`.
