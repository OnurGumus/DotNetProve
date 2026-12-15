# Get started

DotNetProve checks a claim about compiled C# or F# code. Give it a method
and a contract, and it looks for an input that breaks the promise.

## Try a first proof

Install the [.NET 10 SDK](https://dotnet.microsoft.com/download/dotnet/10.0)
or newer and the [VS Code extension](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove).
The [counter tutorial](../tutorial/index.md) starts with an empty project.
You'll find an integer overflow and fix it without excluding the failing input.

Already using the extension? See how to
[review a Quick Fix](../../vscode/README.md#verified-quick-fixes) or
[discover contracts](../../vscode/README.md#discover-contracts) in an existing project.

## Run a sample from source

With Git, the SDK and [Z3 on PATH](../cli.md#run-from-source), run these
commands in a terminal. Build only a checkout you trust.

```sh
git clone https://github.com/OnurGumus/DotNetProve.git
cd DotNetProve
dotnet build tests/csharp -c Release
dotnet run -c Release --project src/DotNetProve -- tests/csharp/bin/Release/net10.0/Specs.dll --only ShipmentRequiresPayment
```

Look for `proved` beside `ShipmentRequiresPayment`. Now replace
`ShipmentRequiresPayment` with `PaymentAlwaysShips`. Sending `Ship` before
`Pay` leaves the order paid but still waiting for shipment. The second
spec expects this failure. See how the [order workflow](../proofs.md#order-state-machines)
tracks payments across a sequence of commands.

## Check your own code

- [Write a spec](../specs.md) to check a rule such as a discount staying within the order total.
- [Choose a task guide](../how-to/index.md) for loops, workflows or concurrency.
- [Connect an MCP client](../mcp.md#connect-a-client) to work with a trusted project through an agent.
- [Read the result](../concepts/proof-results.md) to see what the check established.
