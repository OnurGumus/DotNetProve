# Get started

Can adding one make a number smaller? In about 15 minutes you'll find the
one input that breaks a C# or F# counter, fix it, and prove the fix for
**every nonnegative 32-bit integer**.

[Install](#install) · [Set up the project](../tutorial/index.md#set-up-a-scratch-project) · [Find the overflow](../tutorial/find-the-overflow.md) · [Fix the counter](../tutorial/fix-the-counter.md) · [Check two calls](../tutorial/write-a-spec.md)

## Install

Install the [.NET 10 SDK](https://dotnet.microsoft.com/download/dotnet/10.0)
or newer. Choose VS Code or the terminal for this example. Both include the
Z3 solver on Windows, macOS and Linux (x64 or Arm64, with a
[recent glibc](../cli.md#install-as-a-net-tool)). Elsewhere, put `z3` on your `PATH`.

| Where | Install |
| --- | --- |
| VS Code | The [DotNetProve extension](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove). It checks as you edit and marks the line that fails ([extension guide](../../vscode/README.md)). |
| A terminal or CI | The .NET tool: `dotnet tool install -g DotNetProve`, then `dotnet prove --help` to check it. To update it later, use `dotnet tool update -g DotNetProve`. |
| Claude Code or Codex | The .NET tool, then [set up your agent](../agents/index.md). The agent writes and runs the checks for you. |

## What you write

A **contract** says what a single call requires and promises. A **spec** is
a separate method marked `[Prove]` that can check several calls together.
You'll use both on the same counter.

DotNetProve reads the compiled DLL and asks [Z3](https://github.com/Z3Prover/z3)
whether any allowed input breaks the claim. Checking the DLL doesn't run
your code. Building a project runs its build steps, and replaying a failure
runs the code, so use those features only on projects you trust.

A proof covers only the inputs you allow and the [code the prover can model](../support.md).
If the result says `skipped` or `unknown`, the question remains open.
[Read a proof result](../concepts/proof-results.md) explains each verdict.

## Try a first proof

[Set up the counter project →](../tutorial/index.md)
