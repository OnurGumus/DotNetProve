# Get started

Install the [.NET 10 SDK](https://dotnet.microsoft.com/download/dotnet/10.0)
or newer. You can check C# or F# code in a terminal, in VS Code or with an [AI agent](../agents/index.md).
You can use all three without cloning DotNetProve.

## Install the .NET tool

Install [DotNetProve from NuGet](https://www.nuget.org/packages/DotNetProve)
and check that the command is available.

```sh
dotnet tool install -g DotNetProve
dotnet prove --help
```

The packages for Windows, macOS and Linux on x64 and Arm64 include Z3.
If you already have the tool, use `dotnet tool update -g DotNetProve`.

## Try a first proof

Can adding one make a number smaller? Create a class library in an empty
directory. Choose one language.

| Language | Command | File to replace |
| --- | --- | --- |
| C# | `dotnet new classlib -n Counter -f net10.0` | `Counter/Class1.cs` |
| F# | `dotnet new classlib -lang F# -n Counter -f net10.0` | `Counter/Library.fs` |

Replace the file with the [counter example](../tutorial/find-the-overflow.md).
Enable nullable checking and keep the contract calls for this build.
Then run the installed tool on the resulting assembly.

```sh
cd Counter
dotnet build -c Release -p:Nullable=enable -p:DefineConstants=CONTRACTS_FULL
dotnet prove bin/Release/net10.0/Counter.dll
```

Expect a failure at `n = 2147483647`. Adding one wraps to `-2147483648` in
the default unchecked build. [Fix the counter](../tutorial/fix-the-counter.md)
and repeat the last two commands. The result should now say `proved`.

## Use VS Code

The [VS Code extension](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove)
includes the prover and Z3 and enables contracts in a separate build.
Open the project folder and save the [counter example](../tutorial/find-the-overflow.md)
to see the failing input beside the contract. You can also
[review a Quick Fix](../../vscode/README.md#verified-quick-fixes) or
[discover contracts](../../vscode/README.md#discover-contracts).

## Use an AI agent

[Set up Codex](../agents/codex.md) or [Claude Code](../agents/claude-code.md).
The skill guides the agent through writing a spec. The MCP server lets it
[check a public method](../agents/index.md#try-a-temporary-proof) without
adding a proof project to your repository.

## Check your own code

- [Set up nullable checking and write a spec](../specs.md#set-up-contracts).
- [Choose a task guide](../how-to/index.md) for loops, workflows or concurrency.
- [Choose CLI switches](../how-to/cli-cookbook.md) or [investigate an unexpected result](../how-to/troubleshooting.md).
- [Read the result](../concepts/proof-results.md) to see what the check established.

For features that have yet to reach NuGet, [run from source](../cli.md#run-from-source).
