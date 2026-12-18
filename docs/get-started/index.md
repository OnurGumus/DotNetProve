# Get started

DotNetProve checks a claim about your C# or F# code for **every** input the
code allows, and when one input breaks the claim, it shows you that input.

A unit test of a discount calculation tries a few totals: 0, 100, 2,500. A proof
asks whether *any* allowed total can make the discount larger than the total.
If none can, the claim is **proved**. If one can, you get that total, called a
**counterexample**, and you can run the method with it to see the bug.

## What you write

You state the claim in your code, in one of two ways.

- A **contract** on the method: `Contract.Requires` says what callers must pass,
  `Contract.Ensures` what the method returns.
- A **spec** beside the code: a static method marked `[Prove]` that returns
  `true` when the claim holds (or, if it returns nothing, finishes without failing), like a unit test whose parameters cover every
  value. The attribute comes from a small file you copy into the project.

The compiler drops contract calls unless the build defines `CONTRACTS_FULL`.
The VS Code extension makes that build for you; on the command line you
[set it in the project](../tutorial/index.md#set-up-a-scratch-project), as the tutorial shows.

DotNetProve reads the compiled DLL and asks the
[Z3 solver](https://github.com/Z3Prover/z3) whether any input breaks the claim.
Checking doesn't execute your code. The VS Code extension and the agent
server do build your project, which runs its build steps, and replaying a
counterexample runs the code, so use them only on projects you trust.

A proof covers the inputs your contract or spec allows, and nothing outside
them. It also covers only the C# and F# that DotNetProve can model:
[Supported code](../support.md) lists it. When it can't decide, it says
`skipped` or `unknown`, and the claim stays unchecked; `error` means a
failure with no counterexample to show. Some results
are partial, such as `bounded` (checked up to a size limit):
[Read a proof result](../concepts/proof-results.md) lists them all.

## Install

You need the [.NET 10 SDK](https://dotnet.microsoft.com/download/dotnet/10.0)
or newer. Then pick where you'll check. Each comes with the prover and, on
Windows, macOS and Linux (x64 or Arm64, with a
[recent glibc](../cli.md#install-as-a-net-tool)), with Z3. Elsewhere, put `z3` on your
`PATH`.

| Where | Install |
| --- | --- |
| VS Code | The [DotNetProve extension](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove). It checks as you edit and marks the line that fails ([extension guide](../../vscode/README.md)). |
| A terminal or CI | The .NET tool: `dotnet tool install -g DotNetProve`, then `dotnet prove --help` to check it. To update it later, use `dotnet tool update -g DotNetProve`. |
| Claude Code or Codex | The .NET tool, then [set up your agent](../agents/index.md). The agent writes and runs the checks for you. |

## Try a first proof

The [tutorial](../tutorial/index.md) is the first proof: a one-line counter
whose promise fails for one `int`. You'll find that input, fix the code, then
write a spec. It takes about 15 minutes, in C# or F#.

[Start the tutorial →](../tutorial/index.md)

## Then check your own code

- [Read a proof result](../concepts/proof-results.md): what each status means.
- [Pick a task guide](../how-to/index.md): each one reproduces a real bug
  and fixes it.
- [Write a spec](../specs.md): every kind of check, with examples.
- [Ask an agent](../agents/prompts.md) to check a rule for you.
