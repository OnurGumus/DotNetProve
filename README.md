# DotNetProve

**Prove a property of your C# or F# code for every allowed input, or see an input that breaks it.**

[Documentation](https://onurgumus.github.io/DotNetProve/) · [Get started](https://onurgumus.github.io/DotNetProve/get-started/index.html) · [Guides](https://onurgumus.github.io/DotNetProve/how-to/index.html) · [LeetCode proofs](docs/leetcode/index.md) · [AI agents](https://onurgumus.github.io/DotNetProve/agents/index.html) · [Reference](https://onurgumus.github.io/DotNetProve/reference/index.html)

Can `n + 1` be smaller than `n`? The [VS Code extension](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove) finds the one `int` that makes it happen.

![DotNetProve in VS Code underlines Contract.Ensures and reports “Fails when n = 2147483647”.](docs/images/counter-overflow.png)

At `int.MaxValue`, adding one wraps to `-2147483648` in unchecked arithmetic.
If callers must leave room for one more increment, say so in the contract.

```diff
- Contract.Requires(n >= 0);
+ Contract.Requires(n >= 0 & n < int.MaxValue);
```

DotNetProve now proves `Next(n) > n` for every allowed input. Callers under proof must respect the new limit.

<details>
<summary>See the passing check in VS Code</summary>

![The upper bound excludes int.MaxValue. The red underline and inline failure are gone.](docs/images/counter-proved.png)

The gray `//` comment records the earlier failure. The red diagnostic has cleared.

</details>

If the preconditions rule out every input, DotNetProve [flags the vacuous proof](https://onurgumus.github.io/DotNetProve/topics/spec-strength.html#checking-for-vacuous-proofs).

## VS Code extension

1. Install the [.NET 10 SDK](https://dotnet.microsoft.com/download/dotnet/10.0) or newer and [DotNetProve for VS Code](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove). The extension includes the prover and Z3.
2. Open a trusted folder containing an SDK-style `.csproj` or `.fsproj`.
3. Paste the [C#](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove#c) or [F#](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove#f) counter example into a source file in the project and save it.

In an unchecked build, you'll see **Fails when n = 2147483647** beside `Contract.Ensures`.
[Tighten the precondition](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove#find-and-fix-the-overflow) and pause typing.
DotNetProve checks unsaved edits automatically. Click the proof result above the method to see the details.

Follow a [failed transfer through the source expressions](https://onurgumus.github.io/DotNetProve/how-to/check-withdrawals.html#read-the-failing-path-in-vs-code)
and turn the counterexample into a managed F# regression test. The walkthrough
includes instructions for features on the main branch.

See the [extension guide](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove) for verified Quick Fixes, contract hovers and settings.

## Command line

Install the [.NET tool](https://onurgumus.github.io/DotNetProve/reference/cli.html#install-as-a.net-tool) from NuGet with the .NET 10 SDK or newer.

```sh
dotnet tool install -g DotNetProve
dotnet prove --help
```

[Try a first proof](https://onurgumus.github.io/DotNetProve/get-started/index.html#try-a-first-proof) in a new C# or F# project.

For proof attributes such as `Prove` and `NoThrow`, add
[`DotNetProve.Annotations`](https://www.nuget.org/packages/DotNetProve.Annotations)
with `PrivateAssets="all"` and the same version as the tool. It includes the
C# or F# source automatically, with no extra runtime assembly. If you already
have a local `Prove.cs` or `Prove.fs`, keep it or replace it with the package.
[See the project file setup](https://onurgumus.github.io/DotNetProve/how-to/specs.html#nuget-packages-for-c-and-f).

- **[CLI cookbook](https://onurgumus.github.io/DotNetProve/how-to/cli-cookbook.html)** — Choose switches for a task or [troubleshoot a result](https://onurgumus.github.io/DotNetProve/how-to/troubleshooting.html).
- **[Run from source](https://onurgumus.github.io/DotNetProve/reference/cli.html#run-from-source)** — Prove [quicksort](https://onurgumus.github.io/DotNetProve/how-to/examples.html#c-quicksort) or [replay a counterexample](https://onurgumus.github.io/DotNetProve/topics/replay.html) in .NET.
- **[Catch a self-approved expense](examples/expenses/README.md)** — Find the four commands that let someone approve their own expense, then prove the one-line fix.
- **[Try the 75 LeetCode proofs](docs/leetcode/index.md#run-a-proof)** — Run `dotnet prove example MergeAlternately` in C# and F#. Add `--mistake` to see what goes wrong when both letters come from the same word.
- **[Approve external contracts](docs/topics/assumptions.md#approve-external-contracts)** — Review an `IConfiguration` getter once, share the approval across callers and enforce the policy in CI with `--require-trusted`.
- **[Model a dependency](https://onurgumus.github.io/DotNetProve/topics/shims.html)** — Use `--shim` to check calls to a third-party library under explicit assumptions. See the [EF Core and ZeroCSharp examples](experiments/shims/README.md).
- **[Export a review branch](https://onurgumus.github.io/DotNetProve/topics/review-branch.html)** — Keep your proofs locally and share the implementation and tests.
- **[Measure proof coverage](https://onurgumus.github.io/DotNetProve/reference/cli.html#proof-coverage-and-crap)** — Run `dotnet prove Specs.dll --coverage` for per-module line counts and CRAP scores. Add `--min-line-coverage 80 --max-crap 30` to enforce thresholds in CI.
- **[Suggest contracts](https://onurgumus.github.io/DotNetProve/topics/discover-contracts.html#inferring-contracts)** — Run `dotnet prove Specs.dll --infer` to see verified C# or F# preconditions and postconditions, even on unannotated methods.

## F# Interactive

Run `dotnet prove fsi` with the .NET 10 SDK or newer to try a property without a project.

```fsharp
open DotNetProve.Quotations;;
prove <@ fun (x: int) -> x + 1 > x @>;;
// Counterexample ["x = 2147483647 (0x7FFFFFFF)"]

prove <@ fun (x: int) -> x = System.Int32.MaxValue || x + 1 > x @>;;
// Proved
```

[Check a quotation](docs/cli.md#check-a-quotation) covers supported expressions,
splicing predicates, running scripts and handling unresolved checks.

## Claude Code and Codex

The .NET tool includes an MCP server and an agent skill, so Claude Code or Codex
can write a check, run it and show you the failing input.
[Set up Claude Code](https://onurgumus.github.io/DotNetProve/agents/claude-code.html) ·
[Set up Codex](https://onurgumus.github.io/DotNetProve/agents/codex.html) ·
[Prompt cookbook](https://onurgumus.github.io/DotNetProve/agents/prompts.html) ·
[Latest skill on GitHub](https://github.com/OnurGumus/DotNetProve/tree/main/skills/dotnet-prove)

Things to ask:

- *“Can this discount calculation overflow for any nonnegative total? Show me a
  counterexample or prove it safe.”*
- *“Can the original requester approve their own expense after someone else
  reopens it? Show the commands and who sent them.”*
  ([business rules](https://onurgumus.github.io/DotNetProve/how-to/business-rules.html))
- *“Can two calls lose an increment across an await? Show the schedule, then
  check the same guarantee with an atomic update.”*
  ([concurrency](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html))

## What else can you prove?

| Question | Example |
| --- | --- |
| Can editing a copy change the original? | [Ownership and aliases in C# and F#](https://onurgumus.github.io/DotNetProve/how-to/check-ownership.html) |
| Can several callers deadlock? | [Monitor lock ordering and atomic updates](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html#detecting-deadlocks) |
| Can two callers reserve the last item? | [Experimental concurrency checks](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html) |
| Can a discount exceed the order total? | [C# and F# contracts](https://onurgumus.github.io/DotNetProve/how-to/specs.html) |
| Can an income filter miss the person exactly at the cutoff? | [F# lists of incomes](https://onurgumus.github.io/DotNetProve/how-to/check-income.html) and [salary updates](https://onurgumus.github.io/DotNetProve/how-to/check-raise.html) |
| Can an order ever ship without payment? | [C# and F# order state machines](https://onurgumus.github.io/DotNetProve/topics/state-machines.html) |
| Can two Microsoft RulesEngine discounts match one order? | [Check RulesEngine JSON against a compiled model](docs/business-rules.md#check-microsoft-rulesengine-json) |
| Which paths violate my workflow rules? | [Mermaid diagrams and external JSON rules](docs/business-rules.md#diagram-a-workflow-and-check-external-rules) |
| Which contracts could I add to existing code? | [Discover contracts](https://onurgumus.github.io/DotNetProve/topics/discover-contracts.html#discovering-contracts) |
| Does an optimization give the same result for every input? | [`EquivalentTo` in C# and F#](https://onurgumus.github.io/DotNetProve/topics/compare-implementations.html) |
| Would my specs catch a wrong cutoff? | [Find surviving mutations](https://onurgumus.github.io/DotNetProve/topics/spec-strength.html#checking-spec-strength-with-mutations) with `--mutate` |
| Can an exception escape on a valid input? | [`NoThrow` in C# and F#](https://onurgumus.github.io/DotNetProve/topics/exceptions.html#checking-for-exceptions) |
| Does a loop clear every element, for any array length? | [Loop invariants in C# and F#](https://onurgumus.github.io/DotNetProve/topics/loops.html) |

The [guides](https://onurgumus.github.io/DotNetProve/how-to/index.html) and
[Write a spec](https://onurgumus.github.io/DotNetProve/how-to/specs.html) cover
the rest: decision tables, workflows, async code, purity, allocations,
exceptions, ownership and more.

## How it works

DotNetProve reads compiled .NET IL and asks [Z3](https://github.com/Z3Prover/z3) whether any input can violate
your claim. A proof covers the inputs allowed by your assumptions and contracts within the
[supported model](https://onurgumus.github.io/DotNetProve/reference/support.html). A skip or timeout leaves the question open.

[Install the CLI](https://onurgumus.github.io/DotNetProve/reference/cli.html) · [CLI options](https://onurgumus.github.io/DotNetProve/reference/cli.html#options) · [Contributing](CONTRIBUTING.md) · [MIT license](LICENSE)
