# DotNetProve

**Prove a property of your C# or F# code for every allowed input, or see an input that breaks it.**

[Documentation](https://onurgumus.github.io/DotNetProve/) · [Get started](https://onurgumus.github.io/DotNetProve/get-started/index.html) · [Tutorial](https://onurgumus.github.io/DotNetProve/tutorial/index.html) · [Concepts](https://onurgumus.github.io/DotNetProve/concepts/index.html) · [Task guides](https://onurgumus.github.io/DotNetProve/how-to/index.html) · [AI agents](https://onurgumus.github.io/DotNetProve/agents/index.html) · [Reference](https://onurgumus.github.io/DotNetProve/reference/index.html)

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

If the preconditions rule out every input, DotNetProve [flags the vacuous proof](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-for-vacuous-proofs).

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

- **[CLI cookbook](https://onurgumus.github.io/DotNetProve/how-to/cli-cookbook.html)** — Choose switches for a task or [troubleshoot a result](https://onurgumus.github.io/DotNetProve/how-to/troubleshooting.html).
- **[Run from source](https://onurgumus.github.io/DotNetProve/reference/cli.html#run-from-source)** — Prove [quicksort](https://onurgumus.github.io/DotNetProve/how-to/examples.html#c-quicksort) or [replay a counterexample](https://onurgumus.github.io/DotNetProve/reference/cli.html#replay-counterexamples) in .NET.
- **[Prove C# algorithms](examples/algorithms/README.md)** — Run 18 standalone examples, from dictionary lookups to recursive list sorting and subtree moves. Each pairs an ordinary implementation with a separate spec and runtime checks.
- **[Model a dependency](https://onurgumus.github.io/DotNetProve/reference/cli.html#proof-shims)** — Use `--shim` to check calls to a third-party library under explicit assumptions. See the [EF Core and ZeroCSharp examples](experiments/shims/README.md).
- **[Export a review branch](https://onurgumus.github.io/DotNetProve/reference/cli.html#export-a-review-branch)** — Keep your proofs locally and share the implementation and tests.
- **[Suggest contracts](https://onurgumus.github.io/DotNetProve/how-to/specs.html#inferring-contracts)** — Run `dotnet prove Specs.dll --infer` to see verified C# or F# preconditions and postconditions, even on unannotated methods.

## Claude Code and Codex

[Set up Claude Code](https://onurgumus.github.io/DotNetProve/agents/claude-code.html) · [Set up Codex](https://onurgumus.github.io/DotNetProve/agents/codex.html) · [Try a temporary proof](https://onurgumus.github.io/DotNetProve/agents/index.html#try-a-temporary-proof) · [Prompt cookbook](https://onurgumus.github.io/DotNetProve/agents/prompts.html)

The .NET tool includes the MCP server and the shared agent skill. Run
`dotnet prove skill` to locate the bundled `dotnet-prove` folder. Copy it to
`~/.agents/skills/` for Codex or `~/.claude/skills/` for Claude Code.
You can also download `dotnet-prove-skill.zip` from the
[release page](https://github.com/OnurGumus/DotNetProve/releases/latest).

From a trusted repository, register the server with Codex using
`codex mcp add dotnet-prove -- dotnet prove mcp --root "$PWD"`.
The VS Code extension offers its own server and chat skill in trusted workspaces.

The [MCP server](https://onurgumus.github.io/DotNetProve/reference/mcp.html) lets agents check a temporary C# or F# spec
against your project and discard it afterwards. It can also run existing
proofs and return counterexamples with source locations. Use [`discover_rules`](https://onurgumus.github.io/DotNetProve/reference/mcp.html#discover-and-verify-a-workflow) to find workflow invariants and draft specs.
After a proof, try [mutation testing](https://onurgumus.github.io/DotNetProve/reference/mcp.html#check-specification-strength)
with `mutate_project` to find gaps in a spec or `mutate_contracts` to see which guarantees callers use.

Try asking *“Can this discount calculation overflow for any nonnegative
total? Show me a counterexample or prove it safe.”* The
[dotnet-prove skill](skills/dotnet-prove/SKILL.md) shows the agent how to
write a C# or F# spec, check it and explain what the result covers.
The agent instructions in this checkout already point to the skill.

For a workflow, try *“Can the original requester approve their own expense
after someone else reopens it? Show the commands and who sent them.”*
The [business rules guide](https://onurgumus.github.io/DotNetProve/how-to/business-rules.html) walks through discovery,
verification and [choosing between MCP and the CLI](https://onurgumus.github.io/DotNetProve/how-to/business-rules.html#using-an-agent).

For concurrent code, try *“Can two calls lose an increment across an await?
Show the schedule, then check the same guarantee with an atomic update.”*
The [concurrency guide](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html) covers shared state, locks
and async workers. The [MCP walkthrough](https://onurgumus.github.io/DotNetProve/reference/mcp.html#check-a-race-and-its-fix)
shows what the agent receives for a race, a fix and an unsupported wait.

To use it across projects on macOS or Linux, run these commands once
from the root of a trusted DotNetProve checkout. Both links follow updates
to this checkout. Existing skills and links are left untouched. The [CLI or source build](https://onurgumus.github.io/DotNetProve/reference/cli.html)
runs the proofs. For the latest instructions, see the
[main branch on GitHub](https://github.com/OnurGumus/DotNetProve/tree/main/skills/dotnet-prove).

```sh
for dir in "$HOME/.agents/skills" "$HOME/.claude/skills"; do
  mkdir -p "$dir"
  if [ ! -e "$dir/dotnet-prove" ] && [ ! -L "$dir/dotnet-prove" ]; then
    ln -s "$PWD/skills/dotnet-prove" "$dir/dotnet-prove"
  fi
done
```

Invoke it explicitly with `$dotnet-prove` in Codex or `/dotnet-prove` in
Claude Code. To encourage automatic use in another project, add the
following guidance to its `AGENTS.md` or `CLAUDE.md`.

> Use the dotnet-prove skill for C# or F# changes involving arithmetic
> bounds, business invariants, race conditions, deadlocks or equivalent implementations. Preserve
> the intended input domain and report any checks that remain unresolved.

## What else can you prove?

| Question | Example |
| --- | --- |
| Do callers satisfy a library’s argument checks? | [Standard .NET guards](https://onurgumus.github.io/DotNetProve/how-to/specs.html#argument-guards) |
| Can a negative value reach the next step after `let!`? | [Custom F# computation expressions](https://onurgumus.github.io/DotNetProve/how-to/check-computation-expressions.html) |
| Can a new implementation reject an input the interface accepts? | [Interface contracts and inherited invariants](https://onurgumus.github.io/DotNetProve/how-to/check-substitution.html) |
| Can editing a copy change the original? | [Ownership and aliases in C# and F#](https://onurgumus.github.io/DotNetProve/how-to/check-ownership.html) |
| Can two copies of an employee record bypass a rule against self-management? | [F# options and results](https://onurgumus.github.io/DotNetProve/how-to/check-managers.html) |
| Can two withdrawals overdraw any starting balance? | [Symbolic inputs and schedules](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html#symbolic-inputs) |
| Can an update get lost across an await? | [Async workers in C# and F#](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html#async-workers) |
| Can a third caller overbook a connection pool? | [Three and four workers](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html#three-and-four-workers) |
| Can several callers deadlock? | [Monitor lock ordering and atomic updates](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html#detecting-deadlocks) |
| Can two callers reserve the last item? | [Experimental concurrency checks](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html) |
| Can a discount exceed the order total? | [C# and F# contracts](https://onurgumus.github.io/DotNetProve/how-to/specs.html) |
| Can an income filter miss the person exactly at the cutoff? | [F# lists of incomes](https://onurgumus.github.io/DotNetProve/how-to/check-income.html) and [salary updates](https://onurgumus.github.io/DotNetProve/how-to/check-raise.html) |
| Can a correct payment list hide a change to the original applications? | [F# set membership](https://onurgumus.github.io/DotNetProve/how-to/check-beneficiaries.html) and [C# HashSet mutation](https://onurgumus.github.io/DotNetProve/how-to/check-hashset.html) |
| Can a sequence of payments overdraw an account? | [Array folds](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#folds-over-arrays) and [list folds](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#folds-over-lists) in C# and F# |
| Can a batch debit the account safely and count every payment once? | [C# and F# record accumulators](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#record-accumulators) |
| Can two approval rules match the same request? Can a request fall through? | [Decision tables](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-decision-tables) |
| What rules does an existing workflow enforce? | [Discover business invariants](https://onurgumus.github.io/DotNetProve/how-to/specs.html#discovering-business-invariants) with `--suggest` |
| Can a retry ask to store the same completion twice? | [FCQRS document experiment](experiments/fcqrs/README.md) with an explicit check for writes |
| Can the original requester approve a reopened expense? | [Symbolic identities](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#symbolic-identities) across [expense histories](tests/histories-identities/Orders.fs) |
| Can a clerk approve an invoice without a manager? | [F# commands with payloads](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#commands-with-payloads) and [approval checks](tests/histories-payload/Orders.fs) |
| Can an order ever ship without payment? | [C# and F# order state machines](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#order-state-machines) |
| Does every invoice line have a valid quantity and price? | [Arrays of C# and F# records](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#invoice-lines-as-records) |
| Can adding invoice lines overflow? | [Invoice totals in C# and F#](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#invoice-totals) |
| Can a transfer charge a frozen account? | [F# bank transfers](https://onurgumus.github.io/DotNetProve/how-to/examples.html#f-bank) |
| Can a sort lose a duplicate and still look sorted? | [C# quicksort](https://onurgumus.github.io/DotNetProve/how-to/examples.html#c-quicksort) |
| Can this method change existing state? | [Checking purity in C# and F#](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-purity) |
| Which contracts could I add to existing code? | [Discover contracts](https://onurgumus.github.io/DotNetProve/how-to/specs.html#discovering-contracts) |
| What inputs make a division safe, and what does it return? | [Inferred preconditions and postconditions](https://onurgumus.github.io/DotNetProve/how-to/specs.html#inferring-contracts) |
| Can a change in a static field alter the result for the same arguments? | [`Deterministic` in C# and F#](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-determinism) |
| Does an optimization give the same result for every input? | [`EquivalentTo` in C# and F#](https://onurgumus.github.io/DotNetProve/how-to/specs.html#comparing-two-implementations) |
| Would my specs catch a wrong cutoff? | [Find surviving mutations](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-spec-strength-with-mutations) with `--mutate` |
| Which guarantees do my callers need? | [Omit one postcondition at a time](https://onurgumus.github.io/DotNetProve/how-to/specs.html#which-guarantees-do-callers-need) with `--mutate-contracts` |
| Can only the listed exception types escape? | [`Throws` in C# and F#](https://onurgumus.github.io/DotNetProve/how-to/specs.html#allowing-specific-exceptions) |
| Does every invalid input throw the expected exception? | [`MustThrow` in C# and F#](https://onurgumus.github.io/DotNetProve/how-to/specs.html#requiring-an-exception) |
| Does a handler cover every failure? | [C# and F# exception handlers on .NET](https://onurgumus.github.io/DotNetProve/how-to/specs.html#catching-exceptions) |
| Can an exception escape on a valid input? | [`NoThrow` in C# and F#](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-for-exceptions) |
| Can an intermediate calculation wrap even in an unchecked build? | [`NoOverflow` in C# and F#](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-integer-overflow) |
| Can any allowed input trigger an allocation? | [`NoAlloc` in C# and F#](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-allocations) |
| Can a row string outlive its ZeroCSharp arena scope? | [Experimental `NoEscape` check](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-arena-lifetimes) |
| Does a loop clear every element, for any array length? | [Loop invariants in C# and F#](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#loop-invariants-and-termination) |

## How it works

DotNetProve reads compiled .NET IL and asks [Z3](https://github.com/Z3Prover/z3) whether any input can violate
your claim. A proof covers the inputs allowed by your assumptions and contracts within the
[supported model](https://onurgumus.github.io/DotNetProve/reference/support.html). A skip or timeout leaves the question open.

[Install the CLI](https://onurgumus.github.io/DotNetProve/reference/cli.html) · [CLI options](https://onurgumus.github.io/DotNetProve/reference/cli.html#options) · [Contributing](CONTRIBUTING.md) · [MIT license](LICENSE)
