# DotNetProve over MCP

MCP (Model Context Protocol) is a standard way for an AI agent to call tools
that another program provides. DotNetProve includes a local MCP server, so an
agent such as Codex or Claude Code can build your saved project, ask the prover
to check it, and read back a structured result.

If you are new to this, start with [the skill and a first
proof](agents/index.md), or follow the setup for [Codex](agents/codex.md)
or [Claude Code](agents/claude-code.md). This page covers the server itself:

1. [Connect a client](#connect-a-client)
2. [Check a temporary spec](#check-a-temporary-spec), the simplest walkthrough
3. More walkthroughs: [exceptions](#check-exception-contracts),
   [proof coverage](#inspect-line-coverage), [spec strength](#check-specification-strength),
   [workflows](#discover-and-verify-a-workflow) and
   [races and deadlocks](#check-a-race-and-its-fix)
4. [Tool reference](#tools), for looking up a parameter or a result field

**Use only trusted projects and spec source.** Builds can execute code with your
permissions. See [trust boundaries](#results-and-trust-boundaries).

## Connect a client

The client is the program your agent runs in, such as Codex. It starts the
server for you and talks to it over stdin and stdout, which is called a stdio
server. You give the client this command:

```sh
dotnet prove mcp --root /path/to/trusted/repo
```

`--root` is the folder the server accepts projects from. It defaults to the
working directory. If you run the command in a terminal yourself, it waits
silently for a protocol message, so it can look as if nothing happens.

### Register the installed tool

You need an [installed CLI](cli.md#install-as-a-net-tool) that includes MCP.
For Codex, run this from a trusted repository:

```sh
codex mcp add dotnet-prove -- dotnet prove mcp --root "$PWD"
```

For Claude Code, use the [command in its setup guide](agents/claude-code.md#connect-the-server).

For a client using an `mcpServers` configuration, replace the example path
with your trusted repository.

```json
{
  "mcpServers": {
    "dotnet-prove": {
      "type": "stdio",
      "command": "dotnet",
      "args": ["prove", "mcp", "--root", "/path/to/trusted/repo"],
      "tools": ["discover_rules", "prove_project", "prove_temporary", "mutate_project", "mutate_contracts", "suggest_proof_targets"]
    }
  }
}
```

Other stdio clients can launch the same command with an absolute root.

### Use a server built from source

You can skip this unless you work from a clone of the DotNetProve repository.

1. Run `dotnet build src/DotNetProve -c Release` once.
2. In the arguments above, replace `"prove"` with the absolute path to
   `src/DotNetProve/bin/Release/net10.0/DotNetProve.dll`.
3. Make Z3, the solver DotNetProve uses, available to the server through PATH or
   an absolute `Z3` path.

### After an upgrade

Reconnect the client and check `tools/list`, the client's list of what the
server offers. It should show all six tools and their `widths` arguments.

A client can cache the older tool list. If necessary, start a new session and
check the executable path and tool allowlist in the client configuration.

## Check a temporary spec

Does adding one to a number always make it larger? Suppose your project
`src/Counter/Counter.csproj` contains this method:

```csharp
public static class Counter
{
    public static int Next(int n) => n + 1;
}
```

Ask a coding agent to *check whether every integer passed to Counter.Next gives
a larger result, show a counterexample if it fails, and leave the project alone*.

The agent can call `prove_temporary` with a complete source file. The server
compiles that file in a temporary project, so nothing is added to yours. The
`spec` value below is a whole C# file on one line. The example assumes that the
C# project uses unchecked arithmetic, which is the default.

```json
{
  "project": "src/Counter/Counter.csproj",
  "spec": "static class Checks { [Prove] static bool Larger(int n) => Counter.Next(n) > n; }"
}
```

The result is `refuted` with `n = 2147483647`. That is the largest `int`, so
adding one wraps around to a negative number, which is not larger.

Now [widen the result and convert `n` before adding one](agents/index.md#check-the-fix),
save the file, and send the same spec again. Each call rebuilds from disk, so
the server sees the fix.

In F#, use a complete module. This one checks an F# project with a function
`Counter.next`:

```fsharp no-check reason="Temporary spec compiled against the target MCP project"
module Checks

[<Prove>]
let larger (n: int) = Counter.next n > n
```

### Name a helper the prover can't read

You can skip this on a first read. Some helpers, such as a hash function, are
beyond what the prover can follow. You can ask it to treat one as opaque: it
skips the body and assumes only that the helper has no side effects, always
returns normally, and gives equal results for equal text.

The [radio example](../tests/radio/Rotation.fs) hashes song titles with a helper
named `fingerprint`. The spec below says that a song chosen as a `FreshPick`
hasn't missed its airtime. To check it without changing the project, name the
helper in the request. The same `opaque` argument works on `prove_project`.

```json
{
  "project": "tests/radio/Radio.fsproj",
  "opaque": ["Rotation::fingerprint"],
  "widths": [32, 64],
  "spec": "module Checks\nopen Radio\n[<Prove>]\nlet freshIsOnTime catalog song = Rotation.choose catalog song <> FreshPick || not (missedSlot catalog.LastAired song)"
}
```

`widths` repeats the check for 32-bit and 64-bit processes.

Expect `conditional` and check `opaqueAssumptions` for the helper signature.
`conditional` means the claim holds if the assumption about the helper does.

An alternative is to put `[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]`
on a single spec. The same attribute works next to `StateMachine` and `Reachable`. Review [purity, nulls and Release inlining](reference/fsharp.md#opaque-deterministic-helpers)
before relying on a result.

## Check exception contracts

Which exceptions can a method throw, and does it always reject bad input? Three
attributes state such claims:

| Attribute | Claim |
| --- | --- |
| `NoThrow` | No exception the prover models escapes the method, for any allowed input. |
| `Throws` | If the method throws, the exception is one of the listed types. Returning normally is fine. |
| `MustThrow` | The method throws the given exception for every allowed input. |

Use DotNetProve 0.1.7 or newer for these examples. The 0.1.6 server
can omit exception checks from a project report and lacks
the annotations for temporary specs. Check that `tools/list` describes
all three markers on `prove_project` and `prove_temporary`.

### Discover what can be thrown

With a clone of the DotNetProve repository as the server root, call
`discover_rules` on [`Examples.Divide`](../tests/discovery/Examples.cs), which
returns `100 / n`.

```json
{"project":"tests/discovery/Discovery.csproj","method":"Divide","widths":[32,64]}
```

Look in `discovery.methods[].suggestions` for `Throws` with
`DivideByZeroException`. If a suggested list has several types, keep them
together, because the list as a whole is what was checked.

A list allows normal returns. It cannot tell you that zero must be rejected.

### Check the three claims

Call `prove_temporary` with the same `project`, `widths: [32, 64]`, and this
complete C# file as `spec`.

```csharp
using System;

static class Checks
{
    [Throws(typeof(DivideByZeroException))]
    static int Allowed(int n) => Examples.Divide(n);

    [NoThrow]
    static int Nonzero(int n)
    {
        Prove.Assume(n != 0);
        return Examples.Divide(n);
    }

    [MustThrow(typeof(DivideByZeroException))]
    static int RejectZero() => Examples.Divide(0);
}
```

For F#, keep the C# target project, set `language` to `fsharp` and pass
this module as `spec`.

```fsharp no-check reason="Temporary spec compiled against the target MCP project"
module Checks

open System

[<Throws(typeof<DivideByZeroException>)>]
let allowed (n: int) = Examples.Divide(n)

[<NoThrow>]
let nonzero (n: int) =
    Prove.Assume(n <> 0)
    Examples.Divide(n)

[<MustThrow(typeof<DivideByZeroException>)>]
let rejectZero () = Examples.Divide(0)
```

Expect `proved` for each method at both widths in `checks[]`.

To see each check fail:

- Remove the nonzero assumption, and the prover reports division by zero at `n = 0`.
- Change the rejection call to `Examples.Divide(1)`, and the prover reports
  a normal return.

`Throws` and `MustThrow` both require exact exception types.

### Check a saved exception spec

For a saved spec, call `prove_project` with its method name. For example,
[`RejectNegative`](../tests/csharp/MustThrow.cs) checks every negative input.

```json
{"project":"tests/csharp/Specs.csproj","method":"RejectNegative","widths":[32,64]}
```

Now try `AcceptsZero` in the same project. It claims that zero is rejected too,
which is wrong on purpose. Its expected failure counts as a passing test, so
`expectationsMet` is true, but the claim is `refuted` at zero.

So check the method, width and individual `status` even when
`expectationsMet` is true. A missing check leaves the claim open.
See [exception contracts and their limits](topics/exceptions.md#allowing-specific-exceptions).

## Inspect line coverage

Pass `"lineCoverage": true` to `prove_project` or `prove_temporary` to see which
lines the checks cover in the saved target project. For example, to check the
saved project from the [temporary spec example](#check-a-temporary-spec), use
`prove_project` with these arguments.

```json
{
  "project": "src/Counter/Counter.csproj",
  "lineCoverage": true
}
```

Each entry in `lineCoverage.files` has a `file` path and four lists of one-based
line numbers. Each mapped line has one of these four statuses.

| List | Meaning |
| --- | --- |
| `proved` | Every mapped point starting on the line has evidence from an unconditional proof. |
| `partial` | Only some points have evidence, or a check depends on a bound or assumption. |
| `failed` | A counterexample or ownership or lifetime violation points here. This takes precedence over successful checks. |
| `unknown` | No successful check supplied evidence here. The line might be outside the selected checks or beyond the analysis. |

The additional `undecided` list flags lines in `unknown` or `partial` where
a coverage query timed out, failed or returned no decision for a point
at a requested width. Such a line may still be reachable. A later proof
covering that point at the same width clears the gap.

For each file, `evidence[]` links groups of `lines` to a zero-based `check`
index in the top-level `checks[]`. For example, if an entry has `check: 2`,
look up `checks[2]` for the method, width, assumptions and problems. The
`kind` is `symbolic`, `Ownership`, `NoEscape` or `failure`. Several entries can
cover the same line. A temporary spec reports the target's lines even though
the check originates in the temporary assembly.

Read `lineCoverage.summary.modules[]` for each module's percentage and
`worstMethod` with its complexity and CRAP score. The summary, each module
and each `methods[].metric` report [conditional and bounded line counts](cli.md#proof-coverage-and-crap)
separately from `covered`. Set `minLineCoverage` to
a percentage or `maxCrap` to a score to enable coverage and enforce
[thresholds](cli.md#proof-coverage-and-crap). Check
`lineCoverage.summary.violations[]` when `expectationsMet` is false.
Thresholds leave individual proof verdicts unchanged.

Coverage uses visible compiler sequence points. It omits code marked
`ExcludeFromCodeCoverage` and separately mapped contract declarations.
Optimized-away code may have no point. A symbolic path can use a contract that permits more outcomes
than the implementation produces. Static ownership and lifetime checks can
inspect paths that never run. Coverage alone establishes neither runtime
reachability nor the strength of the guarantee. Use [mutation
analysis](#check-specification-strength) to test the latter.

This option adds solver queries within the request budget. Unknown answers
supply no evidence. If `lineCoverage.available` is false, the target has no
usable source mapping. A partial report can omit coverage. In either case
leave coverage unresolved. Omit the option to skip the extra work.

### Prioritize proof targets

`suggest_proof_targets(project, framework?, widths?, properties?, withMutations?, budgetMs?)`

Call `suggest_proof_targets` with a saved project. Set `withMutations` to
`true` to check specification strength too. It defaults to `false`.

```json
{
  "project": "src/Counter/Counter.csproj",
  "withMutations": true
}
```

The result ranks up to ten methods, putting surviving mutations first and
uncovered public APIs next. Higher CRAP and more gap categories break ties.
Each target includes its source, uncovered locations, missing branch
outcomes, guarantee counts, mutation counts when available and reasons.
Each `uncoveredBranches[].checks` entry indexes this response's `checks`
array from zero. It includes successful checks that supplied evidence for
just one of the requested widths, along with all non-proved checks.
Check `available`, `partial`, `checks`, `buildWarnings` and `mutationErrors`
before interpreting an empty list. If proof or requested mutation analysis
is incomplete, `partial` is true. A timeout may return only the ordinary
partial proof report. The tool makes no source edits.

For the full report use `prove_project` with `lineCoverage: true` or
`withMutations: true`. Inspect `lineCoverage.summary.methods` for
[branch outcomes, guarantee counts and mutation scores](cli.md#branches-and-guarantees).
Both proof tools accept `minBranchCoverage` as a percentage. Only
`prove_project` and `suggest_proof_targets` support combined mutations.

## Check specification strength

A spec can pass and still miss a bug. An applicant qualifies with income
**at most 10,000**. Would `rejectsHighIncome` catch a bug in `eligible` that
rejects someone earning exactly 10,000? Here are both, from the
[F# example](../tests/mutation-fsharp/Specs.fs):

```fsharp
[<NoCompilerInlining>]
let eligible (income: decimal) = income <= 10000m

[<Prove>]
let rejectsHighIncome (income: decimal) =
    income <= 10000m || not (eligible income)
```

With a clone of the DotNetProve repository as the server root, call
`prove_project` first:

```json
{"project":"tests/mutation-fsharp/Mutation.fsproj","method":"rejectsHighIncome","widths":[32,64]}
```

`rejectsHighIncome` proves at both widths. Now call `mutate_project` with
`"method":"eligible"`. DotNetProve tries small changes inside `eligible`, called
mutations, and rechecks the unchanged `rejectsHighIncome` spec against each one.

```json
{"project":"tests/mutation-fsharp/Mutation.fsproj","method":"eligible","widths":[32,64]}
```

Find `decimal <= -> <` in `mutations`. This change replaces `<=` with `<`. At
`income = 10000`:

- The original `eligible` returns `true`, and the version with `<` returns `false`.
- `rejectsHighIncome` returns `true` without calling `eligible`, because
  `income <= 10000m` is already true.

So the spec doesn't notice the bug. The mutation `survived` at both widths.

Repeat the `mutate_project` request with `"method":"exact"`. The function
`exact` makes the same decision as `eligible`, but its spec `cutoff` checks
both acceptance and rejection. Expect four `killed` results per width, meaning
the spec caught all four changes.
[Compare the two specs](topics/spec-strength.md#checking-spec-strength-with-mutations).

### Which guarantees do callers use?

`mutate_contracts` asks a related question about a method's `Ensures` clauses:
if one of them were missing, which callers could no longer be proved?

The [C# example](../tests/mutation/Discounts.cs) has a method with two
guarantees. This is part of its class:

```csharp
    public static int TwoGuarantees(int price)
    {
        Contract.Requires(price >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Ensures(Contract.Result<int>() <= Contract.OldValue(price));
        return price / 10;
    }

    static int Receipt(int price)
    {
        Contract.Requires(price >= 0);
        Contract.Ensures(Contract.Result<int>() <= price);
        return TwoGuarantees(price);
    }

    [Prove]
    static bool Limit(int price)
    {
        Prove.Assume(price >= 0);
        return TwoGuarantees(price) <= price;
    }
```

Both `Receipt` and `Limit` check that the discount is at most the price. Call
`mutate_contracts`:

```json
{"project":"tests/mutation/Mutation.csproj","method":"Discounts::TwoGuarantees","widths":[32,64]}
```

The project enables `CONTRACTS_FULL` so the compiled assembly retains the
contracts. Read `contracts[].callers` for each omitted `Ensures` clause.

| Guarantee withheld | Effect on the two caller proofs |
| --- | --- |
| Discount is nonnegative | `preserved` at both widths. These callers only use the upper bound. |
| Discount is at most the price | `required` at both widths. The remaining contract permits a larger discount. |

Other callers may rely on nonnegativity. Keep the public guarantees intact.
A failure under the weaker contract does not establish a bug in the
[actual calculation](topics/spec-strength.md#which-guarantees-do-callers-need).

### Reading either mutation result

These rules apply to `mutate_project` and `mutate_contracts`:

- Both analyses are opt-in. They change what the prover evaluates symbolically,
  that is, in its own model of the code, and leave source and assemblies untouched.
- Inspect `errors`, `counts` and the individual rows even when
  `expectationsMet` is false. A surviving change or preserved proof is a normal
  [mutation result](reference/reports.md#mutation-reports).
- A row with `trustedContracts` or `opaqueAssumptions` depends on the listed
  assumptions, including those inherited through helper calls. Report both.
- Missing, uncovered or inconclusive results leave the question open.
  On an uncovered clause, inspect `uncheckedCallers` for direct calls found in
  the assembly and the reason each was excluded.

## Discover and verify a workflow

Can a requester approve their own expense after a colleague reopens it? If
nobody has written that rule down, the agent can ask the prover which rules the
code already follows, and then check the ones you care about.

The [expense workflow guide](business-rules.md#try-the-expense-workflow)
explains this example and its vocabulary in full. Here is the transition, the
function that takes a state and a command and returns the next state:

```fsharp no-check reason="Excerpt from tests/histories-identities/Orders.fs"
let apply state command =
    match state.Status, command with
    | Draft, Submit who -> { state with Status = Pending; Requester = who }
    | Pending, Reject who when who <> state.Requester -> { state with Status = Rejected }
    | Rejected, Reopen _ -> { state with Status = Pending }
    | Pending, Approve who when who <> state.Requester ->
        { state with Status = Approved; Approver = who }
    | _ -> state
```

### Discover rules

With a clone of the DotNetProve repository as the trusted server root, call
`discover_rules` on the [expense transition](../tests/histories-identities/Orders.fs).
`method` names the transition and `initial` names the function that creates the
starting state.

```json
{
  "project": "tests/histories-identities/Specs.fsproj",
  "method": "apply",
  "initial": "initial",
  "widths": [32, 64]
}
```

Inspect `discovery.methods[0].advice`. Each entry has a label:

| Label | What it tells you |
| --- | --- |
| `Workflow` | The starting record. Confirm that it is the right one. |
| `Invariant` | A rule that holds in every state the workflow can reach, or for every step it takes. |
| `Witness` | A concrete path, such as a list of commands, that reaches a state. |
| `Incomplete` | Part of the analysis is unresolved. |

Look for the `Invariant` entry `When Status = Approved, Requester <> Approver.`
Review its draft `spec` against the policy. Discovery describes what the code
does, and only you know whether that is what it should do.

### Verify a rule

The project already contains a spec named `separation` that checks the
requester and approver IDs. Pass that name to `prove_project`.

```json
{
  "project": "tests/histories-identities/Specs.fsproj",
  "method": "separation",
  "widths": [32, 64]
}
```

Expect `separation` to prove at both widths. Repeat the request with
`"method":"preservesRequester"` to verify that reopening keeps the
original requester.

Then use `"method":"selfApproval"` to check the faulty transition named
`broken`. Look for `refuted` and a history, the list of commands that breaks
the rule, in `problems[0].counterexample`.

```text
Submit(UserA) → Reject(UserB) → Reopen(UserC) → Approve(UserA)
```

User A submits the expense and later approves it. The faulty code compares the
approver with user C, who reopened the expense, so it lets A through.

### Other checks to try

These use `prove_project` in the same way. All paths are relative to the
repository root.

| Project | Methods | What to look for |
| --- | --- | --- |
| `tests/histories-data-fsharp/Specs.fsproj` | `positiveAmount`, `zeroShipment` | A [workflow with data](topics/state-machines.md#guards-and-data-carrying-states). Needs DotNetProve 0.1.8 or newer. The first rule passes. The second fails because its transition's guard accepts a zero payment followed by a shipment. Look for both commands in the history. |
| `tests/decisions/Specs.csproj` | `Approval`, `Conflict` | A C# [decision table](topics/decision-tables.md). `Approval` passes. `Conflict` reports overlapping rules for a reviewer handling their own request. |
| `tests/no-escape/Specs.csproj` | `LastUse`, `ReuseView` | [Experimental ownership checks](topics/ownership-transfers.md). `LastUse` passes. `ReuseView` fails because it uses a view of some data after handing that data over. Use matching annotations and check the individual verdicts at both widths. |

## Check a race and its fix

Try asking *“Can two callers lose an increment across an await? Show me
the failing schedule and check the atomic version on the same counter.”*

Here is a worker with that problem, from the
[async examples](../tests/concurrency/Async.cs):

```csharp
    public async Task Increment()
    {
        int old = Count;
        await Task.Yield();
        Count = old + 1;
    }
```

The spec creates one shared counter at zero, runs two increments at the same
time and expects a final count of two:

```csharp
    [ConcurrentProve]
    static bool AsyncLostUpdate()
    {
        var c = new AsyncCounter();
        Prove.ConcurrentAsync(c.Increment, c.Increment);
        return c.Count == 2;
    }
```

### Find the failing schedule

Use `prove_project` for an existing [concurrency spec](concurrency.md).
With a clone of the DotNetProve repository as the trusted root, pass the name of
the Boolean spec, such as `AsyncLostUpdate`. The worker method `Increment` alone
does not specify the initial count, number of callers or required result.

```json
{
  "project": "tests/concurrency/Specs.csproj",
  "method": "AsyncLostUpdate",
  "widths": [32, 64]
}
```

Find the matching entry in `structuredContent.checks` for each width. Both
have status `refuted`. The `concurrency` field identifies the model.

```json
{
  "marker": "Prove.ConcurrentAsync",
  "workers": 2,
  "memoryModel": "sequential consistency"
}
```

"Sequential consistency" means the prover assumes that reads and writes happen
one at a time, in some order that keeps each worker's own order.

Read `problems[0].schedule` in order. A and B are the two workers, in the order
the spec passes them to `Prove.ConcurrentAsync`. This spec takes no parameters,
so `inputs` is empty.

```json
{
  "inputs": {},
  "steps": [
    "A reads Count = 0", "A awaits Task.Yield", "A resumes",
    "B reads Count = 0", "B awaits Task.Yield", "B resumes",
    "A writes Count = 1", "B writes Count = 1"
  ]
}
```

Both workers saved zero. Each writes one, so one increment is lost.

### Compare other outcomes

Run the same request with these method names to compare outcomes.

| Method | Status at each width | What to report |
| --- | --- | --- |
| `AsyncAtomic` | `proved` | With `Interlocked.Increment`, the final count is two and the two results differ for all modeled schedules. |
| `AsyncUnknownWait` | `skipped` | `Task.Delay` is outside [async coverage](concurrency.md#async-coverage). Leave the claim unresolved. |
| `DeadlockIfReversed` | `refuted` | The synchronous workers deadlock for `key = 42` and `reverse = true`. Read the lock acquisitions in `schedule.steps` and the wait cycle in `problems[0].message`. |

### Check a public API without a saved spec

For a public API without a spec, call `prove_temporary`. For example, set
`project` to `tests/concurrency-fsharp/Specs.fsproj` and pass this complete
F# file as `spec`. The server supplies the annotations.

```fsharp no-check reason="Temporary spec compiled against the target MCP project"
module Checks
open System
open System.Threading.Tasks

[<ConcurrentProve>]
let lost () =
    let c = Races.AsyncCounter()
    let struct (_, _) = Prove.ConcurrentAsync(Func<Task<unit>>(c.Increment), Func<Task<unit>>(c.Increment))
    c.Count = 2

[<ConcurrentProve>]
let fixedCount () =
    let c = Races.AsyncCounter()
    let struct (a, b) = Prove.ConcurrentAsync(Func<Task<int>>(c.Atomic), Func<Task<int>>(c.Atomic))
    c.Count = 2 && a <> b
```

Expect `lost` to be refuted and `fixedCount` to be proved.

When you read a concurrency result:

- A refutation is a normal tool response. Inspect each status even if
  `expectationsMet` is true.
- A proof covers the exact worker count, shared state and allowed inputs under
  [sequential consistency](concurrency.md#what-the-proof-covers).
- The server returns one witness (a concrete failing schedule) per distinct
  failure and does not replay it.

## Tools

The server offers six tools. A `?` after a parameter means it is optional.

| Tool | Use it to |
| --- | --- |
| [`discover_rules`](#rule-discovery) | Find rules or exceptions in code that has no specs. |
| [`prove_temporary`](#temporary-and-saved-specs) | Check a new spec without adding it to the project. |
| [`prove_project`](#temporary-and-saved-specs) | Check specs and contracts already in the project. |
| [`mutate_project`](#mutation-checks) | See whether your specs notice changes to the code. |
| [`suggest_proof_targets`](#prioritize-proof-targets) | Rank proof gaps by method and source location. |
| [`mutate_contracts`](#mutation-checks) | See which guarantees callers depend on. |

These parameters mean the same in every tool that has them:

| Parameter | Meaning |
| --- | --- |
| `project` | Path to a .csproj or .fsproj under the server root. |
| `method` | An exact, case-sensitive method name. The two mutation tools also accept a qualified name such as `Discounts::Discount` or a full signature. |
| `framework` | The target framework, such as `net10.0`. Specify it for multi-targeted projects. |
| `widths` | Native integer sizes to check, such as `[32, 64]`. The default is the host's native width. |
| `opaque` | Helpers to treat as [opaque](reference/fsharp.md#opaque-deterministic-helpers), such as `["Rotation::fingerprint"]`. |
| `requireTrusted` | Fail proofs with [unapproved assumptions](topics/assumptions.md#approve-external-contracts). Choose this or `requireUnconditional`. |
| `requireUnconditional` | Pass `true` to set `expectationMet` to false on [conditional](topics/assumptions.md) proofs. |
| `objectLimit`, `budgetMs` | See [build settings and time limits](#build-settings-and-time-limits). |

### Rule discovery

`discover_rules(project, method, initial?, widths?, framework?, budgetMs?)`
runs [discovery](topics/discover-contracts.md#discovering-business-invariants) on the named
method.

- **Workflows.** Choose the starting state with `initial`. It can be an enum
  member, a union case or an initializer name.
- **Exceptions.** For [exception discovery](#check-exception-contracts), look for
  `NoThrow` or a complete `Throws` declaration in
  `discovery.methods[].suggestions`. Check `MustThrow` explicitly, with a spec.
- **Time.** Here `budgetMs` limits discovery for each method. The default is
  15,000 ms per method.
- **No findings.** A method with no findings has a `No suggestion` entry in
  `discovery.methods[].advice`. It lists failed trials or explains that no
  inference pattern matched.

Review and compile accepted drafts before calling `prove_project`. Discovery
success alone leaves the policy unverified.

### Temporary and saved specs

Both proof tools look for `dotnet-prove.json` starting at the original
project directory, including when a temporary build runs elsewhere. The
search stops at the Git root or MCP server root. A policy file must not be
a symbolic link. With `requireTrusted: true`, check `expectationMet` and
`assumptions[].accepted` for each required method and width. Approved
proofs that rely on an assumption still report `conditional`.

#### `prove_temporary`

`prove_temporary(project, spec, language?, framework?, widths?, opaque?, objectLimit?, budgetMs?, requireUnconditional?, requireTrusted?, lineCoverage?, minLineCoverage?, minBranchCoverage?, maxCrap?)`
creates a temporary SDK project referencing the target and checks its specs
against the target's public API.

- `spec` is a complete source file.
- `language` defaults to the project's language (`csharp` or `fsharp`).

What the server does:

1. It builds the target with its own NuGet settings.
2. It compiles the spec against the resulting DLLs, for the same framework and
   with the target's evaluated `Nullable` setting.
3. In the temporary project only, it supplies the annotations and enables
   `CONTRACTS_FULL`.

For a `StateMachine` spec, define the spec, its step and any
[checked invariant helpers](topics/workflow-invariants.md#strengthening-a-workflow-with-a-checked-invariant)
in the same type or module.

#### `prove_project`

`prove_project(project, method?, framework?, widths?, opaque?, objectLimit?, budgetMs?, requireUnconditional?, requireTrusted?, properties?, lineCoverage?, minLineCoverage?, minBranchCoverage?, maxCrap?, withMutations?)`
checks the project's existing specs and contracts.

- An exact method name selects all matching overloads and their proof
  dependencies.
- The project must enable `CONTRACTS_FULL` to include conditional contracts.

Both tools accept [`lineCoverage`](#inspect-line-coverage). It defaults to `false`.

#### Reading a proof

These notes apply to both proof tools.

| Topic | Where to look |
| --- | --- |
| Inferred bounds | `checks[].message` includes any [inferred bounds](topics/workflow-invariants.md#automatic-bounds-for-workflow-states) used in a proof, including [comparisons between fields](topics/workflow-invariants.md#comparing-fields-and-nested-payloads). These are limits the prover worked out itself. Check whether a comparison requires a non-null payload. |
| Failed workflow rules | Look for a history on a `refuted` check. A hypothetical predecessor on a `skipped` check, meaning a state that may never occur, leaves the rule unresolved. |
| [Workflow reachability](business-rules.md#finding-a-reachable-state) | Read `checks[].status` and `checks[].witness`. |
| Opaque helpers | A spec calling an opaque deterministic helper can prove conditionally. Read the helper signatures in `checks[].opaqueAssumptions` and the assumption in the message. |
| Trusted assumptions | `checks[].assumptions` lists opaque helpers, each [`Assume` the proof takes on trust](topics/assumptions.md) and each [trusted contract](topics/trusted-contracts.md). |
| Preserved fields | Write an edge spec, a rule comparing the state before and after a command, for [identity preservation](topics/workflow-identities.md#identity-retries-and-balances). The extra `--infer` report is available through the CLI. |

### Mutation checks

- `mutate_project(project, method?, framework?, widths?, properties?)` tests symbolic edits
  to an implementation against its contracts and specs that reach it through compiled calls. Read `mutations`.
  For a StateMachine transition, inspect `killedBy` and `unresolved` on
  each [guard mutation](topics/spec-strength.md#workflow-guard-mutations).
- `mutate_contracts(project, method?, framework?, widths?, properties?)` withholds one
  callee guarantee at a time from direct checked callers. It keeps all
  `Requires` in force. Build with `CONTRACTS_FULL` and read `contracts`.

For either mutation tool, start with an exact method name, qualified name
such as `Discounts::Discount` or full signature. Omitting `method` scans
the assembly for supported targets and may exceed the call deadline.

### Build settings and time limits

All six tools build Release in a fresh temporary artifacts directory.

For projects with conditional contracts or spec files, `prove_project`,
`mutate_project` and `mutate_contracts` accept MSBuild properties. For example,
if your project uses `-p:ProofBuild=true`, send

```json
{"project": "Rules.csproj", "properties": {"ProofBuild": "true"}}
```

Use simple string values, one per property. These are global MSBuild properties,
so they can override values set in the project. The server controls the configuration,
framework and build paths. Inspect `buildWarnings` when the build omits
`CONTRACTS_FULL`. A successful report covers only the checks in that build.
Verify the expected methods are present even when the symbol is defined.

| Setting | Value |
| --- | --- |
| Native width | The host's by default. Pass an array such as `[32, 64]` to `widths` to select others. |
| Time for each solver query | 15 seconds |
| Time for a call | Two minutes by default. For the two proof tools, `budgetMs` sets the total build and proof deadline in milliseconds. It must be positive. |
| Objects the prover may consider | Four additional objects per type and four arrays per element type by default. For the two proof tools, set `objectLimit` to raise this. It must be positive. |

#### When time runs out

If the proof deadline expires, read the completed independent results in
`checks`. The report also contains these fields:

| Field | Value |
| --- | --- |
| `partial`, `timedOut` | true |
| `expectationsMet` | false |
| `running` | Active signatures and widths. |
| `pendingDependencies` | Results still awaiting other checks. Methods that call each other, and the callers of those methods, stay here until the whole cycle has been rechecked. |

Treat running, pending and missing checks as unresolved.

After you update the tool, reconnect the MCP server. A server that started from
the old version returns an error that says so.

If the build itself times out, the call returns an error because no proof
results exist yet.

#### Temporary files

The tools delete temporary projects and build outputs after the call. Source
locations for `Checks.cs` and `Checks.fs` refer to the submitted text. Unsaved
editor buffers are outside the proof. To keep a spec, add it to a specs project
and use `prove_project`.

### Results and trust boundaries

The tools return the [CLI JSON report](reference/reports.md#json-reports) or the corresponding
[mutation report](reference/reports.md#mutation-reports). A refutation
is a proof result. Build and setup failures return an MCP tool error.

**Use only with trusted projects, dependencies and spec source.** The server
restricts the selected project to a .csproj or .fsproj under its root and
rejects symlink paths below it. That limits which project you can name. It
doesn't contain the build. Builds can:

- run arbitrary MSBuild targets, analyzers and generators
- access other projects
- restore packages
- write elsewhere

The temporary directory provides cleanup only. No tool uses `--replay`.
