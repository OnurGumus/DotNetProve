# DotNetProve over MCP

The local Model Context Protocol (MCP) server lets an agent build a saved
project and ask DotNetProve to check it. Start with [the skill and a first
proof](agents/index.md), or follow the setup for [Codex](agents/codex.md)
or [Claude Code](agents/claude-code.md). Use only trusted projects and spec
source. Builds can execute code with your permissions.

[Connect a client](#connect-a-client) · [Temporary specs](#check-a-temporary-spec) · [Mutation testing](#check-specification-strength) · [Workflows](#discover-and-verify-a-workflow) · [Races and deadlocks](#check-a-race-and-its-fix) · [Tools](#tools)

## Check specification strength

An applicant qualifies with income **at most 10,000**. Would
`rejectsHighIncome` catch a bug in `eligible` that rejects someone earning
exactly 10,000? With this checkout as the server root, call
`prove_project` on the [F# spec](../tests/mutation-fsharp/Specs.fs).

```json
{"project":"tests/mutation-fsharp/Mutation.fsproj","method":"rejectsHighIncome","widths":[32,64]}
```

`rejectsHighIncome` proves at both widths. Now call `mutate_project` with
`"method":"eligible"`. DotNetProve tries changes inside `eligible` and
rechecks the unchanged `rejectsHighIncome` spec.

```json
{"project":"tests/mutation-fsharp/Mutation.fsproj","method":"eligible","widths":[32,64]}
```

Find `decimal <= -> <` in `mutations`. At `income = 10000`, the original
`eligible` returns `true` and the version with `<` returns `false`.
`rejectsHighIncome` returns `true` without calling `eligible` at that income.
The mutation `survived` at both widths.

Repeat the `mutate_project` request with `"method":"exact"`. The function
`exact` makes the same decision as `eligible`, but its spec `cutoff` checks
both acceptance and rejection. Expect four `killed` results per width.
[Compare the two specs](specs.md#checking-spec-strength-with-mutations).

### Which guarantees do callers use?

Call `mutate_contracts` on the [C# callee](../tests/mutation/Discounts.cs).
The project enables `CONTRACTS_FULL` so the compiled assembly retains the
contracts.

```json
{"project":"tests/mutation/Mutation.csproj","method":"Discounts::TwoGuarantees","widths":[32,64]}
```

Read `contracts[].callers` for each omitted `Ensures` clause. Both
`Receipt` and `Limit` check that the discount is at most the price.

| Guarantee withheld | Effect on the two caller proofs |
| --- | --- |
| Discount is nonnegative | `preserved` at both widths. These callers only use the upper bound. |
| Discount is at most the price | `required` at both widths. The remaining contract permits a larger discount. |

Other callers may rely on nonnegativity. Keep the public guarantees intact.
A failure under the weaker contract does not establish a bug in the
[actual calculation](specs.md#which-guarantees-do-callers-need).

Both analyses are opt-in. They change what the prover evaluates symbolically
and leave source and assemblies untouched. Inspect `errors`, `counts` and
the individual rows even when `expectationsMet` is false. A surviving
change or preserved proof is a normal [mutation result](cli.md#mutation-reports).
Missing, uncovered or inconclusive results leave the question open.

## Discover and verify a workflow

Can a requester approve their own expense after a colleague reopens it?
With this checkout as the trusted server root, call `discover_rules` on the
[expense transition](../tests/histories-identities/Orders.fs).

```json
{
  "project": "tests/histories-identities/Specs.fsproj",
  "method": "apply",
  "initial": "initial",
  "widths": [32, 64]
}
```

Inspect `discovery.methods[0].advice`. The `Workflow` entry describes the
starting record. Look for the `Invariant` entry
`When Status = Approved, Requester <> Approver.` Review its draft `spec`
against the policy. A `Witness` shows a concrete path. An `Incomplete`
entry leaves part of the analysis unresolved.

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
original requester. Then use `"method":"selfApproval"` to check the
faulty transition named `broken`. Look for `refuted` and a history in
`problems[0].counterexample`.

```text
Submit(UserA) → Reject(UserB) → Reopen(UserC) → Approve(UserA)
```

With DotNetProve 0.1.8 or newer, use `prove_project` to check a
[workflow with data](proofs.md#guards-and-data-carrying-states).
For `tests/histories-data-fsharp/Specs.fsproj`, compare `positiveAmount`
with `zeroShipment`. The second rule fails when the guard accepts a zero
payment followed by a shipment. Look for both commands in the history.

For [experimental ownership checks](specs.md#checking-ownership-transfers),
try `tests/no-escape/Specs.csproj` with `LastUse` and `ReuseView`.
Use matching annotations and check the individual verdicts at both widths.

For a C# [decision table](specs.md#checking-decision-tables), use
`tests/decisions/Specs.csproj` with `prove_project`. The `Approval` check
passes. The `Conflict` check reports overlapping rules for a reviewer
handling their own request.

## Check a temporary spec

Ask a coding agent to *check whether every integer passed to Counter.Next gives
a larger result, show a counterexample if it fails, and leave the project alone*.
The agent can call `prove_temporary` with a complete source file. This example
assumes a public `Counter.Next(int n)` that returns `n + 1` in an unchecked C# project.

```json
{
  "project": "src/Counter/Counter.csproj",
  "spec": "static class Checks { [Prove] static bool Larger(int n) => Counter.Next(n) > n; }"
}
```

The result is `refuted` with `n = 2147483647`. After you [widen the result
and convert `n` before adding one](agents/index.md#check-the-fix), send
the same spec again. Each call rebuilds from disk. In F#, use a complete module.

```fsharp no-check reason="Temporary spec compiled against the target MCP project"
module Checks

[<Prove>]
let larger (n: int) = Counter.next n > n
```

To check the [radio example](../tests/radio/Rotation.fs) without changing
the project, name the helper in the request. The same `opaque` argument
works on `prove_project`.

```json
{
  "project": "tests/radio/Radio.fsproj",
  "opaque": ["Rotation::fingerprint"],
  "widths": [32, 64],
  "spec": "module Checks\nopen Radio\n[<Prove>]\nlet freshIsOnTime catalog song = Rotation.choose catalog song <> FreshPick || not (missedSlot catalog.LastAired song)"
}
```

Expect `conditional` and check `opaqueAssumptions` for the helper signature.
An alternative is to put `[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]`
on a single spec. Review [purity, nulls and Release inlining](support.md#opaque-deterministic-helpers)
before relying on a result.

## Check exception contracts

Use DotNetProve 0.1.7 or newer for these examples. The 0.1.6 server
can omit exception checks from a project report and lacks
the annotations for temporary specs. Check that `tools/list` describes
all three markers on `prove_project` and `prove_temporary`.

With this repository as the server root, call `discover_rules` on
[`Examples.Divide`](../tests/discovery/Examples.cs), which returns `100 / n`.

```json
{"project":"tests/discovery/Discovery.csproj","method":"Divide","widths":[32,64]}
```

Look in `discovery.methods[].suggestions` for `Throws` with
`DivideByZeroException`. Keep all types in a suggested list together.
A list allows normal returns. It cannot tell you that zero must be rejected.

To check the three claims separately, call `prove_temporary` with the same
`project`, `widths: [32, 64]`, and this complete C# file as `spec`.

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

Expect `proved` for each method at both widths in `checks[]`. Remove the
nonzero assumption and the prover reports division by zero at `n = 0`.
Change the rejection call to `Examples.Divide(1)` and the prover reports
a normal return. Both typed checks require exact exception types.

For a saved spec, call `prove_project` with its method name. For example,
[`RejectNegative`](../tests/csharp/MustThrow.cs) checks every negative input.

```json
{"project":"tests/csharp/Specs.csproj","method":"RejectNegative","widths":[32,64]}
```

Check the method, width and individual `status` even when
`expectationsMet` is true. Try `AcceptsZero` in the same project.
Its expected failure counts as a passing test, but the claim is
`refuted` at zero. A missing check leaves the claim open.
See [exception contracts and their limits](specs.md#allowing-specific-exceptions).

## Check a race and its fix

Try asking *“Can two callers lose an increment across an await? Show me
the failing schedule and check the atomic version on the same counter.”*

Use `prove_project` for an existing [concurrency spec](concurrency.md).
With the checkout as the trusted root, pass the name of the Boolean spec,
such as `AsyncLostUpdate`. The worker method `Increment` alone does not
specify the initial count, number of callers or required result.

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

Read `problems[0].schedule` in order. A and B follow delegate order.
This spec takes no parameters, so `inputs` is empty. The
[spec](../tests/concurrency/Async.cs) creates one shared counter at zero.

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
Run the same request with these method names to compare outcomes.

| Method | Status at each width | What to report |
| --- | --- | --- |
| `AsyncAtomic` | `proved` | With `Interlocked.Increment`, the final count is two and the two results differ for all modeled schedules. |
| `AsyncUnknownWait` | `skipped` | `Task.Delay` is outside [async coverage](concurrency.md#async-coverage). Leave the claim unresolved. |
| `DeadlockIfReversed` | `refuted` | The synchronous workers deadlock for `key = 42` and `reverse = true`. Read the lock acquisitions in `schedule.steps` and the wait cycle in `problems[0].message`. |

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

Expect `lost` to be refuted and `fixedCount` to be proved. A refutation
is a normal tool response. Inspect each status even if `expectationsMet`
is true. A proof covers the exact worker count, shared state and allowed
inputs under [sequential consistency](concurrency.md#what-the-proof-covers).
The server returns one witness per distinct failure and does not replay it.

## Connect a client

Start the local stdio server with `dotnet prove mcp --root /path/to/trusted/repo`.
The root defaults to the working directory. The client starts the server and
communicates over stdin and stdout. Running it in a terminal waits silently
for a protocol message.

With an installed CLI that includes MCP, register it from a trusted repository.

```sh
codex mcp add dotnet-prove -- dotnet prove mcp --root "$PWD"
```

For a client using an `mcpServers` configuration, replace the example path
with your trusted repository.

```json
{
  "mcpServers": {
    "dotnet-prove": {
      "type": "stdio",
      "command": "dotnet",
      "args": ["prove", "mcp", "--root", "/path/to/trusted/repo"],
      "tools": ["discover_rules", "prove_project", "prove_temporary", "mutate_project", "mutate_contracts"]
    }
  }
}
```

From source, run `dotnet build src/DotNetProve -c Release` once. Replace
`"prove"` in the arguments with the absolute path to
`src/DotNetProve/bin/Release/net10.0/DotNetProve.dll`. Make Z3 available to
the server through PATH or an absolute `Z3` path. Other stdio clients can
launch the same command with an absolute root.

After upgrading, reconnect the client and check `tools/list` for all five
tools and their `widths` arguments. A client can cache the older tool list.
If necessary, start a new session and check the executable path and tool
allowlist in the client configuration.

## Tools

### Rule discovery

- `discover_rules(project, method, initial?, widths?, framework?, budgetMs?)`
  runs [discovery](specs.md#discovering-business-invariants) on the named
  method. For [exception discovery](#check-exception-contracts), look for `NoThrow` or a complete
  `Throws` declaration in `discovery.methods[].suggestions`. Check `MustThrow` explicitly.
  Choose a workflow start by enum member, union case or initializer
  name. The default budget is 15,000 ms per method. Review and compile
  accepted drafts before calling `prove_project`. A method with no findings
  has a `No suggestion` entry in `discovery.methods[].advice`. It lists
  failed trials or explains that no inference pattern matched. Discovery
  success alone leaves the policy unverified.

### Temporary and saved specs

- `prove_temporary(project, spec, language?, framework?, widths?, opaque?, objectLimit?, budgetMs?, requireUnconditional?)` creates a temporary
  SDK project referencing the target. It supplies the annotations, enables
  `CONTRACTS_FULL` in the temporary project and checks its specs against the
  target's public API. The language defaults to the project's language
  (`csharp` or `fsharp`). It builds the target with its own NuGet settings,
  then compiles the spec for the same framework with the target's evaluated
  `Nullable` setting against the resulting DLLs. Only the temporary project
  receives the supplied annotations.
  Define a temporary `StateMachine` spec, its step and any
  [checked invariant helpers](proofs.md#strengthening-a-workflow-with-a-checked-invariant)
  in the same type or module. Specify a framework for multi-targeted projects.
  For both proof tools, `checks[].message` includes any [inferred bounds](proofs.md#automatic-bounds-for-workflow-states)
  used in a proof, including [comparisons between fields](proofs.md#comparing-fields-and-nested-payloads).
  Check whether a comparison requires a non-null payload. Write an edge
  spec for [identity preservation](proofs.md#identity-retries-and-balances).
  The extra `--infer` report is available through the CLI.
  A hypothetical predecessor on a `skipped` check leaves
  the rule unresolved. Look for a history on a `refuted` check.
- `prove_project(project, method?, framework?, widths?, opaque?, objectLimit?, budgetMs?, requireUnconditional?)` checks the project's existing
  specs and contracts. An exact method name selects all matching overloads
  and their proof dependencies. Specify a framework for multi-targeted projects.
  The project must enable `CONTRACTS_FULL` to include conditional contracts.

For [workflow reachability](business-rules.md#finding-a-reachable-state)
read `checks[].status` and `checks[].witness`. A spec calling an opaque
deterministic helper can prove conditionally. Read the helper signatures
in `checks[].opaqueAssumptions` and the assumption in the message.
`checks[].assumptions` also lists each [`Assume` the proof takes on trust](specs.md#which-assumptions-does-a-proof-trust)
and each [trusted contract](specs.md#trusting-a-contract-for-outside-code).
Pass `requireUnconditional: true` to set `expectationMet` to false on conditional proofs.

### Mutation checks

- `mutate_project(project, method?, framework?, widths?)` tests symbolic edits
  to an implementation against its contracts and direct specs. Read `mutations`.
  For a StateMachine transition, inspect `killedBy` and `unresolved` on
  each [guard mutation](specs.md#workflow-guard-mutations).
- `mutate_contracts(project, method?, framework?, widths?)` withholds one
  callee guarantee at a time from direct checked callers. It keeps all
  `Requires` in force. Build with `CONTRACTS_FULL` and read `contracts`.

For either mutation tool, start with an exact method name, qualified name
such as `Discounts::Discount` or full signature. Omitting `method` scans
the assembly for supported targets and may exceed the call deadline.

### Build settings and time limits

All five tools build Release in a fresh temporary artifacts directory.
The host native width is the default. Pass an array such as `[32, 64]` to
select widths. Each solver query has 15 seconds. Calls default to two minutes.
For the two proof tools, `budgetMs` sets the total build and proof deadline
in milliseconds. Set `objectLimit` to raise the default of four additional
objects per type and four arrays per element type. Both limits must be positive.

If the proof deadline expires, read the completed results in `checks`.
These include rules whose dependencies have already been verified, with
any inherited assumptions in `opaqueAssumptions`. The report sets
`partial` and `timedOut` to true and
`expectationsMet` to false. `running` lists active signatures and widths.
`pendingDependencies` lists results still awaiting other checks. Mutually
recursive methods and their callers remain pending until the whole cycle
has been rechecked. Treat pending, running and missing checks as unresolved.
If the build itself times out, the call returns an error because no proof
results exist yet.

The tools delete temporary projects and build outputs after the call. Source
locations for `Checks.cs` and `Checks.fs` refer to the submitted text. Unsaved
editor buffers are outside the proof. To keep a spec, add it to a specs project
and use `prove_project`.

### Results and trust boundaries

The tools return the [CLI JSON report](cli.md#json-reports) or the corresponding
[mutation report](cli.md#mutation-reports). A refutation
is a proof result. Build and setup failures return an MCP tool error.

**Use only with trusted projects, dependencies and spec source.** The server
restricts the selected project to a .csproj or .fsproj under its root and
rejects symlink paths below it. Builds can run arbitrary MSBuild targets,
analyzers and generators, access other projects, restore packages and write
elsewhere. The temporary directory provides cleanup only. No tool uses
`--replay`.
