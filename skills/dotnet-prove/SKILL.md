---
name: dotnet-prove
description: >-
  C#/F# proofs, counterexamples,
  Contracts, Requires, Ensures, invariants, NoThrow, Throws, MustThrow,
  NoOverflow, purity, determinism, allocation, ownership, Owned, Borrowed,
  BorrowedMut, BorrowedReceiver, AssumeBorrowedReceiver, TrustBorrowedGetters,
  TrustBorrowedReceiver, Trusted, trust policies, dotnet-prove.json, CheckOwnership,
  scoped spans, ScopedRef, NoEscape, Zero scopes, arenas, use after move, business rules, decision tables, workflow diagrams,
  JSON policies, RulesEngine, event-sourced aggregates,
  concurrency, async loops, Queue, Stack, PriorityQueue, races, deadlocks,
  mocks, call sequences, loop inference, sliding windows,
  linked lists, trees, tries, graphs, grids, sorting, interval packing, C#/F# unions,
  F# records, FSI quotations, active patterns, Choice, higher-order functions,
  lists, folds, closures, computation expressions,
  FsToolkit.ErrorHandling, taskResult, asyncResult, contract inference,
  equivalence, reachability, opaque calls, proof coverage, CRAP,
  mutation testing, MCP, skipped proofs.
---

# Write and verify .NET contracts

For an [F# quotation in FSI](https://onurgumus.github.io/DotNetProve/reference/cli.html#check-a-quotation),
run `dotnet prove fsi` or `dotnet prove fsi --exec Check.fsx` for a trusted script.
Open `DotNetProve.Quotations` and use `prove <@ fun (x: int) -> x + 1 > x @>`.
Only `Proved` establishes the property. Inspect `Counterexample` inputs and
leave `Unsupported` and `Unresolved` open. FSI exit zero alone proves nothing.
To test a quoted postcondition, use `mutate implementation postcondition`.
The postcondition takes the inputs followed by the result. Inspect `Analyzed`
for surviving edits. Leave `Incomplete` and `NotAnalyzed` open and report
any counterexample to the original. Use a compiled spec for calls to application code.

## Set up proof attributes

Reuse the project's existing annotations. If an SDK-style C# or F# project
needs attributes such as `Prove` or `NoThrow` for the first time, prefer
[`DotNetProve.Annotations`](https://onurgumus.github.io/DotNetProve/how-to/specs.html#nuget-packages-for-c-and-f)
with `PrivateAssets="all"`. Match the prover version (0.1.26 or later).
The package compiles the marker source into the project and handles F#
file order. Use only one source of markers per project.

For an older tool or a project that avoids package references, generate
`Prove.cs` with `dotnet prove annotations csharp` or `Prove.fs` with
`dotnet prove annotations fsharp`. MCP `prove_temporary` supplies its own
annotations.

## Put guarantees where callers use them

When implementing or fixing a C# method or F# function, look at its callers
and the project's existing annotations. **Put stable guarantees directly on
the code you change.** Choose the smallest set that expresses the intended
behavior. For a review or verification-only task, suggest concrete annotations
at the relevant method and leave the source unchanged.

1. **State the caller's obligation.** Use `Contract.Requires` for a genuine
   input requirement. Keep runtime guards. If an API accepts invalid data
   and returns an error, cover that outcome in the contract. A precondition
   excluding it would change the API. Keep scenario-specific assumptions
   in the spec that needs them.
2. **Promise an observable result.** Use `Contract.Ensures` with
   `Contract.Result<T>()` for normal returns and `Contract.OldValue` for
   changes to state. Express the rule independently of the algorithm.
   For a withdrawal, promise the exact balance change. Put the lasting
   balance bounds in an [object invariant](https://onurgumus.github.io/DotNetProve/topics/type-contracts.html#object-invariants)
   using `Contract.Invariant` in a `[ContractInvariantMethod]` method.
   Use `Contract.Assert` for a fact needed at a specific point.
3. **Choose attributes for the risks in this change.** For a calculation
   that must never wrap, add `[NoOverflow]` or `[<NoOverflow>]`. Check
   escaping exceptions with `NoThrow` or the permitted `Throws` list.
   For a query, use `Pure` when it must leave existing state unchanged and
   `Deterministic` when results must be repeatable. Add `NoAlloc` only
   for an allocation guarantee. A Boolean decision can legitimately return
   false. Putting `[Prove]` on it would demand true for every allowed input.
4. **Describe who can use mutable data.** When an API passes a buffer,
   collection or mutable object, check whether the caller keeps it,
   lends it for editing or hands it off. Express that decision on the
   signature using the [ownership contracts below](#choose-ownership-and-borrowing-attributes).
5. **Check the implementation and its callers.** A method with emitted
   contracts is checked directly. At a checked call site the caller must
   establish the preconditions and can rely on the postconditions.
   Verify each side, including helpers whose promises the proof uses.
   To model a database or HTTP call locally, put `Prove.UseContract`
   after the clauses and name a [ContractModel witness](references/checks.md#trusted-contracts).
   Report the dependency on the method and callers that use its guarantee.
   For a service with a cursor or a write followed by a read, use a
   [stateful model](references/checks.md#stateful-models-and-call-checks).
   To verify retry or cancellation handling, throw the expected exception
   in the model and directly await the target in a sequential spec.
   For proof-local mock responses, use `Prove.Setup` or `Prove.SetupSequence`
   with [Returns or Throws](references/checks.md#mock-responses). Report
   the `callSetup` assumption and check an incorrect argument or missed call.
   For different responses by argument, use disjoint `Setup` rules for the
   same target. Check that every call matches and every rule is reachable.
   To compute a result from each invocation, use a typed callback such as
   `.Returns((int id) => id + 1)` with all the target's arguments in order.
   To throw on selected arguments, chain `.ThrowsWhen<ArgumentException>(id => id < 0)`
   before `.Returns(...)`. Check both the handler and the successful result.
   For bounded async retries, check early success, exhaustion and one extra
   attempt. A path exceeding 32 backward branches leaves the check unresolved.
   For exact order and repetitions, put `Prove.CalledInSequence` at the
   end of each path that needs the check. To distinguish repeated calls
   by argument, use `Prove.Call("Audio::Send", sessionId, 0)` inside it.
   Use `Prove.CalledWith` to check the arguments passed in one invocation.
   Pair it with `CalledExactlyOnce` when duplicates would be a bug.
   Use `--check-callers` to include unannotated direct callers of emitted
   `Contract.Requires` clauses. With `--only`, select the caller by its
   source name, including for calls after an await or inside a lambda.
   `skipped: did not run` means the caller never invoked that lambda.
   Check the code that does.
   If a valid call fails, investigate the code and contract. Preserve the
   intended domain when fixing either one.

When the intended contract is unclear, [discover candidates](references/checks.md#discover-contracts)
with `--suggest --only MethodName`. Compare them with requirements and callers.
After adding justified guarantees, rebuild and rerun without `--suggest`.

See the [C#](references/csharp.md) and [F#](references/fsharp.md) examples
for pricing contracts and buffer ownership. Import `System.Diagnostics.Contracts`
for Code Contracts.
[Append `CONTRACTS_FULL`](https://onurgumus.github.io/DotNetProve/how-to/specs.html#set-up-contracts)
to `DefineConstants` in the proof build of each project declaring contracts
or `Pure`. Keep the ordinary runtime build unchanged. A method marked
`NoThrow` can still appear in the report when its `Ensures` compiled away.

Use a separate `[Prove]` or `[<Prove>]` Boolean spec for a property spanning
calls, a comparison with an independent model, or code you cannot annotate.
A spec can also check a business rule beyond what the public API promises.
Use the specialized checks below for workflows, schedules and other claims.

## Choose ownership and borrowing attributes

For [experimental ownership checks](https://onurgumus.github.io/DotNetProve/topics/ownership-transfers.html),
choose the access the operation needs. Follow the reference through the
caller, including saved aliases and any returned view.

| Intended use | Signature |
| --- | --- |
| Verify that interface or virtual implementations borrow `this` for reading | `[BorrowedReceiver]` on the method or getter |
| Trust one external overload in this caller | `[AssumeBorrowedReceiver]` on the caller. Report the conditional proof and [unchecked implementations](references/ownership.md#ownership-and-borrowing). An unsupported instruction can hide a later write |
| Approve a reviewed receiver contract across callers | Choose an exact `[assembly: TrustBorrowedReceiver(...)]`, `TrustBorrowedGetters` or a [shared policy](references/ownership.md#ownership-and-borrowing). Check the scope before approving setters. |
| Read without retaining, moving or mutating the input | `[Borrowed]` |
| Edit temporarily, then let the caller reuse the owner | `[BorrowedMut]` |
| Replace an owned array or object and restore a live owner on normal return | `[BorrowedMut] ref` on a direct variable |
| Read an array or object passed by readonly reference | `[Borrowed] in` |
| Pass a number by `ref`, `out`, `in` or `ref readonly` | No attribute. The modifier gives exclusive or read-only access |
| Take ownership and invalidate the caller's old aliases | `[Owned]` on the parameter |
| Give the caller a fresh object or transfer a live owner back | `[return: Owned]` |
| Return a shared view tied to an input | `[return: BorrowedFrom(nameof(data))]` with `[Borrowed]` |
| Return an exclusive writable view | `[return: BorrowedMutFrom(nameof(data))]` with `[BorrowedMut]` |

Name every possible source of a returned view. Use `Owned` and
`BorrowedMut` only when callers can grant exclusive access, including
reachable mutable children. These are entry assumptions with no runtime
enforcement. If sharing is allowed, keep aliases in scope.

Check the marked signatures and add `[CheckOwnership]` to callers without
ownership markers. For F#, use `[<CheckOwnership>]` and keep ownership
signatures visible with `MethodImplOptions.NoInlining`. Include helpers taking
numbers by `byref`, `outref` or `inref`. Try using an old
alias after a move and a saved view after an edit. Use scalar `Contract.Result` or `Contract.OldValue` in the
same build to verify bounds and values. Run `--check-callers` to check
preconditions in callers marked only for ownership.

For a static helper taking `scoped` spans or F# `[<ScopedRef>]` spans,
[check the caller](references/ownership.md#arrays-and-slices) to infer which
inputs need exclusive access. Keep explicit markers on proof entry points.

## Choose a claim

State the guarantee, the allowed inputs and the source of each assumption.
Look for existing specs, project build settings and repository proof commands.
Keep the claim independent of the implementation. Ask which incorrect
implementation could still pass it. For example, a zero discount is always
within bounds but rarely implements the requested pricing rule.

Read the reference for the task before selecting a specialized check.

| Task | Reference |
| --- | --- |
| Pick an attribute, check an interface, infer contracts, compare implementations or test spec strength | [Checks, discovery, EquivalentTo, mutation testing and proof shims](references/checks.md) |
| Diagram a workflow, check RulesEngine or external JSON rules, or verify a policy, decision table, aggregate decision and fold, or command history, including C# 15 unions | [Business rules, StateMachine and discovery](references/workflows.md) |
| Check a move, returned view, collection loan, Zero temporary or explicit arena scope or directly awaited request helper | [Ownership, borrowing and NoEscape](references/ownership.md) |
| Check invalid inputs, handlers, cancellation, ZeroExceptionHandling, native cleanup, exception promotion failure or Zero Catch.Run | [Throws, MustThrow and NoThrow](references/exceptions.md) |
| Prove a C# or F# algorithm, infer loop invariants or check window scores, recursion, linked structures, tree traversals, tries, balanced stack folds, weighted graphs, grids, sorting or interval scans | [Algorithm proofs and data structures](references/algorithms.md) |
| Model record copies, aliases, F# Choice, active patterns, list pipelines, folds, callback purity, queues, stacks, priority queues, dictionaries or sets, or use text, dates and IDs | [Collections and F# patterns](references/collections.md) |
| Investigate shared state, async races or deadlocks | [ConcurrentProve and ConcurrentAsync](references/concurrency.md) |

Check the matching annotation file before using a specialized attribute.
When a marker is missing, use an explicit spec if it expresses the same claim.
For concurrency, use a matching build and annotations. An ordinary `[Prove]`
spec that calls the workers in sequence cannot establish schedule safety.

## Build and check

If the [DotNetProve MCP server](https://onurgumus.github.io/DotNetProve/reference/mcp.html) is available and the project
and code are trusted, use `prove_project` to check saved contracts, attributes
and specs. Use `prove_temporary` for a one-off check of a public API. Send a
complete C# file or F# module with a spec. Annotations are supplied for the
temporary check, which inherits the target's `Nullable` setting. Both tools
build in Release. For conditional builds, pass the project’s MSBuild settings
such as `"properties": {"ProofBuild": "true"}` to `prove_project` or either
mutation tool. Read `buildWarnings` and confirm all expected checks appear.
With the optional `DotNetProve.MSBuild` package, run `dotnet build -p:Prove=true`
to check a separate proof build with the pinned tool. Keep its version
aligned with `DotNetProve.Annotations`.
`dotnet prove skill` prints the packaged directory. Refresh any separate
skill copy after updating the tool.

For a pure, total static helper over strings, bools, chars, integers or enums, pass
`opaque: ["Rotation::fingerprint"]` to either tool or use
`[<OpaqueDeterministic>]` with `NoInlining` on the helper. Read
[`opaqueAssumptions` and conditional verdicts](references/checks.md)
even on refutations. Both tools accept `objectLimit` (default 4) and a
total `budgetMs` (default 120000). On a partial report, inspect `checks`.
Treat `running`, `pendingDependencies` and missing checks as unresolved.
On the command line, `--budget <ms>` limits the whole run and still reports the
finished checks. `--timeout` limits only one solver query. For an
`out of memory` result, check the [per-process limit](https://onurgumus.github.io/DotNetProve/reference/cli.html#set-limits)
and reduce `--jobs` before increasing `--solver-memory MB`. An exhausted
workflow query leaves `--suggest` incomplete. A failed optional `--infer`
query can leave a check with a verdict and no suggestion.
If a call says the tool was updated, ask the user to reconnect the MCP server.
Mark a managed async method or F# task with `Prove` to check preconditions
across direct awaits. Recheck mutable fields after suspension and at each
loop test, even when the loop never awaits. See
[async loops and queue counts](references/checks.md#async-loops-and-queue-counts).
When a spec is skipped because it reaches a method the prover can't
read, state a [trusted contract](references/checks.md#trusted-contracts) with
`[AssumeContract("Shop.Orders.Client::Send")]`. Include the target's namespace
even when the contract is in the same namespace. For different responses in
different proofs, [scope each witness to a spec](references/checks.md#trusted-contracts)
with a second argument. A `PROVE012` warning means
the caller was checked without that contract. Correct the name and rerun
both checks. Take the clauses from documentation or
tests and tell the user that the real method was not checked.
Put justified input restrictions in the spec's own body. An `Assume` in a helper
or after a contract block makes the proof `conditional`. Report every entry in
`checks[].assumptions`, and pass `requireUnconditional: true` or
`--require-unconditional` when the user needs a proof without them.
For a project that accepts reviewed dependencies, follow its
[approval policy](references/checks.md#approve-external-contracts). Use
`--require-trusted` or `requireTrusted: true` to reject unapproved dependencies.
Keep approval scoped to what the user reviewed. When asked to trust all
effects at a named dependency, see [`Contracts.All`](references/checks.md#approve-external-contracts).
Treat undeclared results as fresh unknowns, even for repeated calls.
Inspect each `status`, `diagnostics` and `problems`. An expected failure or
skip can satisfy `expectationsMet`. Check a referenced project's invariants
separately when the result depends on them.

Use the repository's tool and SDK when available. The prover reads compiled
IL. Rebuild after each edit and use the DLL containing the annotated code.
Use the project's existing proof configuration. For a new example project,
put this in the project file to retain the contract calls during verification.

```xml
<PropertyGroup Condition="'$(ProofBuild)' == 'true'">
  <DefineConstants>$(DefineConstants);CONTRACTS_FULL</DefineConstants>
</PropertyGroup>
```

Here `ProofBuild` is a custom project property. If you use MCP, ensure its
Release build also emits the contracts or run the CLI against the proof
build. For the C# example in a project named Specs targeting .NET 10, run
these commands from the project directory.

```sh
dotnet build -c Release -p:ProofBuild=true -o bin/proof
dotnet prove bin/proof/Specs.dll --only Discount
dotnet prove bin/proof/Specs.dll --only NetPrice
dotnet prove bin/proof/Specs.dll
```

- `--only` matches the exact, case-sensitive method name. Run the relevant
  assembly without the filter before claiming the whole suite passed.
- Use [`--infer`](https://onurgumus.github.io/DotNetProve/topics/discover-contracts.html#inferring-contracts)
  with `--only` to suggest preconditions and postconditions. A proposed guard
  can narrow the domain. Check it against the intended inputs and callers,
  then rebuild and prove the edited code without `--infer`.
- If a check needs more objects than modelled, retry with a larger
  [`--object-limit`](https://onurgumus.github.io/DotNetProve/reference/objects.html#following-object-references).
  The default allows four additional objects per type. Exhaustion leaves
  the claim open.
- Native integers default to the host width. Use `--widths 32,64` when both matter.
- If the CLI is unavailable and you have a DotNetProve checkout, replace
  `dotnet prove` with `dotnet run -c Release --project /path/to/DotNetProve/src/DotNetProve --`.
  Use the .NET 10 SDK or newer and Z3 on PATH, in `Z3`, or via `--z3`.
- Prefer the checkout matching the prover for `annotations/` and `docs/`.
  When using a symlinked skill, resolve its directory and look two levels up
  for the checkout. The online [CLI](https://onurgumus.github.io/DotNetProve/reference/cli.html)
  and [spec guide](https://onurgumus.github.io/DotNetProve/how-to/specs.html)
  describe the main branch.

## Interpret and iterate

- **[Line coverage](references/checks.md#measure-proof-coverage)** — If the MCP tool lists `lineCoverage`, set it to `true`
  on `prove_project` or `prove_temporary`. Read the saved target's [per-file
  results](https://onurgumus.github.io/DotNetProve/reference/mcp.html#inspect-line-coverage)
  in `lineCoverage.files`. Line numbers start at one. Use `evidence[].check`
  as a zero-based index into `checks[]` to identify the guarantee and assumptions.
  Use `lineCoverage.summary.modules` for module scores. From the CLI use
  [`--coverage`](https://onurgumus.github.io/DotNetProve/reference/cli.html#proof-coverage-and-crap)
  and any requested `--min-line-coverage` or `--max-crap` thresholds (MCP
  `minLineCoverage`, `maxCrap`). Use `--min-branch-coverage` for branch
  outcomes. Read `summary.methods[].guarantees` in the context of the caller.
  Compare a saved `--save-baseline` with `--baseline file --fail-on-regression`
  or limit the gates to rebuilt edits with `--diff ref`. If available, call
  `suggest_proof_targets` for ranked gaps. Resolve branch evidence using
  that response's own `checks[]` and inspect each width. Set `withMutations` to true on it
  or `prove_project` for a combined run (CLI `--with-mutations`). Report
  unresolved edits separately. Check `summary.violations` and individual
  verdicts. Use `ExcludeFromCodeCoverage` only for intended exclusions.
  Leave missing, unavailable and unknown coverage open. In VS Code, run
  [Toggle Proof Coverage](https://github.com/OnurGumus/DotNetProve/blob/main/vscode/README.md#proof-coverage).
  Green marks unconditional coverage. Symbolic paths can use summaries and
  static analysis can include infeasible flows. Check runtime reachability
  separately and use mutation analysis to assess spec strength.

- **Microsoft RulesEngine** — Check [JSON conditions](references/workflows.md#check-microsoft-rulesengine) with `rules-engine`. Confirm the input model, enabled rules and whether the policy allows multiple or zero matches.
- **Workflow diagrams and external policies** — Use [`--workflow policy.json`](references/workflows.md#diagram-a-workflow) for Mermaid or JSON. Check the target, initial state, rule IDs and widths. A diagram alone proves no policy.
- **Workflow checks** — For a state that should be possible, use
  `[Reachable]` and inspect the history in `witness`. For a list-backed
  queue, check capacity with `[Invariant]`. Tie model results to the actual
  transition by [checking a projection](references/workflows.md).
- **Conditional results** — Name every assumption, including
  [opaque helpers and trusted contracts](references/checks.md). A successful check under those
  assumptions leaves the real helper's behavior unverified.

- **Approved assumptions** — VS Code can show Proven when JSON reports
  `conditional`. Check `expectationMet` with `--require-trusted` and inspect
  each `assumptions[].accepted`. Report the conditional status, approved facts
  and unchecked bodies. One unapproved dependency keeps CodeLens Conditional.
- **Counterexample** — Record the input and failing obligation. Check the
  requirement, assumptions, integer widths and rounding. Read each JSON
  `explanations` path with its own input and matching source. The steps are
  symbolic. For managed F# Boolean specs, VS Code can [draft an Unquote test](https://github.com/OnurGumus/DotNetProve/blob/main/vscode/README.md#generate-an-unquote-regression-test)
  for a concrete false return. A [short F# list witness](https://onurgumus.github.io/DotNetProve/topics/replay.html#f-list-counterexamples)
  can include record fields, union tags and exact decimal amounts. Check the
  first differing input position for an exact filter or the first lost
  match for filter monotonicity. A length alone leaves
  the elements unknown. When a list example compares string references,
  use replay on trusted code. Unquote drafts are disabled because literals
  can change sharing. Use symbolic paths on native Zero targets.
  Fix the implementation when requested and rerun the same claim.
  For verification-only requests,
  report the finding. Use `--replay` only for trusted code when execution is
  appropriate. It runs the assembly and dependencies with your permissions.
  For simple contracts the worker checks an in-memory copy. Verify that
  the reported postcondition failed and all preconditions held. For
  `Contract.OldValue`, check the exact operand. Saving an array reference
  leaves its elements mutable. Saving an element captures its entry value.
  A branch inside `OldValue` uses entry values. A branch outside it can
  read the final state. In indexed `ForAll` and `Exists` postconditions,
  check the guard and every index read, including nested array reads. Report
  any concrete substitute named by replay. An oversized Unicode decode
  can allocate about 2 GiB for a byte array with a zero-filled suffix.
- **Check for vacuity even on success** — Investigate [vacuity diagnostics](https://onurgumus.github.io/DotNetProve/topics/spec-strength.html#checking-for-vacuous-proofs).
  Contradictory preconditions fail the proof. Redundant preconditions and
  unreachable assertions produce warnings. Check that representative legal inputs reach
  the claim. Never exclude a counterexample solely to make a proof pass.
- **Skipped, timed out or no checks found** — Report the claim as unresolved.
  Check the DLL, filter, markers and build constants. In JSON, inspect
  `message` and the [check profile](https://onurgumus.github.io/DotNetProve/reference/reports.html#investigating-slow-checks)
  when available. `profile.budgetExpired` identifies an interrupted check.
  Compare solver time and repeated instruction visits before retrying.
  Check `profile.inlinedHelpers` for repeated expansions even when
  `mostVisited` is null. Prove a useful `Ensures` on the helper, then
  rerun the caller over its original domain.
  For unsupported code,
  consult the [supported model](https://onurgumus.github.io/DotNetProve/reference/support.html).
  Explain any bounds or simplifications introduced.
- **Success** — Read the individual verdicts. Exit zero means expectations were
  met. For unconditional CI, run without `--suggest` and require `proved` for the
  requested signature at every required width. A [discovery scan](https://onurgumus.github.io/DotNetProve/concepts/self-verification.html#when-can-a-run-with-no-checks-succeed)
  can succeed with no proof checks. A `ProveFails` check can succeed by finding an expected failure or skip.
  Reserve it for testing the checker. When a reason is given, every problem
  must match a nonempty alternative separated by `|`. Use a failure description
  or a specific assignment such as `n = 5`. A solver `unknown` alongside a
  counterexample still fails the test. See the [examples](https://onurgumus.github.io/DotNetProve/concepts/self-verification.html#what-makes-an-expected-failure-pass).
  “Could not decide F# record coverage” means the solver could not rule
  out a missing record. Keep the check open even for a supported type.
  Treat “could not decide” as unresolved. An unknown answer can have causes other than a timeout.
  Keep warnings visible.

Report which contracts and attributes were added or recommended, what each
caller must establish, and which methods and callers were actually checked.
Include the command, domain, widths and any counterexample or unresolved check.
Distinguish verified claims from assumptions about dependencies.
Invariants of types in referenced assemblies can be trusted
without checking their constructors. Verify those assemblies separately when
the conclusion depends on them.
