---
name: dotnet-prove
description: >-
  Use DotNetProve to prove C# or F# properties or find counterexamples.
  Use for questions about every allowed input, integer overflow, business
  invariants, state transitions, contract inference, determinism,
  race conditions, concurrent calls, async/await lost updates, double reservations, lock ordering, deadlocks, atomic updates,
  equivalence after optimization, purity,
  allocation guarantees, third-party library shims, contract discovery, or diagnosing a failing or skipped dotnet prove check.
---

# Verify a .NET property

## Choose a claim

State the guarantee, the allowed inputs and the source of each assumption.
Look for existing specs, project build settings and repository proof commands.
Keep the claim independent of the implementation. Ask which incorrect
implementation could still pass it. For example, a zero discount is always
within bounds but rarely implements the requested pricing rule.

| Question | Check |
| --- | --- |
| Does a business rule always hold? | A static boolean spec marked `[Prove]` or `[<Prove>]` calling the actual implementation. Use `Prove.Assume` for justified input constraints. |
| Can an async worker lose an update across an await? | Use [Prove.ConcurrentAsync](../../docs/concurrency.md#async-workers) once in a synchronous `[ConcurrentProve]` Boolean spec. Pass two to four task-returning delegates. Check the returned values and shared state after the join. |
| Can concurrent calls race, lose an update or deadlock? | Use experimental [ConcurrentProve](../../docs/concurrency.md) on a static Boolean spec. Use [symbolic inputs](../../docs/concurrency.md#symbolic-inputs) of type `int` or `bool` and leading `Prove.Assume` calls for the intended domain. Set up the shared object, call `Prove.Concurrent` once with [two to four delegates](../../docs/concurrency.md#three-and-four-workers), and check the results and final fields. |
| What do callers owe and what does the method guarantee? | `Contract.Requires` and `Contract.Ensures`. Check affected callers too. |
| Can intermediate integer arithmetic wrap? | Use [NoOverflow](https://github.com/OnurGumus/DotNetProve/blob/main/docs/specs.md#checking-integer-overflow) or a checked operation. A final result in range can hide earlier overflow. |
| Does an optimization preserve results? | Use [EquivalentTo](https://github.com/OnurGumus/DotNetProve/blob/main/docs/specs.md#comparing-two-implementations) with an independent reference, or compare both in a boolean spec. Keep the original domain. |
| Can mutable state affect the result for fixed arguments? | Use [Deterministic](https://github.com/OnurGumus/DotNetProve/blob/main/docs/specs.md#checking-determinism). Check writes separately. |
| Can the method write existing state or allocate? | `Pure` checks writes. `NoAlloc` checks allocations. A fresh array can pass the first and fail the second. |
| Can a reference outlive its ZeroCSharp arena scope? | See the experimental [NoEscape check](https://github.com/OnurGumus/DotNetProve/blob/main/docs/specs.md#checking-arena-lifetimes). |

Check the matching annotation file before using a specialized attribute.
When a marker is missing, use an explicit spec if it expresses the same claim.
For concurrency, use a matching build and annotations. An ordinary `[Prove]`
spec that calls the workers in sequence cannot establish schedule safety.

Read the [C# example](references/csharp.md) or [F# example](references/fsharp.md)
for annotation setup and a worked proof. For contracts and `Pure`, append
`CONTRACTS_FULL` to the proof build's `DefineConstants` so the compiler emits
the checks. Avoid changing production build behavior just to run a proof.

For loops and recursion, distinguish an explicit input bound from induction.
For an unbounded claim, look for an invariant preserved by each step and a
decreasing measure. See the [proof patterns](https://github.com/OnurGumus/DotNetProve/blob/main/docs/proofs.md).

## Proof shims

When a dependency blocks a proof and a model is justified, use the
[CLI shim option](../../docs/cli.md#proof-shims) with the real application
and original dependency available. Keep the model separate. Identify any
omitted effects and test a faulty example. Report the `shims` list and
`conditional` status explicitly. Counterexamples also depend on the model.
A successful model run leaves the real library behavior unverified.

## Check a race or deadlock

1. Identify what callers share and which outcome would be wrong. Check
   return values as well as final fields. Two callers can both report
   success even when the final stock looks valid. Pick the worker count
   that exposes contention, such as three callers for two free slots.
2. Use a synchronous static Boolean `[ConcurrentProve]` or `[<ConcurrentProve>]`
   spec. Construct the shared receiver once. Pass two to four delegates
   to one `Prove.Concurrent` or `Prove.ConcurrentAsync` call. Use real worker
   methods. Put justified assumptions on `int` and `bool` inputs at entry.
   Check [supported synchronization](../../docs/concurrency.md#supported-synchronization)
   and [async coverage](../../docs/concurrency.md#async-coverage). A delay,
   external I/O or overlapping child tasks cannot be modeled by silently
   replacing them with `Task.Yield()`.
3. Follow the [MCP race walkthrough](../../docs/mcp.md#check-a-race-and-its-fix).
   Call `prove_project` with the **spec name** or `prove_temporary` with a
   complete source file against a public API. With the CLI, select the spec via `--only` and use
   `--report json` for the same fields.
4. Check each method, width and status. Report `checks[].concurrency`,
   the starting state and the property. For a refutation read the `inputs`
   and `steps` in `problems[].schedule` together. Identify which
   reads, yields, resumptions and writes explain the result. For a deadlock
   read `problems[].message` for each wait site and lock owner in the cycle,
   even if another worker can progress. Older reports may only have the
   text in `counterexample`. Automatic replay skips concurrent schedules.
5. When asked to fix the code, rerun with the same shared objects, worker
   count, domain and postcondition. A proof covers those interleavings
   under sequential consistency. Weak memory and extra callers remain
   outside the claim. Unsupported operations and [exploration limits](../../docs/concurrency.md#what-the-proof-covers)
   leave it unresolved.

## Build and check

If the [DotNetProve MCP server](../../docs/mcp.md) is available and the project
and spec are trusted, use `prove_temporary` for a throwaway check of a public
API. Send a complete C# file or F# module with a spec. Annotations are supplied.
Use `prove_project` for existing checks. Both build saved files in Release.
Inspect each `status`, `diagnostics` and `problems`. An expected failure or
skip can satisfy `expectationsMet`. Check a referenced project's invariants
separately when the result depends on them.

Use the repository's tool and SDK when available. The prover reads compiled
IL. Rebuild after each edit and use the actual output DLL containing the specs.
For the C# example in a project named Specs targeting .NET 10, run these
commands from the project directory.

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only DiscountRoundsDown
dotnet prove bin/Release/net10.0/Specs.dll
```

- `--only` matches the exact, case-sensitive method name. Run the relevant
  assembly without the filter before claiming the whole suite passed.
- Use [`--infer`](https://github.com/OnurGumus/DotNetProve/blob/main/docs/specs.md#inferring-contracts)
  with `--only` to suggest preconditions and postconditions. A proposed guard
  can narrow the domain. Check it against the intended inputs and callers,
  then rebuild and prove the edited code without `--infer`.
- Native integers default to the host width. Use `--widths 32,64` when both matter.
- If the CLI is unavailable and you have a DotNetProve checkout, replace
  `dotnet prove` with `dotnet run -c Release --project /path/to/DotNetProve/src/DotNetProve --`.
  Use the .NET 10 SDK or newer and Z3 on PATH, in `Z3`, or via `--z3`.
- Prefer the checkout matching the prover for `annotations/` and `docs/`.
  When using a symlinked skill, resolve its directory and look two levels up
  for the checkout. The online [CLI](https://github.com/OnurGumus/DotNetProve/blob/main/docs/cli.md)
  and [spec guide](https://github.com/OnurGumus/DotNetProve/blob/main/docs/specs.md)
  describe the main branch.

## Discover contracts

For unannotated C# or F# methods, use `dotnet prove Specs.dll --suggest` with a build that supports [discovery](../../docs/specs.md#discovering-contracts). Review proposed safety conditions with the API owner and check external callers. A proved implementation property may be stronger than the intended API. Rebuild and check accepted annotations without discovery. No suggestions is an inconclusive outcome.

Discovery respects nullability metadata and skips standalone null checks by default. Use `--suggest --suggest-null-checks` when reviewing nullable or unannotated parameters. Keep any null guard needed to evaluate a bound safely.

Read the [evidence labels](../../docs/specs.md#reading-a-discovery-result) before proposing edits. **Suggested** can include preconditions projected from a helper, collection bounds or result guarantees. It can exclude valid inputs or overstate a result. Keep a verified range condition and any postcondition that depends on it together. Use `CONTRACTS_FULL` to retain callee contracts. **Required for proof** points to something to review. **Refuted** identifies a failing execution or caller. **Incomplete** leaves open questions after the per-method budget (default 1000 ms, set with `--suggest-budget`). Never report a hint as proved or apply it automatically. A solver-checked safety condition still needs domain review.

## Interpret and iterate

- **Counterexample** — Record the input and failing obligation. Check the
  requirement, assumptions, integer widths and rounding. Fix the implementation
  when requested and rerun the same claim. For verification-only requests,
  report the finding. Use `--replay` only for trusted code when execution is
  appropriate. It runs the assembly and dependencies with your permissions.
- **Check for vacuity even on success** — Investigate [vacuity diagnostics](https://github.com/OnurGumus/DotNetProve/blob/main/docs/specs.md#checking-for-vacuous-proofs).
  Contradictory preconditions fail the proof. Redundant preconditions and
  unreachable assertions produce warnings. Check that representative legal inputs reach
  the claim. Never exclude a counterexample solely to make a proof pass.
- **Skipped, timed out or no checks found** — Report the claim as unresolved.
  Check the DLL, filter, markers and build constants. For unsupported code,
  consult the [supported model](https://github.com/OnurGumus/DotNetProve/blob/main/docs/support.md).
  Explain any bounds or simplifications introduced.
- **Success** — Read the individual verdicts. Exit zero means expectations were
  met. A `ProveFails` check can succeed by finding an expected failure or skip.
  Reserve it for testing the checker. Keep warnings visible.

Report the command, property, domain, relevant widths, and any counterexample
or unresolved check. Distinguish verified claims from assumptions about
dependencies. Invariants of types in referenced assemblies can be trusted
without checking their constructors. Verify those assemblies separately when
the conclusion depends on them.
