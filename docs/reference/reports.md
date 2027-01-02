# Reports and build diagnostics

Use this page to look up a field, a status or a code in DotNetProve's output.

- [JSON reports](#json-reports): what a script or an AI agent reads. Start with
  the [status table](#statuses), then [interpreting the verdict](#interpreting-the-verdict).
- [Build diagnostics](#build-diagnostics): the `PROVE001` style codes in an
  editor or build.
- [Mutation reports](#mutation-reports): the output of `--mutate`,
  `--strengthen-contracts` and `--mutate-contracts`.

For what a result means and what to do next, see [read a proof
result](../concepts/proof-results.md).

## JSON reports

Add `--report json` to a command to get one JSON report. It is the same report
the [MCP tools](../mcp.md#tools) return in `structuredContent`.

Here is a shortened report for `AcceptsZero`, a
[spec](../../tests/csharp/MustThrow.cs) that is wrong on purpose. It claims that
a method rejects zero, and the method accepts it.

```json
{
  "checks": [
    {
      "method": "AcceptsZero",
      "signature": "RequiredExceptions::AcceptsZero(Int32)Int32",
      "width": 64,
      "status": "refuted",
      "expectedFailure": true,
      "dependencies": [],
      "problems": [{ "counterexample": ["n = 0 (0x0)"], "underInvariant": false }],
      "diagnostics": []
    }
  ],
  "expectationsMet": true,
  "error": null
}
```

`status` says that the claim is false. `expectationsMet` is still true, because
the spec is marked `[ProveFails]` and was expected to fail.

### Fields

The top level of the report:

| Field | Contents |
| --- | --- |
| `checks` | One entry per method and native width. |
| `lineCoverage` | Optional [proof coverage](#coverage-fields) with source evidence, branch outcomes and CRAP scores. |
| `expectationsMet` | Follows the CLI exit code. See [interpreting the verdict](#interpreting-the-verdict). |
| `error` | A message when no check matched, or when the run was stopped. |
| `partial` | True when the run was stopped before every check finished. `checks` then holds only the finished ones, without suggestions or discovery findings. Mutation reports do not have this field. |
| `discovery` | The findings of a [`--suggest` run](#discovery-fields). |
| `shims` | With `--shim`, each original `assembly`, its `version` and the absolute `model` path. |
| `mutations`, `contracts` | Arrays in [mutation reports](#mutation-reports). |

F# writes the constructors of records and unions for you. The prover checks
them, but lists one only when it fails or depends on an assumption. It also
leaves out the constructors of attributes. Use `--only .ctor` to see them all.

Each entry in `checks`:

| Field | Contents |
| --- | --- |
| `signature` | The method, with its parameter and return types. |
| `width` | The native integer width that the check assumed. |
| `status` | The result, from the [table below](#statuses). |
| `contractStatus` | The separate contract verdict when [determinism](../topics/side-effects.md#checking-determinism) was skipped. A caller can use a proved contract even when the method's overall status is `skipped`. |
| `dependencies` | Other checks that this one relies on. |
| `source` | The source position, when available. |
| `elapsedMs` | Total elapsed time for this check, in milliseconds. |
| `profile` | [Time spent and repeated instructions](#investigating-slow-checks) for this method and width, when available. |
| `problems` | Counterexample values, histories and source locations. |
| `diagnostics` | Warnings, including unreachable assertions. |
| `witness` | For a [reachability check](../business-rules.md#finding-a-reachable-state), the history that reaches the state. |
| `checkedReceivers` | Assembly names and signatures of implementations checked for a [receiver promise](../topics/ownership-transfers.md#borrow-the-receiver-of-an-interface-or-virtual-call), when applicable. |
| `uncheckedReceivers` | Implementations whose bodies could not be checked. The caller relies on [a trusted receiver promise](../topics/ownership-transfers.md#trust-one-external-overload) for these implementations. |
| `assumptions` | What the proof takes on trust. See [assumptions](#assumptions). |
| `opaqueAssumptions` | The signatures of [opaque helpers](fsharp.md#opaque-deterministic-helpers) that the proof makes an assumption about. |
| `explanations` | The path to a failure. See [counterexamples](#counterexamples-and-source-locations). |
| `concurrency` | The model used by a [concurrent check](#concurrent-checks). |

A problem marked `underInvariant` may describe a loop state that is unreachable.
The prover starts such a check from any state the loop's invariant allows, and
the real loop may never get there.

### Investigating slow checks

For a skipped check, `profile.budgetExpired` tells you whether the overall
`--budget` interrupted the check. Other skips have a reason in `message`.
An `unknown` check can result from a per-query timeout or solver memory
exhaustion. For an out-of-memory result, `message` includes the per-process
limit. All three outcomes leave the claim unresolved.

The profile reports elapsed milliseconds in three separate phases. The
totals can be lower than `elapsedMs` because setup and other work are excluded.

- `symbolicMs` covers the initial symbolic execution of the spec, excluding
  the two phases below.
- `loopInferenceMs` covers the search for inferred C# loops.
- `solverMs` covers calls to the solver, including process and communication
  time. `solverCalls` counts requests, including an interrupted request.
  A request can contain several queries.

For the sequential interpreter, `mostVisited` names the method, IL offset
and visit count of the most frequently revisited instruction within a
single invocation. It is null when no instruction was revisited.
`peakStates` is the largest number of states handled together at one
instruction after merging. A high visit count can help locate loop
unrolling. It does not establish nontermination.

`inlinedHelpers` lists up to three value-returning helpers from the checked
assembly whose bodies were expanded more than once without a contract.
Each entry gives the full `method` signature and the symbolic expansion
`count` across the check. Larger bodies come first on ties. Even if
`mostVisited` is null, several call sites can expand the same definition.
When the budget expires or the solver answers `unknown`, check these
helpers for an `Ensures` that would let callers use only the promised result.
Prove the helper contract and rerun the original check. The counts alone
cannot identify which helper caused the timeout.

### Assumptions

The `assumptions` array lists each opaque helper, each
[`Assume` taken on trust](../topics/assumptions.md) and each
[trusted contract](../topics/trusted-contracts.md), including [receiver assumptions](../topics/ownership-transfers.md#trust-one-external-overload). [Shims](../topics/shims.md)
stay in the top-level `shims` array.

A `refuted` check can include `nativeRuntime`, `timeProvider`, `utf8`, `uri`, `regex`, `culture` or `collection` entries. These contracts supply
the modeled behavior behind the counterexample. Ordinary assumptions still
appear only on proofs.

| Field | Contents |
| --- | --- |
| `accepted` | Whether the [trust policy](../topics/assumptions.md#approve-external-contracts) approves this dependency. Approval preserves the raw conditional status. |
| `kind` | `trustedBoundary` (effects and declared contracts trusted at a [dependency call](../topics/assumptions.md#trust-a-dependency-at-the-call)), `trustedEffect` (a policy-supplied effect such as `NoAlloc`), `assume`, `requires`, `normalReturn`, `nativeRuntime`, `timeProvider`, `utf8`, `uri`, `regex`, `culture`, `collection`, `opaqueDeterministic`, `borrowedReceiver` or `trustedContract`. A `collection` entry assumes that an interface parameter [behaves like a .NET collection](collections.md#what-is-assumed-about-a-collection). The `utf8` entry assumes the [encoded bytes fit](text-and-numbers.md#utf-8-and-base64url). The `uri` and `regex` entries give [text operation assumptions](text-and-numbers.md#uri-escaping-regex-replacement-and-json-names). A `culture` entry assumes an [ordinary negative sign](text-and-numbers.md#numbers-as-text). A `timeProvider` entry describes an [injected clock](../topics/side-effects.md#injected-clocks). A `nativeRuntime` entry describes a [Zero cleanup assumption](../topics/exceptions.md#what-a-conditional-cleanup-proof-covers). A `normalReturn` is a call on a collection field that the proof takes to return without an exception. |
| `method` | The signature of the method that contains the call, or of the opaque helper. For a `trustedContract`, the real method. |
| `contract` | For `nativeRuntime`, `timeProvider`, `utf8`, `uri`, `regex`, `culture` or `collection`, the name of the assumed guarantee. For `trustedContract`, the method that describes the real one. Its position is in `source`. |
| `source`, `message` | For `assume`, `requires`, `timeProvider`, `utf8`, `uri`, `regex`, `culture`, `collection` and `nativeRuntime`, the source position and any message. For `borrowedReceiver`, the call site and trusted overload. |
| `origin` | For `assume` and `requires`: `written`, `inlined` for a copy of an F# helper's `Assume`, or `unknown` when the [F# source was not found or doesn't settle it](../topics/assumptions.md#copied-f-helpers). A `requires` entry always has an `unknown` origin. |

### Statuses

| Status | Meaning |
| --- | --- |
| `proved` | The full claim holds, under the stated assumptions and supported model. |
| `conditional` | The proof succeeded, and depends on a [shim](../topics/shims.md), an [opaque helper](fsharp.md#opaque-deterministic-helpers), a [trusted `Assume`](../topics/assumptions.md) or a [trusted contract](../topics/trusted-contracts.md). |
| `bounded` | Proved only up to a length set with `Prove.UpTo`. |
| `refuted` | A counterexample breaks the claim. |
| `skipped`, `unknown` | Undecided. The claim is unchecked. |
| `dependency_unproved` | The method relies on another contract that was not proved. |
| `error` | A failure with no counterexample to show, such as contradictory preconditions. |
| `reachable` | A [reachability check](../business-rules.md#finding-a-reachable-state) found a history. It is in `witness`. |
| `unreachable` | No history reaches the state. The expectation fails. |

A run with `--shim` reports full successes differently:

- A full success becomes `conditional` and can exit 0.
- A reachability check that succeeds with a shim keeps the model history in
  `witness` and reports `conditional`.
- Bounded results, counterexamples and unresolved checks retain their statuses
  under the same assumptions.

### Counterexamples and source locations

For supported counterexamples, `checks[].explanations` describes a symbolic
path: the steps the prover followed, without executing the assembly. Each entry
pairs the displayed `input` with its own `steps`. A step can include:

- a scalar `binding`, meaning a single value such as a number
- a source range (`line`, `column`, `endLine`, `endColumn`), one-based and with
  an exclusive end

The range comes from the matching portable PDB (the debug symbols file) and may
cover several operations. Use the matching source revision when displaying it.

Two more fields help a tool turn a failure into a test:

| Field | Contents |
| --- | --- |
| `arguments` | When available, Boolean and 32-bit or 64-bit integer inputs in parameter order. Values are strings to preserve 64-bit precision. |
| `testableSpec` | Identifies a public Boolean spec with a false result and complete scalar arguments that passes the prover's checks for drafting a test. |

The [VS Code action](../../vscode/README.md#generate-an-unquote-regression-test)
also checks the F# declaration and target. A draft still needs to be run.

### Concurrent checks

For a recognized [concurrent check](../concurrency.md), `checks[].concurrency`
reports the `marker`, `workers` and `memoryModel`.

Each concrete concurrent counterexample also has a `problems[].schedule` object:

- `inputs` maps spec parameters to integers and Booleans.
- `steps` lists events in order.

The `message` names the failure and includes wait sites and lock owners
for a deadlock. A check can have concurrency metadata and still be skipped.
See the [MCP example](../mcp.md#check-a-race-and-its-fix) for both outcomes.

### Interpreting the verdict

Only `proved` establishes the full claim under the stated assumptions and
supported model.

`expectationsMet` follows the CLI exit code, so it can be true for an expected
refutation or skip. Read `status` as well.

| What happened | Output | Exit code |
| --- | --- | ---: |
| No matching checks in a proof run | An empty `checks` list and an `error` message | 1 |
| A coverage threshold or enforced baseline failed | `lineCoverage.summary.violations` lists the breaches. Individual checks keep their verdicts. | 1 |
| Invalid CLI arguments or a setup error | A message on stderr | 2 |

### Coverage fields

Run `dotnet prove Specs.dll --coverage --report json`. First check
`lineCoverage.available`. If it is false, the report has no eligible mapped
lines. A partial report can omit coverage entirely.

| Field under `lineCoverage` | How to read it |
| --- | --- |
| `summary.modules[]` | Each type or F# module has line and branch counts. `worstMethod` has the highest method CRAP score in that module. |
| `summary.methods[]` | Compare `guarantees` with `gaps` and `outcomes`. A proof of one property may cover only part of a helper. |
| `files[]` | [One-based line numbers](../mcp.md#inspect-line-coverage) grouped by verdict. Each `evidence[].check` indexes the top-level `checks` array from zero. |
| `summary.changedLines`, `summary.changedBranches` | With `--diff`, these counts describe the changed code used for percentage thresholds. |
| `summary.regressions` | Differences from a saved baseline. Use `--fail-on-regression` to enforce them. |
| `mutationAnalysis` | With `--with-mutations`, inspect surviving edits, errors and incomplete trials even if every proof passed. |
| `targets` | Up to ten [methods to investigate](../mcp.md#prioritize-proof-targets), with source locations and reasons. |

See [coverage and CRAP](../cli.md#proof-coverage-and-crap) for the scoring
formula, exclusions and CI options.

### Discovery fields

With `--suggest`, read `discovery.widths`, `discovery.examined` and
`discovery.methods`. Each method with findings lists:

- suggestions
- the number of direct callers
- any reason a precondition was withheld
- labeled [advice](../topics/discover-contracts.md#reading-a-discovery-result)

Add `--suggest-specs` to include available draft specs.

Exit codes for a discovery run:

| Run | Exit code |
| --- | --- |
| Unfiltered, with zero checks and zero candidates | Can succeed. |
| With `--suggest --only name` | At least one proof must run or discovery must examine a matching method. An excluded helper or generic method alone gives 1. |
| An examined method yields no suggestions | Can succeed. |
| A proof expectation fails | 1, as usual. |

## Build diagnostics

`--report msbuild` prints each problem as a compiler error in your editor or build output.
Source locations come from the portable PDB beside the assembly or embedded in it.

```text
Failures.cs(23,5): error PROVE001: Add (nint 64): breaks the invariant of Counter (IL_000c) ...
Failures.cs(51,38): error PROVE001: CallsBadly (nint 64): breaks the Requires of D::Half ...
```

For a mapped document such as `/_/src/A.cs`, the prover looks above the
assembly and working directory for a local source file whose checksum
matches the PDB. If it finds none, the diagnostic keeps the recorded path.

| Problem | Where the error points |
| --- | --- |
| Broken invariant at method exit | The return in the method that broke it, often the closing brace. If the method has no source location, the diagnostic uses the invariant clause only when the PDB maps that clause to source. |
| Broken invariant before a call | The call |
| Broken `Ensures` | Its own line |
| Broken `Requires` | The call |
| A spec that returns false | The failing return |
| A skipped spec | The method |

All codes:

| Code | Severity | Meaning |
| --- | --- | --- |
| `PROVE001` | Error | A check failed or was skipped. The message says which one and why. |
| `PROVE002` | Error | Invalid proof command, unreadable assembly or solver startup failure. |
| `PROVE003` | Error | The prover found nothing to check. Check that `CONTRACTS_FULL` is defined. |
| `PROVE004` | Error | Contradictory preconditions rule out every input. |
| `PROVE005` | Warning | Earlier conditions already imply this one. |
| `PROVE006` | Warning | No allowed input reaches this assertion. |
| `PROVE007` | Error | The solver could not decide whether an input is allowed. The proof is skipped. |
| `PROVE008` | Error | No allowed input matches this [decision rule](../topics/decision-tables.md). |
| `PROVE009` | Error | The solver could not establish whether this decision rule can match. The proof is skipped. |
| `PROVE010` | Warning | The results are conditional on [proof shims](../topics/shims.md). |
| `PROVE011` | Warning | No execution reaching this [trusted `Assume`](../topics/assumptions.md) can satisfy it. |
| `PROVE012` | Warning | A matching [trusted contract](../topics/trusted-contracts.md#include-the-namespace) omitted the namespace and did not apply to this call, or `AssumeBorrowedReceiver` could not match the specified overload. |
| `PROVE013` | Warning | An `Ensures` reads a `Result`, option or value option, but no allowed input returns one of its cases. The proof still passes. |
| `PROVE014` | Error | A requested [coverage threshold](../cli.md#proof-coverage-and-crap) could not be met or measured, or an enforced baseline regressed. |

Codes 004 to 009 come from the [vacuous proof checks](../topics/spec-strength.md#checking-for-vacuous-proofs),
which run automatically. A vacuous proof is one that would pass only because its
assumptions allow no input at all.

Warnings alone leave the exit code at 0.

## Mutation reports

A mutation is a small change the prover makes to your code, in its own model, to
see whether your specs notice. Agents can request the same reports through
[`mutate_project` and `mutate_contracts` over MCP](../mcp.md#check-specification-strength).

### Changes to an implementation

```sh
dotnet prove Rules.dll --mutate --only eligible --widths 32,64 --report json
```

In the [income example](../topics/spec-strength.md#checking-spec-strength-with-mutations),
`--only eligible` tells DotNetProve to try edits inside `eligible` while
keeping `rejectsHighIncome` fixed. Run the ordinary proof command too
to check the rest of the assembly.

Read `mutations` in this report. Each entry gives the method signature,
native width, IL site (the position in the compiled code), source span when
available, change, status and specs that reach the method. These are the statuses:

| Status | Meaning |
| --- | --- |
| `killed` | A spec or contract caught the change. |
| `survived` | The behavior differs and the selected specs still prove. |
| `equivalent` | The change makes no difference for any modeled input. |
| `uncovered` | The behavior differs and no compiled call path from a `[Prove]` spec was found. |
| `inconclusive` | The comparison or a required check could not be settled. |

See [reading a mutation result](../topics/spec-strength.md#reading-a-mutation-result)
for what to do about each one.

Other fields:

| Field | Contents |
| --- | --- |
| `counterexample` | Inputs where the original and modified methods return different results. |
| `detectedBy`, `failure` | For a killed mutation, the check that failed and why. The input that breaks a spec can differ from the input in `counterexample`. |
| `trustedContracts` | Signatures of the `[AssumeContract]` witnesses used directly or through other proofs. A nonempty list makes the result conditional. |
| `opaqueAssumptions` | Helpers assumed pure, total and deterministic. Report this condition even when the same helper has a trusted contract. |
| `counts` | Totals by status, for the whole report. |
| `errors`, `expectationsMet` | Problems with the run, and whether it exits with 0. |

For [workflow guards](../topics/spec-strength.md#workflow-guard-mutations), the
conditions in a state machine's transition, some fields differ:

- `counterexample` is the first failing history.
- `killedBy` lists every detecting rule.
- `undetected` is a further status. It means the change passed every selected rule.
- `undetected` and nonempty `unresolved` lists return exit 1.

| Exit code | When |
| --- | --- |
| 0 | There was at least one mutation, no errors, and every change was killed or equivalent at each requested width. |
| 1 | There were surviving, uncovered or inconclusive changes, or an empty selection. |
| 2 | An option was invalid. |

This analysis runs serially. It accepts text and JSON output and cannot be
combined with shims, replay, inference, discovery or `--fsharp-purity`.

### Stronger postconditions

```sh
dotnet prove Strengthen.dll --strengthen-contracts --only cap --report json
```

Read `strengthenings` for the original `method` and `clause`, the
`expression` method and IL `site` of the trial, the `change`, `width` and
`status`. A `candidate` proved on its own. A `refuted` change failed, and
`inconclusive` leaves the question open. Check `opaqueAssumptions` before
relying on a conditional result. Zero trials means no edit was tested.
Read `notes` for clauses without supported edits and predicates the search
could not follow.

Candidates and refutations are informational and return exit 0. Errors,
a partial run or an inconclusive trial return exit 1. Invalid options return
exit 2. Run the ordinary proof separately.

### Changes to a contract

```sh
dotnet prove Rules.dll --mutate-contracts --only Discount --report json
```

Run this separately from `--mutate`, and build with `CONTRACTS_FULL`.
DotNetProve keeps the body of `Discount` intact and withholds one of its
`Ensures` clauses at a time when checking callers.

Read `contracts` for one entry per clause and width, including `site`, `source`,
`status` and the individual `callers` with their proof results. A failure under
a weakened contract describes what that contract allows. The real implementation
may never produce that behavior.

A nonempty `trustedContracts` lists the `[AssumeContract]` declarations
that the result depends on, including indirect dependencies. These are
separate from `opaqueAssumptions`, which names helpers assumed to be pure,
total and deterministic. Report both conditions when using the result.

For an `uncovered` clause, read `uncheckedCallers`. Each entry has the direct
`caller` found in the assembly and a `reason`, such as an unchecked async
state machine. The prover reports the source method when it can match the
generated `MoveNext` to its entry point. An empty list means the scan found
no such calls. Indirect calls and calls from other assemblies can still exist.

| Exit code | When |
| --- | --- |
| 0 | Every selected clause is required by at least one direct caller, and all analyses completed. |
| 1 | There were preserved, uncovered or inconclusive clauses, errors, or an empty selection. |

A 1 is not always a problem. An API can intentionally promise more than its
current callers need.
