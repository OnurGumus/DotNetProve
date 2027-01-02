# Choose a check

If the report says a contract is too weak, the caller proved with the
implementation. Prefer a more precise `Ensures` for modular verification.
Use `--use-bodies` when depending on that implementation is intentional.
Report the named bodies and recheck after changes. The default remains a
failure. JSON lists `weakContracts` or, on opt-in success, `usedBodies`.


| Question | Check |
| --- | --- |
| Does a business rule always hold? | Put a single operation's guarantee in `Contract.Ensures`. For a separate policy check, call the real operation from a Boolean spec and use `Prove.Assume` only for justified scenario constraints. |
| Does a workflow rule hold for every finite command history? | Use [StateMachine](https://onurgumus.github.io/DotNetProve/topics/state-machines.html) on a Boolean spec of the state, a transition, or a state and one observed-command flag. Use the actual transition function and a justified initial state. Use a fieldless case, an enum member or a pure initializer such as `nameof initial`. Give the initializer a distinct name from every state case and enum member. For [data-carrying states and guards](https://onurgumus.github.io/DotNetProve/topics/state-machines.html#guards-and-data-carrying-states), write an explicit spec. F# unions and closed C# record hierarchies can carry multiple fields on states and commands. Check both acceptance and rejection at a `when` boundary. Choose `nameof Command.Approve` for any approval or `"Approve(Manager)"` for one role. Preserve any payloads that affect decisions. |
| Does every input match exactly one rule? | Use a [decision table](https://onurgumus.github.io/DotNetProve/topics/decision-tables.html) with `[DecisionTable]` or `[<DecisionTable>]` and a named `Prove.Rule` per predicate. Return a Boolean comparing the actual decision with the intended outcome to check policy correctness too. |
| Can an async worker lose an update across an await? | Use [Prove.ConcurrentAsync](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html#async-workers) once in a synchronous `[ConcurrentProve]` Boolean spec. Pass two to four task-returning delegates. Check the returned values and shared state after the join. |
| Can concurrent calls race, lose an update or deadlock? | Use experimental [ConcurrentProve](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html) on a static Boolean spec. Use [symbolic inputs](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html#symbolic-inputs) of type `int` or `bool` and leading `Prove.Assume` calls for the intended domain. Set up the shared object, call `Prove.Concurrent` once with [two to four delegates](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html#three-and-four-workers), and check the results and final fields. |
| Does an implementation accept every permitted input and keep the interface guarantee? | Use a [contract class](https://onurgumus.github.io/DotNetProve/topics/type-contracts.html#interface-contracts) and check each implementation assembly. Keep base and derived invariants together. Open dispatch still needs a known receiver. |
| Which exceptions may escape? | Use [Throws](https://onurgumus.github.io/DotNetProve/topics/exceptions.html#allowing-specific-exceptions) once per permitted exact type. Normal returns are allowed. Check that a helper used by contract has a matching or narrower list or `NoThrow`. |
| Does every invalid input throw the expected exception? | Use [MustThrow](https://onurgumus.github.io/DotNetProve/topics/exceptions.html#requiring-an-exception) on a separate spec calling the validator. Restrict inputs to the invalid domain and check the exact exception type. A normal return, FailFast or a different exception fails the claim. |
| Can a method throw on valid inputs? | Use [NoThrow](https://onurgumus.github.io/DotNetProve/topics/exceptions.html#checking-for-exceptions). Check the domain including entry guards. A helper used through its contract needs its own promise. A missing promise alone gives no throwing input. |
| Do two percentage formulas agree at the threshold? | Keep the [actual floating-point operations](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#comparing-scaled-ratios) and the full denominator range. Check the equality boundary and its neighbors. Rounding a ratio before scaling can change the decision. |
| Does a floating-point value fit an integer? | Check the [cast on its original path](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#unchecked-casts-to-integers). On ZeroCore a target-dependent result leaves the cast unresolved. Check whether the guard admits NaN or infinity and whether the truncated value fits. |
| Can intermediate integer arithmetic wrap? | Use [NoOverflow](https://onurgumus.github.io/DotNetProve/topics/integer-overflow.html) or a checked operation. Catching or allowing an overflow still violates `NoOverflow`. A final result in range can hide earlier overflow. |
| Does an optimization preserve results? | Use [EquivalentTo](https://onurgumus.github.io/DotNetProve/topics/compare-implementations.html) with an independent reference, or compare both in a boolean spec. Keep the original domain. |
| Which lines or branches still need proofs? | Use `prove_project` with `lineCoverage: true` or run [proof coverage](#measure-proof-coverage). Use `suggest_proof_targets` to rank gaps. |
| Would a spec catch a wrong boundary or operation? | Run [mutation analysis](https://onurgumus.github.io/DotNetProve/topics/spec-strength.html#checking-spec-strength-with-mutations) with `mutate_project` or `dotnet prove Rules.dll --mutate --only eligible --report json`. Select the implementation. |
| Could an existing postcondition be stronger? | Build with `CONTRACTS_FULL` and run `dotnet prove Rules.dll --strengthen-contracts --only cap --report json`. Inspect `strengthenings`. Each candidate holds independently. Check the intended contract before adopting a hint and reprove combined changes. |
| Which guarantees do callers rely on? | Call `mutate_contracts` or run `dotnet prove Rules.dll --mutate-contracts --only Discount --report json`. Select the callee and build with `CONTRACTS_FULL`. |
| Can mutable state, a clock or a generator change the result for equal arguments? | Use [Deterministic](https://onurgumus.github.io/DotNetProve/topics/side-effects.html#checking-determinism). Callers can rely on its checked purity without adding `Pure`. It compares supported immutable F# records, options, `Result` inputs and outputs, strings and maps by value. Avoid reference identity tests. For [clock and generator reads](https://onurgumus.github.io/DotNetProve/topics/side-effects.html#clock-readings-and-generated-values), compare the named readings and the two results. An unused clock reading can be harmless. A successful `Random.Shared.Next` advances the generator and violates purity even if discarded. Check invalid bounds separately. If the comparison is skipped, inspect `contractStatus` and the caller's assumptions. A proved contract leaves determinism unresolved. |
| Can the method write existing state or allocate? | `Pure` checks writes. `NoAlloc` checks allocations. A fresh array can pass the first and fail the second. |
| Can a caller use a moved buffer or a stale view? | Check [ownership transfers](https://onurgumus.github.io/DotNetProve/topics/ownership-transfers.html) with `[Owned]`, `[Borrowed]`, `[BorrowedMut]`, `[return: Owned]` and `[return: BorrowedFrom(nameof(data))]` in a matching experimental build. |
| Can a reference outlive a Zero temporary scope or explicit arena? | See the experimental [NoEscape check](https://onurgumus.github.io/DotNetProve/topics/arena-lifetimes.html). |

When a spec intentionally discards output, pass [`TextWriter.Null`](https://onurgumus.github.io/DotNetProve/reference/types-and-nullability.html#elements-and-fields).
Write arguments still run. If a helper returns this writer, a checked
`ReferenceEquals` postcondition lets callers use its overrides. Keep an
arbitrary writer input when the claim must cover other implementations.
For a .NET 10 null writer, check `IsCompletedSuccessfully` on the task
returned by `WriteAsync`, `WriteLineAsync` or `FlushAsync`. This relies on
the specific override returning the framework's completed task.
On .NET 10, `TextWriter.Null.Encoding` is `Encoding.Unicode`. Check
`ReferenceEquals` for the shared instance or `CodePage` for the encoding
used by a specific writer.
For [UTF-16 ranges](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#utf-16-little-endian-encoding),
check offsets in bytes when decoding and code units when encoding.
Include an empty range at the end, an odd byte count and a split surrogate
pair. A null input takes precedence over an invalid range.
Check the preamble separately from `GetBytes`. For a character array
or span, check that twice the selected length fits in `Int32`.
To check cleanup, inspect the writer after the `use` or `using` scope ends.
A `Dispose(bool)` override can change state. Check for an inherited finalizer
if the proof stops at `GC.SuppressFinalize`.
A type test or a checked postcondition can identify a sealed subclass.
On an open subclass, check whether the specific override is sealed.
For trusted code, use [`--replay`](https://onurgumus.github.io/DotNetProve/topics/replay.html#what-is-supported)
at the host's native integer width to reproduce a failure with `TextWriter.Null`
or the writer constructor named in the report. When two parameters can
refer to one writer, check the alias case after a write through either
parameter. For `another TextWriter`, check the named substitute against
the spec's assumptions. Replay tries `StringWriter`, then `StreamWriter`
if the type tests exclude the first. If both are excluded, report the
skipped replay. Passing examples leave an open virtual call unresolved.
Replay can also observe a null store at the reported field assignment.
For an F# writer downcast, check null and incompatible inputs separately.
`TextWriter.Null` is a non-null writer and can fail the type check.

## Discover contracts

For unannotated C# or F# methods, use `dotnet prove Specs.dll --suggest` with a build that supports [discovery](https://onurgumus.github.io/DotNetProve/topics/discover-contracts.html#discovering-contracts). Review proposed safety conditions with the API owner and check external callers. A proved implementation property may be stronger than the intended API. Rebuild and check accepted annotations without discovery. No suggestions is an inconclusive outcome.

Discovery respects nullability metadata and skips standalone null checks by default. Use `--suggest --suggest-null-checks` when reviewing nullable or unannotated parameters. Keep any null guard needed to evaluate a bound safely.

Read the [evidence labels](https://onurgumus.github.io/DotNetProve/topics/discover-contracts.html#reading-a-discovery-result) before proposing edits. **Suggested** can include preconditions projected from a helper, collection bounds or result guarantees. It can exclude valid inputs or overstate a result. Keep a verified range condition and any postcondition that depends on it together. Use `CONTRACTS_FULL` to retain callee contracts. **Required for proof** points to something to review. **Refuted** identifies a failing execution or caller. **Incomplete** leaves open questions after the per-method budget (default 1000 ms, set with `--suggest-budget`). Never report a hint as proved or apply it automatically. A solver-checked safety condition still needs domain review.

## Measure proof coverage

Build the saved sources with portable symbols. Use `--coverage-assembly Pricing`
when specs in another assembly check Pricing. A temporary MCP proof measures
the saved target. For a full report, avoid limiting proof selection with
`--only` or `method`.

Read `lineCoverage.summary.modules` for each module's line percentage,
branch counts and highest method CRAP score. When available, check
`conditional` and `bounded` on the summary, module and method metric before
calling a line unchecked. Both counts require evidence at every point and
width and earn no unconditional credit. If a proof uses both a bound and
an assumption, coverage counts it as bounded. Inspect the check's
`assumptions` as well. Compare the intended property
with `summary.methods[].guarantees`. A helper can carry `Ensures` evidence
from an excluded caller or a separate specs assembly. An ownership check can cover a calculation
without establishing that its result is correct. Look for surviving edits
when the user asks about spec strength. A project trust policy can accept
an assumption. The dependent proof still earns no unconditional coverage.

[Expanded predicates](https://onurgumus.github.io/DotNetProve/reference/cli.html#proof-coverage-and-crap)
can earn coverage only where the scan can reach them. If an F# helper
remains unknown, check for compiler inlining. Keep the call visible with
`MethodImplOptions.NoInlining` and rebuild. Check `lineCoverage.files[].undecided`
for lines with unanswered coverage queries. Leave those paths open even
if the method proved.

Loop coverage can include a test, body or exit from a state allowed by
the invariant that no real iteration reaches. Check runtime reachability
separately.

Treat `partial: true` as incomplete. An interrupted CLI proof can return
finished checks without a coverage summary. For `suggest_proof_targets`,
a deadline can leave an incomplete ranking or only the finished proof
checks. Never interpret a missing ranking as full coverage.

For CI, use the requested limits. MCP accepts `minLineCoverage`,
`minBranchCoverage` and `maxCrap`. A missing denominator leaves the measurement
open. Inspect `summary.violations` even when all proof checks passed.
Save a CLI baseline only from a successful build and proof run. Match the
assembly, widths and method selection on comparison. With `--diff`, rebuild
the worktree first. Only mapped changed points count toward the percentages,
and the CRAP threshold applies to whole touched methods.

## Check specification strength

Run ordinary proofs first. For important pricing, eligibility or authorization
boundaries, suggest [mutation testing over MCP](https://onurgumus.github.io/DotNetProve/reference/mcp.html#check-specification-strength)
as an optional follow-up. Keep it separate from routine verification.
Use `mutate_project` with the saved project path and implementation method,
or `mutate_contracts` with the callee method. Start with one method to limit
cost. Pass `widths: [32,64]` when both matter. If the tools are unavailable,
use the matching CLI commands in the table. Check `errors` and the returned rows
even when `expectationsMet` is false. An empty report leaves the question open.
For `--mutate` and `--mutate-contracts`, report `trustedContracts` and `opaqueAssumptions`
as conditions on the result, even for indirect calls.
For an uncovered guarantee, inspect `uncheckedCallers` and their reasons.
These callers provide no proof that the guarantee is required or redundant.

Use `--budget <ms>` for any CLI mutation mode. Treat `partial` reports and
inconclusive rows as unresolved. Body edits share the remaining time. A
series of slow edits can leave later edits without time. Treat an example marked
unconfirmed as a candidate from helper contracts. The helper bodies still
need to confirm the failure before it counts as a kill. Retry the affected
method with `--only` and a larger budget. For static methods returning integers,
Booleans, strings, immutable F# records or supported `Result` values, inspect
`mutations` for each selected width. A surviving change has a distinguishing
input even though its selected Boolean specs still prove. Check that input
against the intended domain and add an independent requirement if justified.
For record copies, check which input supplies each output. Inspect field
and argument swaps, null or None substitutions, lambda edits and changes
between Seq.forall and Seq.exists. In F# interpolation, check which captured
arguments were swapped. A null edit can differ by throwing on an input where
the original returns normally. Inspect the reported access and detector.
Rebuild and rerun both commands. A killed change has a failing spec. An
equivalent change needs no distinguishing test. Report uncovered and
inconclusive results separately. Check that the compiled assembly contains a
call path from a `[Prove]` spec, especially with F# inlining. Body mutation
follows resolved calls through helpers in the same assembly. The target can
call static helpers directly with concrete generic arguments. Use `--jobs`
to run body edits in parallel. Compare immutable option and Result payloads,
including pairs and lists of up to eight records even when lengths vary
by path. For `return -> 0` on an integer wrapper, the
call still runs and only the returned value changes. This can catch a weak
promise even when all literal edits are equivalent. A surviving edit can
mean that the contract permits zero for every input.
For forward `switch` edits, read case numbers as zero-based IL
table indices. Check the compiler's subtraction before mapping them to
source values. For
`--strengthen-contracts`, check `notes` when there are no trials. The search
can follow up to four nested predicate calls. Named predicates in `Requires`
and `Ensures` stay fixed. If the helper bodies cannot be compared, a failing
spec can still kill the edit. A passing spec alone leaves it inconclusive. Check
`excludedSpecs` for callers that cannot participate in a trial, such as a
unit-returning assertion or an indirect spec whose `original failed`.
Fix that spec before relying on it. Delegate calls and specs in other assemblies can
fall outside the search.

If a mutation reports `Standalone original failed`, a spec can still detect
the edit on safe inputs. Check the helper separately. A killed edit does
not establish safety for all inputs.

When `PROVE013` says a method never returns `Ok`, `Some` or another case,
check whether the implementation rejects every intended success. The proof
still holds. Check an intended success and an intended rejection separately.
A missing warning alone does not establish that a case is reachable.

For [contract dependencies](https://onurgumus.github.io/DotNetProve/topics/spec-strength.html#which-guarantees-do-callers-need),
build with `CONTRACTS_FULL`. Use `--mutate` to check body edits against
unchanged contracts and specs that reach the method, including methods
that return enums. Bitwise AND, OR and XOR edits can also appear in
compiled Boolean expressions. Check the reported operation and input.
Use `--mutate-contracts --only Discount --report json`
to omit individual `Ensures` clauses in callers. For a referenced callee,
pass the callers’ assembly as input and use `--only Namespace.Type::Method`
or a full signature. A matching local method takes precedence. Check every
referenced overload, including `uncovered` rows with only `uncheckedCallers`.
Inspect `errors` for missing or ambiguous overloads and assembly mismatches.
Supply the matching library with `--ref` and check `CONTRACTS_FULL` in
the project defining the callee. An unchecked initializer there leaves the baseline
inconclusive. Inspect `contracts[].callers` at each width. A required clause
prevents a failure under a weaker summary. That failure can be impossible
for the real body.
A preserved proof covers just the observed callers and one omission at a
time. For an invariant-only failure in a caller without nested loops,
contract mutation retries the failed checks from entry for up to two
iterations. A failure there can establish `required`. If the result stays
`inconclusive`, inspect the invariant and the individual caller messages.
Keep `Requires` and the intended public guarantees intact.

## Proof shims

When a dependency blocks a proof and a model is justified, use the
[CLI shim option](https://onurgumus.github.io/DotNetProve/topics/shims.html) with the real application
and original dependency available. Keep the model separate. Identify any
omitted effects and test a faulty example. Report the `shims` list and
`conditional` status explicitly. A reachability witness under a shim
describes the model. Counterexamples also depend on the model.
A successful model run leaves the real library behavior unverified.

## Trusted assumptions

An `Assume` in a Boolean spec's body states which inputs the claim covers.
Elsewhere it is [taken on trust](https://onurgumus.github.io/DotNetProve/topics/assumptions.html)
unless the prover establishes it. Read `checks[].assumptions` for the method
and source. To remove one, turn it into a `Requires`, check the value at run
time or state the restriction in the spec. Treat `PROVE011` as a broken proof,
since any claim after a contradictory assumption proves. In F# Release
builds an `origin` of `inlined` marks a helper's `Assume` copied into the spec.
A copied `Requires` or guard fails as
`breaks a Requires inlined from a helper` unless the caller establishes it.
`unknown` means the compiled source was not found or does not settle it.
Write the clause as `Contract.Requires` or `Prove.Assume`, prove from the build
checkout or put `MethodImplOptions.NoInlining` on the helper.

## Approve external contracts

Use the [project's trust policy](https://onurgumus.github.io/DotNetProve/topics/assumptions.html#approve-external-contracts)
for reviewed external facts. Check the declared scope before adding approvals.

- Pair `[Trusted]` with `[AssumeContract]` on a witness, `[OpaqueDeterministic]`
  on a helper or spec, or `[AssumeBorrowedReceiver]` on a caller. It leaves
  unrelated assumptions open. Callers still have to establish `Requires`.
- For many callers, use [assembly receiver rules](ownership.md#ownership-and-borrowing)
  or share `dotnet-prove.json`. For `AssumeContract`, select the external target
  by type and signature from the report. Keep the witness in C# or F#.
  For a witness in a referenced assembly, approve its target in the calling
  project's policy. A dependency's own `[Trusted]` marker does not transfer.
  An exact closed signature approves only those type arguments. A wildcard
  can approve new members as the dependency changes.
- When the user wants to [trust all effects at a named dependency](https://onurgumus.github.io/DotNetProve/topics/assumptions.html#trust-a-dependency-at-the-call),
  use `[assembly: Trust(typeof(Remote), DotNetProve.Contracts.All)]` or
  `{"type":"Remote","members":"*","contracts":["*"]}` in the `trust` array.
  The caller still owes preconditions and ownership permissions. The checker
  trusts effects and declared contracts at the call. It continues with a
  fresh unknown result unless the contract constrains it. Without a write
  frame, allow mutable arguments to change. Read-only borrows preserve
  their contents. Report
  `trustedBoundary` and unchecked receivers. Real writes or throws inside
  the dependency can be missed. Keep unrelated dependencies out of scope.
- The CLI searches upward from the DLL directory to the Git root. For builds
  outside the project tree, pass `--trust-file path`. Use `--trust-file none`
  to check with source approvals alone. VS Code and MCP start at the project.
- Use `--require-trusted` or MCP `requireTrusted: true` for policy checks.
  Verify the intended method and widths, then inspect `expectationMet` and
  `assumptions[].accepted`. JSON retains `conditional` even when every fact
  is approved. Use `--require-unconditional` or `requireUnconditional: true`
  instead when the proof must stand without approvals.

## Stateful models and call checks

Use [stateful models](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html#model-a-sequence-of-calls)
for sequential reads, writes or stream cursors. Mark a static transition
`[StatefulModel("Type::Read", nameof(Spec))]` in C# or
`[<StatefulModel("Module::read", "spec")>]` in F#. Omit the second argument
for a model selected with `Prove.UseContract` in a contracted function.
The prover executes this body symbolically on every call. Use
`Prove.ModelRead("store", key)` and `Prove.ModelWrite("store", key, value)`.
Keys and values are integers. Each proof starts with every key at zero.
Check that this initial state and the transitions are justified. Report the
result as conditional, including for callers. Keep `StatefulModel` on its own.
Put proof markers such as `ProveFails` on a separate sequential spec.
To check repeatability, compare consecutive calls in one proof. The prover
skips `[Deterministic]` when it encounters a stateful transition. Check the
separate contract verdict before relying on an `Ensures`.

For [timeouts and cancellation](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html#retry-a-timed-out-request),
select a stateful model for a directly awaited `Task<int>` or `Task<bool>`
(also C# `ValueTask<T>` for those results). Throw a supported parameterless
framework exception, such as `TimeoutException()` or `TaskCanceledException()`.
The failure surfaces at `await` or `let!`. Earlier model writes and the failed
attempt count. Check retry arguments and test that cancellation skips the
finish call. Try a mismatched handler and an uncaught failure. Report the
model assumption. Live token changes, scheduling, custom filters and async
cleanup remain outside this check.

#### Mock responses

[Set up responses for one proof](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html#set-up-responses-for-one-proof)
before running the client. Use `Prove.Setup(Prove.Call("Audio::Finish", id).Returns(id + 1))`
for one or more matching calls. This captures the value at setup time.
Use `Prove.SetupSequence` for an exact list, including failed attempts
such as `Prove.Call("Audio::Send", id, Prove.Any<int>()).Throws<TimeoutException>()`.
Test a wrong order, skipped step and wrong argument. Check the
`callSetup` assumption in the report. A passing spec is conditional.

Use static targets in the proof assembly with up to four int or bool
arguments and an int or bool result, including directly awaited tasks.
Declare all rules before the first call. Put `Prove.Any<int>()`,
`Prove.Between(1, 100)` (inclusive) or `Prove.Matching<int>(x => x > 0)`
directly in a pattern. For a fresh arbitrary result on each invocation,
use `.Returns<int>(r => r > id)` or F# `.Returns<int>(fun r -> r > id)`.
Check the boundary where no result exists. Preserve the real input domain.
Check the target's emitted `Requires` on every call, even with wildcards or
configured exceptions. Keep matchers and responses on a straight-line path.
For synchronous retries, set up predicates before the `try` block and check
that the configured exception reaches the handler. Include a failing input.
Vary the value inside `.Returns(flag ? 1 : 2)` at a single setup site.

To [choose a response by argument](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html#choose-a-response-by-argument),
use multiple `Setup` declarations for one target in a sequential proof.
Use disjoint patterns across the full argument types. Check the boundaries
for overlap and gaps. Each actual call must match exactly one rule, and
each rule needs a feasible matching call somewhere. The target must run
on every normal path. Check each `callSetup` assumption. Keep ordered
`SetupSequence` responses separate from these rules for that target.

To [compute a response from each call](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html#compute-a-response-from-the-call-arguments),
use `.Returns((int id) => id + 1)` or F# `.Returns<int, int>(fun id -> id + 1)`.
Match every argument type in order, including arguments matched by wildcards.
For a single argument and a Boolean result, use `.Returns<int, bool>(id => id > 0)`
to distinguish it from a constraint on the result. Use pure scalar expressions.
Try two different inputs and check that reusing the first result fails.

To [throw on selected arguments](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html#throw-on-selected-arguments),
chain one `.ThrowsWhen<ArgumentException>(id => id < 0)` or F#
`.ThrowsWhen<ArgumentException>(fun id -> id < 0)` directly before `.Returns(...)`.
Use all the actual arguments in order. The short form takes one to four integers.
For mixed types, specify each type after the exception type. Preconditions and
matchers still apply. Both outcomes consume one sequence step. Check that
the return constraint holds on success and the handler runs exactly when
expected, including at `await` or `let!`. Try a mismatched handler.

For a [bounded async retry loop](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html#check-a-bounded-async-retry-loop),
declare the setup before the loop or the directly awaited helper.
Check early success, recovery after timeouts, exhaustion, and an extra call.
Verify the arguments on every attempt. Tracked tasks follow each iteration,
preserving call history and model writes. Recheck shared state after each
await, including writes made just before an awaited helper returns.
The limit is 32 taken backward branches per path per task invocation.
Exceeding the limit, using `Prove.Invariant` in a tracked async loop or
configuring a target with preconditions moved into its state machine
(including guards before `EndContractBlock`) leaves the check unresolved.

#### Check call history

Put `Prove.CalledExactlyOnce("Type::Method")`, `Prove.CalledExactly(target, 2)`,
`Prove.NeverCalled(target)` or `Prove.CalledBefore(first, second)` directly
in the proof after the actions. Use literal target names. Both events must
occur for an order check. Confirm the target survives compiler inlining,
especially for an absence claim, and try a failing variant. A skipped
check leaves the claim open. Keep observed calls and state transitions
out of contract clauses and their helpers. If an await or virtual call
hides an effect the prover cannot follow, model the directly awaited
adapter or expose the concrete call in the proof. Test live service
behavior separately.

For [argument checks](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html#check-call-arguments),
use `Prove.CalledWith("Bank::Charge", customer, amount)` for at least one
matching call, `AlwaysCalledWith` for one or more calls that all match,
and `NeverCalledWith` to forbid a matching call. Only the last passes
with zero calls. Match all parameters of the same invocation, in order,
with one to four `int` or `bool` expressions of the exact types. Values
are captured at invocation. Expected expressions are evaluated at the
check. Count the original target even when a witness supplies its result.
Calling the witness directly does not exercise the target. Test a swapped
argument or a retry with a different amount. Keep side effects out of
expected arguments. For export, evaluate getters and complex expressions
in a local before the check so they survive marker removal. This includes
F# properties imported with `open type` and C# arithmetic that could overflow.

For an [exact sequence](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html#check-an-exact-call-sequence),
use `Prove.CalledInSequence("Session::Send", "Session::Send", "Session::Finish")`
in C# or F#. Pass a nonempty list of literal static target names in the
proof assembly. Repeat names for repeated calls. Each check sees only its
listed targets from proof entry to that point. Forbid other actions with
`NeverCalled`. Use separate checks on branches with different expectations.
Try swapping two distinct calls while keeping their counts unchanged.

For [arguments in call order](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html#match-arguments-in-call-order),
write `Prove.CalledInSequence(Prove.Call("Audio::Send", id, 0), Prove.Call("Audio::Send", id, 1))`.
Each step checks all one to four integer or Boolean arguments of that
invocation. A plain name consumes a position without checking arguments.
Write each `Prove.Call` directly in the sequence. Try reversing two calls
to the same method and duplicating the first chunk. Positions start at 1.
Expected values are captured at each step. A path that throws during
argument evaluation never reaches the enclosing sequence check.
Across supported sequential awaits, this checks invocation order only.

## Trusted contracts

For a [local database or HTTP model](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html#model-a-database-or-http-call-inside-a-function),
mark a static witness with `[ContractModel("Client::Read")]` or
`[<ContractModel("Client::read")>]`. Place `Prove.UseContract(nameof(Model))`
in C# or `Prove.UseContract(nameof model)` in F# immediately after the
function's `Ensures`. Keep the real adapter call in the body. Verify the
witness, the function and a caller. Check that the caller establishes
the preconditions and its report carries the same conditional assumption.
Use `CONTRACTS_FULL` and matching annotations. An unused or unreachable
selection leaves the scenario unresolved.

With `--require-unconditional`, use `--allow-assumption Type::Method` only
for an explicitly accepted witness. Copy its case-sensitive name from the
conditional verdict, including its namespace. Review unused-name warnings.
The flag covers all overloads of that witness and leaves ordinary assumptions,
opaque helpers and shims subject to the strict check.

Use [AssumeContract](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html)
for a method the prover can't read, such as a remote call:

```csharp
[AssumeContract("ExternalScoring::Calculate")]
static int Scoring(int customer)
{
    Contract.Requires(customer > 0);
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 100);
    return 0;
}
```

Use the compiled name, including any namespace. For a client in
`Shop.Orders`, use `[AssumeContract("Shop.Orders.Client::Send")]`. If a
caller reports `PROVE012`, check the suggested name against the intended
overload. Rerun the witness and caller and inspect `checks[].assumptions`.

To [model different responses per proof](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html#give-one-proof-its-own-contract),
use `[AssumeContract("Client::Read", nameof(Interrupted))]` or
`[<AssumeContract("Client::read", "interrupted")>]` on the witness. The
second argument names a spec in the same type or module, or a qualified
`Type::Method` in the same assembly. It overrides the default for that proof,
including calls through helpers. Use a matching prover that supports the
two-argument form. Verify the selected witness in each result and check an
unrelated spec for leakage. Keep scenario assumptions out of the default.

Use a static witness. Include the receiver first for instance targets and
name closed generic calls like `Client::Echo<Int32>`. Supported records,
unions, options and results can appear in the signature. State a task's
contract on its awaited value. See [async loops and queue counts](#async-loops-and-queue-counts).

The contract body must return one result that meets the `Ensures` for every
allowed input. If it can't, the contract is impossible. Fix the contract and
never add an `Assume` to its body.

A proof of the contract says nothing about the target. Report each
`trustedContract` in `checks[].assumptions` and suggest a test of the real
method. Add `OpaqueDeterministic` only if equal inputs always give equal
results, and `NoThrow` only if the target never throws. A workflow witness is conditional on the trusted model. Keep an F# target in your own code callable with
`MethodImplOptions.NoInlining`.

## Async loops and queue counts

In a [checked task](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html#check-call-sites-across-an-await),
use direct awaits and recheck mutable state after each one. The check covers
normal resumptions, leaving faults, cancellation and termination open.

- Test `Queue<T>.Count` in the loop condition or body. The prover forgets
  earlier reads at every loop test, including the first, even without an
  await. Recheck after `Enqueue`, `Dequeue` or any other call that may change
  the queue, including through another reference.
- Recheck mutable state after a dictionary assignment because its comparer
  may run user code. For a `normalReturn` assumption, report which collection
  call must succeed.
- A single `while` loop can allocate objects. A changing Boolean, `int`,
  `uint`, `long` or `ulong` can take any value of its type at the next test.
  If a counterexample depends on an unreachable local value, put
  [`Prove.Invariant`](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html#remember-a-local-across-iterations)
  first in the body. Use local scalars, arguments and a read-only test.
  Check entry and preservation failures. No termination measure is required.
- Treat skipped loops as unresolved. These include loops carrying a changing
  object or an F# reference cell holding a record, and loops allocating
  arrays or F# choices.

## Opaque calls and workflow mutations

With `--check-callers`, an unannotated caller can rely on a promise that
uses an opaque helper. Verify that the caller meets the callee's preconditions
and report the helper assumption even when it appears only in that promise.

For a static helper whose arguments and result are strings, bools, chars,
integers or enums, use
[OpaqueDeterministic](https://onurgumus.github.io/DotNetProve/reference/fsharp.html#opaque-deterministic-helpers)
only when purity, totality and repeatable results are justified.
In F# put `[<OpaqueDeterministic; MethodImpl(MethodImplOptions.NoInlining)>]`
on the helper after opening `System.Runtime.CompilerServices`. A caller marked
only `[<Pure>]` or `[<Deterministic>]` can then prove conditionally.
`--fsharp-purity` leaves the marked helper out of the convention. Add `[<Pure>]`
to check its body explicitly. For a single spec use `[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]`,
or the same attribute next to `StateMachine` or `Reachable`.
For a whole proof call use `--opaque Rotation::fingerprint` or pass
`opaque: ["Rotation::fingerprint"]` to `prove_temporary` or `prove_project`.
Check the helper's own verdict separately. A run-wide override affects
only those specs. A separately approved opaque model can support `NoThrow`.
A `NoAlloc` check also needs explicit `NoAlloc` approval.
Check the compiled name and keep the call visible in Release. An inlined
body generally loses its marker. Report the conditional status and the
named helper, even for a counterexample. Check `opaqueAssumptions` for
helpers used indirectly through contracts. A caller that needs this
assumption cannot justify a stronger precondition in discovery.
Keep `MustThrow` separate from opaque helpers. Use a concrete helper for
verified suggestions and contract mutation. For `Reachable` inspect the
[conditional witness](workflows.md). Equal arguments give equal results.
Distinct ones may too, and nothing else is known about a result. Name an
overload by the full signature that the error lists. Use `Deterministic` to check a
supported implementation directly.
For a workflow, only report a counterexample when the calls agree across
the entire history. A skipped consistency check leaves the rule open.

For [workflow guard mutations](https://onurgumus.github.io/DotNetProve/topics/spec-strength.html#workflow-guard-mutations),
select the transition in `mutate_project`. Check `killedBy`, the failing
history and `unresolved` per edit. An `undetected` change can be equivalent.
