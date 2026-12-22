# Install and run DotNetProve

[CLI cookbook](how-to/cli-cookbook.md) · [All options](#options) · [Mutation reports](#mutation-reports) · [Troubleshooting](how-to/troubleshooting.md) · [AI agents](agents/index.md)

## Install as a .NET tool

With the [.NET 10 SDK](https://dotnet.microsoft.com/download/dotnet/10.0)
or newer, install [DotNetProve from NuGet](https://www.nuget.org/packages/DotNetProve).

```sh
dotnet tool install -g DotNetProve
dotnet prove --help
```

Use `dotnet tool update -g DotNetProve` to update an existing installation.
Run `dotnet prove path/to/MySpecs.dll` on the assembly containing your specs.
[Try a first proof](get-started/index.md#try-a-first-proof) in a new C# or F# project.

For a guided setup, see [Codex](agents/codex.md) or [Claude Code](agents/claude-code.md).
Use `dotnet prove mcp --root /path/to/trusted/repo` to start the
[MCP server](mcp.md). Run `dotnet prove skill` to print the directory
containing `SKILL.md` and the C# and F# examples. Copy that directory into
`~/.agents/skills/` or `~/.claude/skills/`. Refresh the copy after tool updates.

Run `dotnet prove annotations fsharp` or `dotnet prove annotations csharp`
to create `Prove.fs` or `Prove.cs` from the installed tool. An optional
output file selects a different path. The command refuses to overwrite
existing files. In F# compile the file before any code using the markers.

Packages for macOS, Linux and Windows on x64 and Arm64 include Z3 from the `z3-solver`
wheels on PyPI. Linux needs glibc 2.27 (x64) or 2.38 (Arm64). Windows packages include the
Visual C++ runtime DLLs for `z3.exe`. The MIT license for Z3 is in `z3/z3-LICENSE.txt`.
On other platforms the tool looks for `z3` on PATH.

The [VS Code extension](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove)
includes the prover and Z3 and enables `CONTRACTS_FULL` in a separate build.

## Run from source

To try changes on `main`, clone the repository and switch to its root directory.

```sh
git clone https://github.com/OnurGumus/DotNetProve.git
cd DotNetProve
```

With `z3` on your PATH, you can run the prover directly against a compiled assembly.

```sh
dotnet build examples/quicksort -c Release
dotnet run -c Release --project src/DotNetProve -- examples/quicksort/bin/Release/net10.0/QuickSort.dll
```

To install Z3, use `pip install z3-solver`, `brew install z3` or `apt install z3`.
You can also pass `--z3 path/to/z3` or set the `Z3` environment variable.

In other examples, replace `dotnet prove` with
`dotnet run -c Release --project src/DotNetProve --` from the repository root.
Keep the assembly path and options after the final `--`.

### Build the tool packages locally

To build the packages locally, you'll need Bash, Python 3 with pip, curl and unzip.

```sh
scripts/fetch-z3.sh                     # z3 for every platform, into z3/<rid>/
dotnet pack src/DotNetProve -c Release -o packages
dotnet tool install -g --add-source packages DotNetProve
```

## Export a review branch

Suppose your last five commits mix a pricing change, proof specs, an overflow fix,
loop invariants and a performance improvement. Preview what reviewers would see
on a branch called `pricing-review` with the following command.

```sh
dotnet prove export --base origin/main --branch pricing-review --dry-run
```

The preview shows each cleaned diff. If the specs and invariants were the only changes
in two commits, those commits disappear. The other three retain their authors, author
dates and messages. Check the messages too, since they can mention your local proofs.

Run the export in a **trusted repository**. By default it builds and runs `dotnet test`
on a temporary checkout of the final snapshot. These commands run project code.
If either fails, the exporter leaves the branch name available for another attempt.

```sh
dotnet prove export --base origin/main --branch pricing-review
git log -p origin/main..pricing-review
```

Git starts the new branch at the common ancestor of the base and `HEAD`. The exporter
reads committed snapshots, leaves your branch, index and working files alone, and
never pushes. It refuses to overwrite an existing branch. New commits have new IDs
and do not carry the original signatures. If every commit becomes empty, no branch
is created.

| Option | Effect |
| --- | --- |
| `--dry-run` | Preview diffs without creating a branch or running builds. The branch name is optional for a preview. |
| `--squash` | Clean only the final snapshot and create one commit. Required for a history with merges. |
| `--message "Fix pricing overflow"` | Set the squash commit message. Defaults to the new branch name. |
| `--project path/to/App.sln` | Choose the solution or project to build and test, relative to the repository root. By default the exporter looks for a single root solution, then a single root C# or F# project. |
| `--no-verify` | Skip the build and tests. Source safety checks still run. |

For example, this exports one commit with a new message.

```sh
dotnet prove export --base origin/main --branch pricing-fix \
  --squash --message "Avoid overflow in the discount calculation" --project src/App.sln
```

### What the exporter removes

The exporter compares each changed UTF-8 `.cs` and `.fs` file with its version at the
branch point. It recognizes newly added standalone `Contract.Requires`, `Contract.Ensures`,
invariants and `Prove` calls, proof methods marked `Prove`, `ConcurrentProve` or `ProveFails`, and marks
such as `NoAlloc`, `NoOverflow`, `NoThrow`, `Throws`, `MustThrow`, `EquivalentTo`, `Deterministic`, `NoEscape`, `SeparateInputs` and F# `Impure`. It also recognizes the ownership marks
`CheckOwnership`, `Owned`, `OwnedElements`, `Borrowed`, `BorrowedMut`, `BorrowedFrom` and
`BorrowedMutFrom` on methods, parameters, fields and results. An `[Owned]` on a C# type stays,
since an ORM uses that name for entity classes. It removes unused proof imports, new copies of
the bundled annotation files, and files that contain only specs in supported containers.
It also cleans literal `Compile` entries for omitted files and added `CONTRACTS_FULL`
definitions from changed project, props and targets files.

Review the preview before sharing. Recognition uses syntax and names, so aliases, custom
helpers, conditional code and project-specific configuration can require manual edits.
Comments, string literals, editor settings and tool manifests may still mention the prover.
The exporter warns about common remaining references. It stops on ambiguous changes such
as modifying an existing contract, marking an existing method as a spec, or calling an
unknown function inside a proof argument. It also stops if an F# file with proof references
uses conditional compilation, since inactive branches may contain application code.
For F# specs, use a module function or static method and annotate the result with
`: bool` when the return expression does not show that it is Boolean. The exporter
keeps ambiguous methods for manual review, including overloads of existing C# methods.
It cannot establish that every property getter
or overloaded operator is pure. Keep runtime validation and ordinary regression tests in
the code you share.

## Options

```text
dotnet prove <specs.dll> [--ref a.dll] [--shim Name=model.dll] [--corelib p.dll] [--no-neighbours] [-v] [--z3 path]
                         [--only name] [--mutate | --mutate-contracts | --infer | --suggest [--suggest-budget ms] [--suggest-null-checks] [--suggest-initial state] [--suggest-specs]] [--fsharp-purity] [--widths 32,64] [--object-limit n] [--opaque Type::Method] [--timeout s] [--jobs n] [--replay] [--report text|msbuild|json]
dotnet prove mcp [--root <trusted-directory>]
dotnet prove skill
dotnet prove annotations <fsharp|csharp> [output-file]
```

| Option | Effect |
| --- | --- |
| `--fsharp-purity` | [Check eligible F# functions for side effects](specs.md#checking-purity) in the input assembly. Off by default. |
| `--suggest` | [Discover contracts](specs.md#discovering-contracts) on supported C# and F# methods, including `NoThrow` and complete `Throws` lists. Existing checks retain their exit status. Incompatible with `--infer` and `--replay`. |
| `--suggest-null-checks` | Include standalone null preconditions for parameters that can be null or lack nullability metadata. Requires `--suggest`. |
| `--suggest-budget ms` | Allow this many milliseconds of speculative checking per method across all widths and caller checks. The default is 1000. Requires `--suggest`. |
| `--suggest-initial state` | Start workflow discovery at a named state, for example `Pending`. Defaults to the named zero enum member, the first declared F# union case or the initializer function `initial` for [record states](proofs.md#record-states). Use with `--suggest` and optionally `--only Apply`. |
| `--suggest-specs` | Print proposed C# or F# state machine specs for manual review. Requires `--suggest`. |
| `--infer` | Check eligible static methods even without annotations and [suggest verified contracts](specs.md#inferring-contracts). On proved data-carrying workflows, also check [which fields commands preserve](proofs.md#identity-retries-and-balances). Off by default. |
| `--mutate` | [Check spec strength](specs.md#checking-spec-strength-with-mutations) by changing one operation at a time. Use `--only` to select the implementation. |
| `--mutate-contracts` | [Check caller dependencies](specs.md#which-guarantees-do-callers-need) by withholding one `Ensures` clause at a time. Select the callee with `--only`. Requires compiled contracts. |
| `--only name` | Select all overloads with this exact, case-sensitive name and check the contracts they rely on. Supply the option once. A blank name is invalid. |
| `--widths 32,64` | Check both native integer sizes. The default is the host process width. |
| `--opaque Type::Method` | Assume a static helper over string, `bool`, `char`, integer and enum values is pure, total and deterministic for this proof run. Use a full signature to select an overload. Repeat for multiple helpers. Incompatible with mutation, replay, discovery and inference. See [scope and limitations](support.md#opaque-deterministic-helpers). |
| `--require-unconditional` | Fail any proof that depends on a [trusted `Assume`](specs.md#which-assumptions-does-a-proof-trust), a [trusted contract](specs.md#trusting-a-contract-for-outside-code), an opaque helper or a shim. Its status stays `conditional`. Expected failures are unaffected. Incompatible with mutation analysis. |
| `--object-limit n` | Allow up to `n` additional objects per type and `n` arrays per element type. Use a positive integer. The default is 4. See [following object references](support.md#following-object-references). |
| `--jobs n` | Check up to `n` methods or native widths concurrently. The default is the number of available processors, capped at four. Use `--jobs 1` to limit memory use. Replay always runs serially. |
| `--timeout s` | Set the time limit per Z3 query in seconds. The default is 300. Zero disables the timeout. |
| `--ref a.dll` | Read an additional assembly. Repeat for multiple assemblies. |
| `--shim Name=model.dll` | Substitute a [proof model](#proof-shims) for one dependency. Repeat for multiple dependencies. |
| `--corelib p.dll` | Use a specific core library. |
| `--no-neighbours` | Skip automatic discovery of assemblies beside the input DLL. |
| `-v` | List the assemblies read. |
| `--z3 path` | Choose a Z3 executable. |
| `--replay` | Run supported counterexamples in .NET. |
| `--report json` | Emit one [JSON report](#json-reports) for scripts and [MCP clients](mcp.md). |
| `--report msbuild` | Emit source diagnostics for editors and builds. |

Run `dotnet prove Specs.dll --suggest --widths 32,64` for an advisory scan. Include the portable PDB next to the DLL to see source locations. A successful run can have zero suggestions. Use `--only` to limit the methods considered for edits. The caller check still scans the assembly. Discovery considers methods with fewer calls first and prints findings as it goes. `--timeout` limits individual solver queries. `--suggest-budget` bounds the speculative work for one method and leaves normal proof checks unchanged. A method that runs out of time can still receive copy-only hints. Review [range, result and collection suggestions](specs.md#discovering-contracts) with their evidence labels. Treat **Suggested** as unverified and **Incomplete** as unknown.

To try inference on one method, run `dotnet prove Specs.dll --infer --only Divide`.
The CLI prints suggestions under the original result for each native width. It leaves
source files alone. A failing method still exits with code 1. Inference can reveal
failures in methods that the default check would skip. The extra candidate queries
have a short time limit of 150 ms each. An undecided candidate is omitted.

Workers reuse Z3 processes and reset them between scripts. Reports keep their
original order. Within a worker, identical scripts can reuse a result only
when every question was answered `unsat`. The CLI keeps this cache in memory. VS Code can also reuse successful queries from its private project cache.

For batches of fully quantified questions with a timeout above five seconds,
the prover spends up to five seconds per question in the batch. It retries
each undecided question in isolation with the remaining time. If the answer
is still unknown, the proof remains undecided.

Set `PROVE_KEEP=1` to run each script from a separate file and print its path.
This also disables reuse of answers. Wrappers named something other than
`z3` or `z3.exe` receive the script as a file.

## Replay counterexamples

Use `--replay` **only with trusted assemblies and dependencies**. It runs the compiled spec on
each supported counterexample in a fresh .NET process with your permissions. The process has
a five-second timeout and can have side effects. By default the prover only reads the IL.

Does dividing `1.0` by zero always give **positive** infinity? Ask DotNetProve to check every `double`.

```csharp
[Prove]
static bool SignedZero(double d) => d != 0 || 1 / d > 0;
```

```text
FAIL SignedZero (nint 64): returns false at Specs::SignedZero when d = -0
       replay #1 confirmed (returned false)
```

**Negative zero** compares equal to zero, but `1 / -0.0` gives negative infinity.
We can prove that either sign of zero gives an infinity.

```diff
- static bool SignedZero(double d) => d != 0 || 1 / d > 0;
+ static bool SignedZero(double d) => d != 0 || double.IsInfinity(1 / d);
```

```text
ok   SignedZero (nint 64): proved
```

Run the [original check](../tests/replay/Specs.cs) from the repository root with
[Z3 on your PATH](#run-from-source).

```sh
dotnet build tests/replay -c Release -o out/replay
dotnet run -c Release --project src/DotNetProve -- out/replay/Specs.dll --only SignedZero --replay
```

The first run fails as expected (exit code 1). To see it pass,
try the one-line change above and rerun both commands. Undo the edit afterward to keep the test intact.

Replay numbers follow the problems listed for each method. A confirmation means .NET returned
`false` or threw the predicted exception type. Replay checks the outcome only, without checking
the exact throw site. A mismatch shows what happened instead. The proof verdict, exit code and
MSBuild errors stay the same. A timeout or a worker failure is reported as inconclusive.

For example, replay confirms `OverflowException` for `Math.Abs(int.MinValue)`
and `Math.Abs(long.MinValue)`. See [why the position of a cast matters](self-verification.md#when-is-widening-too-late).

Replay supports static `[Prove]` and `[ProveFails]` methods at the host's native integer width.
Inputs can include integers, enums, bools, chars, `Half`, `float`, `double`, `decimal`, nulls,
strings up to 16 UTF-16 code units and one-dimensional scalar arrays up to 16 bytes.
Longer strings and arrays have only a prefix in the model. Replay skips those,
unsupported signatures and methods that need runtime contract rewriting.
It also skips states introduced by loop induction, since the input alone
may never reach the state allowed by the invariant.

### F# list counterexamples

Follow [the income cutoff guide](how-to/check-income.md) to produce a
failing list, replay it, and check the corrected implementation.

After finding a failure, the prover asks for a short input that triggers
the same failure. It can show records, nested lists and both cases of a
[decimal income union](proofs.md#filtering-records-by-a-total). For example,
raising the cutoff to 10,001 can produce this report.

```text
people = [{ Name = ""; Incomes = [Freelancer 10001m] }]
people[0] Incomes total = 10001m, expected excluded, actual included
```

#### What the witness includes

For a directly returned `Prove.IsFilterOf` check over the same source,
the index identifies the first input where the selection differs. The
report can include the total when the prover summarized the decimal sum.
For a directly returned [`Prove.IsSubsequenceOf`](proofs.md#raising-a-filter-cutoff)
over two filters of the same source, the report identifies the first lost
match and skips extra matches allowed by the new filter.
The [mixed-income example](../tests/broken-fsharp/ListExample.fs) also
exercises both union tags and a fractional amount.

A spec can also take the record or a matching union case directly. For
example, a sum that subtracts freelance income can fail with
`p = { Name = ""; Incomes = [Freelancer 1m] }`.

The search for a displayable example covers up to four arguments of
these types combined, eight items per list and 16 UTF-16 code units
per string field. These limits apply only after the proof has failed.
If the solver cannot supply a complete example within the budget, the
report keeps any available lengths and skips replay of those inputs.

#### Replaying a list

Use `--replay` on trusted code to reconstruct the values in the worker.
Two names displayed as `"Ada"` can be the same string object or two different
objects. Replay uses the model's string IDs across records and arguments,
including references to interned literals. It skips distinct empty string
identities that the runtime cannot reconstruct. For list examples that
compare string references, use replay. The editor suppresses Unquote
drafts because writing each name as a literal can change the result.

Library builds can supply the matching FSharp.Core through the assembly's
`.deps.json` and the local NuGet cache. For a public Boolean spec, VS Code
can [draft an Unquote regression test](../vscode/README.md#generate-an-unquote-regression-test)
from a complete supported counterexample.

## Proof shims

Use `--shim` when the application calls a library that the prover cannot
follow. A shim is a separate .NET assembly containing your model of that
library. The prover reads the original application IL and substitutes the
model during analysis. It leaves the application's files untouched.

For example, the [EF Core experiment](../experiments/shims/README.md)
checks whether an unauthorized caller can request a save. Build the
application and specs against the real package and build the model separately.
With Z3 on PATH or `Z3` set, run these commands from the repository root.

```sh
dotnet build experiments/shims/Specs -c Release
dotnet build experiments/shims/Model -c Release
dotnet run -c Release --project src/DotNetProve -- \
  experiments/shims/Specs/bin/Release/net10.0/Specs.dll \
  --shim Microsoft.EntityFrameworkCore=experiments/shims/Model/bin/Release/net10.0/Model.dll \
  --only SavePolicy --report json
```

The result is `conditional`. Change the filter to `LateAuthorization` to
see an unauthorized save request. Both results depend on an override that
records calls and returns a symbolic integer. They leave real database
effects and exceptions unverified.

### Writing a model

- Use the dependency's case-sensitive assembly name on the left and a
  compiled implementation DLL on the right. Keep the model outside the
  application output. Supply the original DLL beside the specs or with
  `--ref`, including when using `--no-neighbours`. The original assembly
  identity must match the references, including version and public key token.
  The model may have its own name and version.
- Model every referenced type and directly referenced method of the target
  in the assemblies supplied, even with `--only`. Use matching namespaces,
  type names, base types, signatures and dispatch. Give methods ordinary
  bodies in the [supported subset](support.md). A shim replaces an entire
  dependency. There is no fallback to individual methods of the real DLL.
- Use non-generic classes. The specs can inspect model fields such as
  call counters. Keep those fields out of the application. Model all
  outcomes relevant to the claim, for example with symbolic parameters.
  Check a deliberately faulty version to make sure the model exposes it.
- Invalid bindings exit with code 2. The specs, CoreLib, framework facades,
  `System.*` assemblies and FSharp.Core cannot be replaced. Shims cannot
  be combined with replay, inference or discovery. The CLI does not run
  models to reproduce counterexamples.
- Every check in a shim run carries the same assumptions, including callers
  and checks that may not use a model. Text output lists them. MSBuild also
  emits warning `PROVE010`. Run without shims to check the original dependencies.

## JSON reports

Use `--report json` for the same report the MCP tools return in
`structuredContent`. See [mutation reports](#mutation-reports) for the
`mutations` and `contracts` arrays. Each proof entry in `checks` includes the signature, native
width, dependencies, source position when available and a `status` of
`proved`, `conditional`, `bounded`, `refuted`, `skipped`, `unknown`, `dependency_unproved` or
`error`. [Reachability checks](business-rules.md#finding-a-reachable-state)
also return `reachable` with a `witness` or `unreachable` with a failed
expectation. [Opaque deterministic calls](support.md#opaque-deterministic-helpers)
make successful proofs `conditional` and list the helper signatures in
`opaqueAssumptions`. An [`Assume` taken on trust](specs.md#which-assumptions-does-a-proof-trust)
and a [trusted contract](specs.md#trusting-a-contract-for-outside-code) also make a proof `conditional`.
The `assumptions` array lists all of them. Each entry has a `kind` and a `method` signature. A
`trustedContract` entry gives the real method there, the `contract` that describes it and the
contract's `source`. An `opaqueDeterministic` entry has no other details. An `assume` or `requires` entry has its
`source`, any `message` and an `origin`. The origin is `written`, `inlined` for a copy of an F#
helper's `Assume`, or `unknown` when the [F# source was not found or doesn't settle it](specs.md#special-cases). A
`requires` entry always has an `unknown` origin. Shims stay in the top-level `shims` array. Read `diagnostics` for warnings, including unreachable assertions.
Inspect `problems` for counterexample values, histories and source locations.
With `--shim`, the top-level `shims` array lists each original `assembly`,
its `version` and the absolute `model` path. A full success becomes
`conditional` and can exit 0. A reachability check that succeeds with a
shim keeps the model history in `witness` and reports `conditional`.
Bounded results, counterexamples and
unresolved checks retain their statuses under the same assumptions.
A witness marked `underInvariant` may describe an unreachable loop state.

### Counterexamples and source locations

For supported counterexamples, `checks[].explanations` describes a symbolic
path without executing the assembly. Each entry pairs the displayed `input`
with its own `steps`. A step can include a scalar `binding` and a one-based
source range (`line`, `column`, `endLine`, `endColumn`) with an exclusive end.
The range comes from the matching portable PDB and may cover several operations.
Use the matching source revision when displaying it.

When available, `arguments` lists Boolean and 32-bit or 64-bit integer inputs
in parameter order. Values are strings to preserve 64-bit precision.
`testableSpec` identifies a public Boolean spec with a false result and
complete scalar arguments that passes the prover's checks for drafting a test.
The [VS Code action](../vscode/README.md#generate-an-unquote-regression-test)
also checks the F# declaration and target. A draft still needs to be run.

For a recognized [concurrent check](concurrency.md), `checks[].concurrency`
reports the `marker`, `workers` and `memoryModel`. Each concrete concurrent
counterexample also has a `problems[].schedule` object. Its `inputs` maps
spec parameters to integers and Booleans. Its `steps` lists events in order.
The `message` names the failure and includes wait sites and lock owners
for a deadlock. A check can have concurrency metadata and still be skipped.
See the [MCP example](mcp.md#check-a-race-and-its-fix) for both outcomes.

### Interpreting the verdict

Only `proved` establishes the full claim under the stated assumptions and
supported model. `expectationsMet` follows the CLI exit code, so it can be
true for an expected refutation or skip. In a proof run, no matching checks
gives an empty `checks` list, an `error` message and exit 1. Invalid CLI arguments and setup
errors still go to stderr with exit 2.

With `--suggest`, read `discovery.widths`, `discovery.examined` and
`discovery.methods`. Each method with findings lists suggestions, the number
of direct callers, any reason a precondition was withheld and labeled
[advice](specs.md#reading-a-discovery-result). Add `--suggest-specs` to
include available draft specs. An unfiltered discovery run can succeed with
zero checks and zero candidates. With `--suggest --only name`, at least one
proof must run or discovery must examine a matching method. An excluded
helper or generic method alone gives exit 1. An examined method may yield
no suggestions. A failed proof expectation still gives exit 1.

## Build diagnostics

`--report msbuild` prints each problem as a compiler error in your editor or build output.
Source locations come from the portable PDB beside the assembly or embedded in it.

```text
Failures.cs(16,9): error PROVE001: Add (nint 64): breaks the invariant of Counter (IL_000c) ...
Failures.cs(51,38): error PROVE001: CallsBadly (nint 64): breaks the Requires of D::Half ...
```

A broken invariant or `Ensures` points at its own line, a broken `Requires` at the call, a spec that
returns false or is skipped at the method. A missing z3 is `error PROVE002`. If the prover finds
nothing to check, it reports `error PROVE003`. Check that `CONTRACTS_FULL` is defined.

The [vacuous proof checks](specs.md#checking-for-vacuous-proofs) run automatically.

| Code | Severity | Meaning |
| --- | --- | --- |
| `PROVE004` | Error | Contradictory preconditions rule out every input. |
| `PROVE005` | Warning | Earlier conditions already imply this one. |
| `PROVE006` | Warning | No allowed input reaches this assertion. |
| `PROVE007` | Error | The solver could not decide whether an input is allowed. The proof is skipped. |
| `PROVE008` | Error | No allowed input matches this [decision rule](specs.md#checking-decision-tables). |
| `PROVE009` | Error | The solver could not establish whether this decision rule can match. The proof is skipped. |
| `PROVE011` | Warning | No execution reaching this [trusted `Assume`](specs.md#which-assumptions-does-a-proof-trust) can satisfy it. |

Warnings alone leave the exit code at 0.

## Assembly discovery

By default the prover reads every assembly beside the specs that contains IL. It uses the
`System.Private.CoreLib` of the target .NET version, preferring the newest installed stable patch
over previews. A self-contained build uses its own copy beside the specs.

If the requested minor version is missing, the prover tries the lowest higher minor of the same
major. For .NET Standard or a missing runtime it uses the tool's own CoreLib and reports this
on stderr. Use `--corelib` to override this choice. The prover ignores `rollForward` settings.

## Mutation reports

Agents can request the same reports through [`mutate_project` and
`mutate_contracts` over MCP](mcp.md#check-specification-strength).

Run `dotnet prove Rules.dll --mutate --only eligible --widths 32,64 --report json`.
In the [income example](specs.md#checking-spec-strength-with-mutations),
`--only eligible` tells DotNetProve to try edits inside `eligible` while
keeping `rejectsHighIncome` fixed. This analysis runs serially. Run the ordinary proof command too
to check the rest of the assembly. Mutation analysis accepts text and JSON
output and cannot be combined with shims, replay, inference, discovery or
`--fsharp-purity`.

Read `mutations` in this report. Each entry gives the method signature,
native width, IL site, source span when available, change, status and direct
specs. The `counterexample` inputs show where the original and modified
methods return different results. For a killed mutation, `detectedBy` and
`failure` identify the check that failed and explain why. The input that
breaks a spec can differ from the input in `counterexample`. The report also includes
`counts` by status, `errors` and `expectationsMet`.

For [workflow guards](specs.md#workflow-guard-mutations), `counterexample`
is the first failing history. `killedBy` lists every detecting rule.
`undetected` and nonempty `unresolved` lists return exit 1.

Exit 0 requires at least one mutation, no errors and every change killed
or equivalent at each requested width. Surviving, uncovered or inconclusive
changes and empty selections return 1. Invalid options return 2.

Run `dotnet prove Rules.dll --mutate-contracts --only Discount --report json`
separately. Build with `CONTRACTS_FULL`. DotNetProve keeps the body of
`Discount` intact and withholds one of its `Ensures` clauses at a time
when checking callers. Read `contracts` for one entry per
clause and width, including `site`, `source`, `status` and the individual
`callers` with their proof results. A failure under a weakened contract
describes what that contract allows. The real implementation may never
produce that behavior.

This mode returns 0 when every selected clause is required by at least
one direct caller and all analyses completed. It returns 1 for preserved,
uncovered or inconclusive clauses, errors or empty selections. An API can
intentionally promise more than its current callers need.

## Exit codes

The prover exits with 0 when all checks meet their expectations. An unexpected failure or skip
returns 1. See [expected failures](specs.md) for how `[ProveFails]` changes the expected outcome.

For CI that requires a proof, run without `--suggest` and check the
[JSON report](#json-reports) for the intended signature, each required width
and status `proved`. Add `--require-unconditional` to fail the run on a
`conditional` proof. A blank `--only` value or a repeated `--only` option
gives exit 2. The command-line name overrides `PROVE_ONLY`, which also
requires a nonblank name when used. See the
[worked examples](self-verification.md#when-can-a-run-with-no-checks-succeed).
