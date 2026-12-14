# Install and run DotNetProve

Use the .NET 10 SDK or newer. Run the commands below from the repository root.

## Run from source

With `z3` on your PATH, you can run the prover directly against a compiled assembly.

```sh
dotnet build examples/quicksort -c Release
dotnet run -c Release --project src/DotNetProve -- examples/quicksort/bin/Release/net10.0/QuickSort.dll
```

To install Z3, use `pip install z3-solver`, `brew install z3` or `apt install z3`.
You can also pass `--z3 path/to/z3` or set the `Z3` environment variable.

For background checks and squiggles on save, install the [VS Code extension](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove).
Its platform-specific VSIX includes the prover and Z3 and enables `CONTRACTS_FULL` in a separate build.

## Install as a .NET tool

Install the published CLI with `dotnet tool install -g DotNetProve`.
After installation, run `dotnet prove path/to/bin/Release/net10.0/MySpecs.dll`.

To build the packages locally, you'll need Bash, Python 3 with pip, curl and unzip.

```sh
scripts/fetch-z3.sh                     # z3 for every platform, into z3/<rid>/
dotnet pack src/DotNetProve -c Release -o packages
dotnet tool install -g --add-source packages DotNetProve
```

Packages for macOS, Linux and Windows on x64 and Arm64 include Z3 from the `z3-solver`
wheels on PyPI. Linux needs glibc 2.27 (x64) or 2.38 (Arm64). Windows packages include the
Visual C++ runtime DLLs for `z3.exe`. The MIT license for Z3 is in `z3/z3-LICENSE.txt`.
On other platforms the tool looks for `z3` on PATH.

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
invariants and `Prove` calls, proof methods marked `Prove` or `ProveFails`, and marks
such as `NoAlloc`, `NoOverflow`, `EquivalentTo`, `Deterministic`, `NoEscape`, `SeparateInputs` and F# `Impure`. It removes unused proof imports, new copies of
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
dotnet prove <specs.dll> [--ref a.dll] [--corelib p.dll] [--no-neighbours] [-v] [--z3 path]
                         [--only name] [--infer | --suggest [--suggest-budget ms] [--suggest-null-checks] [--suggest-initial state] [--suggest-specs]] [--fsharp-purity] [--widths 32,64] [--timeout s] [--jobs n] [--replay] [--report text|msbuild|json]
dotnet prove mcp [--root <trusted-directory>]
```

| Option | Effect |
| --- | --- |
| `--fsharp-purity` | [Check eligible F# functions for side effects](specs.md#checking-purity) in the input assembly. Off by default. |
| `--suggest` | [Discover contracts](specs.md#discovering-contracts) on supported C# and F# methods. Existing checks retain their exit status. Incompatible with `--infer` and `--replay`. |
| `--suggest-null-checks` | Include standalone null preconditions for parameters that can be null or lack nullability metadata. Requires `--suggest`. |
| `--suggest-budget ms` | Allow this many milliseconds of speculative checking per method across all widths and caller checks. The default is 1000. Requires `--suggest`. |
| `--suggest-initial state` | Start workflow discovery at a named state, for example `Pending`. Defaults to the named zero enum member, the first declared F# union case or the initializer function `initial` for [record states](proofs.md#record-states). Use with `--suggest` and optionally `--only Apply`. |
| `--suggest-specs` | Print proposed C# or F# state machine specs for manual review. Requires `--suggest`. |
| `--infer` | Check eligible static methods even without annotations and [suggest verified contracts](specs.md#inferring-contracts). Off by default. |
| `--only name` | Check one method and the contracts it relies on. |
| `--widths 32,64` | Check both native integer sizes. The default is the host process width. |
| `--jobs n` | Check up to `n` methods or native widths concurrently. The default is the number of available processors, capped at four. Use `--jobs 1` to limit memory use. Replay always runs serially. |
| `--timeout s` | Set the time limit per Z3 query in seconds. The default is 300. Zero disables the timeout. |
| `--ref a.dll` | Read an additional assembly. Repeat for multiple assemblies. |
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

Replay supports static `[Prove]` and `[ProveFails]` methods at the host's native integer width.
Inputs can include integers, enums, bools, chars, `Half`, `float`, `double`, `decimal`, nulls,
strings up to 16 UTF-16 code units and one-dimensional scalar arrays up to 16 bytes.
Longer inputs have only a prefix in the model. Replay skips those, unsupported signatures and
methods that need runtime contract rewriting. It also skips states introduced by loop induction,
since the input alone may never reach the state allowed by the invariant.

## JSON reports

`--report json` emits the same object that the [MCP tools](mcp.md) return
in `structuredContent`. Each entry in `checks` identifies the assembly,
signature, native width, dependencies and source location when available.
Its `status` is `proved`, `bounded`, `refuted`, `skipped`, `unknown`,
`dependency_unproved` or `error`. Only `proved` establishes the full claim
under the proof's assumptions. Read `diagnostics` for warnings and
`problems[].counterexample` for inputs or histories. A witness
marked `underInvariant` may describe an unreachable loop state.

`expectationsMet` follows the CLI exit code. It can be true for an expected
refutation or skip. A missing spec yields an empty `checks` list, an `error`
and exit 1. Invalid arguments are reported on stderr with exit 2.

With `--suggest`, read `discovery.widths`, `discovery.examined` and
`discovery.methods`. Each method with findings lists suggestions, the number
of direct callers, any reason a precondition was withheld and labeled
[advice](specs.md#reading-a-discovery-result). Add `--suggest-specs` to
include available draft specs. A discovery run can succeed with zero proof
checks or no findings. Neither establishes a policy.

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

Warnings alone leave the exit code at 0.

## Assembly discovery

By default the prover reads every assembly beside the specs that contains IL. It uses the
`System.Private.CoreLib` of the target .NET version, preferring the newest installed stable patch
over previews. A self-contained build uses its own copy beside the specs.

If the requested minor version is missing, the prover tries the lowest higher minor of the same
major. For .NET Standard or a missing runtime it uses the tool's own CoreLib and reports this
on stderr. Use `--corelib` to override this choice. The prover ignores `rollForward` settings.

## Exit codes

The prover exits with 0 when all checks meet their expectations. An unexpected failure or skip
returns 1. See [expected failures](specs.md) for how `[ProveFails]` changes the expected outcome.
