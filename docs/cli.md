# Install and run DotNetProve

[CLI cookbook](how-to/cli-cookbook.md) · [All options](#options) · [Mutation reports](reference/reports.md#mutation-reports) · [Troubleshooting](how-to/troubleshooting.md) · [AI agents](agents/index.md)

DotNetProve is a command-line tool. You build your project as usual, then point
the tool at the compiled DLL, and it checks the specs and contracts inside.

This page has four parts:

- how to install the tool, or [run it from source](#run-from-source)
- a [table of every option](#options), grouped by what you want to do
- [longer explanations](#options-in-more-detail) of the options that need one
- how the tool [finds your assemblies](#assembly-discovery) and what its
  [exit codes](#exit-codes) mean

For ready-made commands for common tasks, use the [CLI cookbook](how-to/cli-cookbook.md).

## Install as a .NET tool

With the [.NET 10 SDK](https://dotnet.microsoft.com/download/dotnet/10.0)
or newer, install [DotNetProve from NuGet](https://www.nuget.org/packages/DotNetProve).

```sh
dotnet tool install -g DotNetProve
dotnet prove --help
```

`-g` installs the tool for your user account, so `dotnet prove` works in any
directory. The second command prints the usage text, which shows that the
installation worked.

To update later, use `dotnet tool update -g DotNetProve`.

Now run `dotnet prove path/to/MySpecs.dll` on the assembly containing your
specs. If you have none yet, [try a first proof](get-started/index.md#try-a-first-proof)
in a new C# or F# project.

### Run a bundled example

Try a [LeetCode lesson](leetcode/index.md#run-a-proof) from any directory
with the .NET 10 SDK. The tool builds its own copies of the C# and F#
sources in a temporary directory.

```sh
dotnet prove example --list
dotnet prove example MergeAlternately
dotnet prove example MergeAlternately --mistake
```

The first command lists project names. The second runs the same tests
in both languages and checks every named proof at 32 and 64 bits.
The third prints a deliberate edit and checks its effect. For this lesson,
the runtime result changes from `"xaybcd"` to `"aabbcd"`. Other lessons
require a solver refutation at both widths. Exit code zero for
`--mistake` means the exercise reproduced the expected failure.

If your installed version lacks `example`, [run from source](#run-from-source)
with `dotnet run -c Release --project src/DotNetProve -- example MergeAlternately`.

### Check a quotation

Run `dotnet prove fsi` to open F# Interactive with the quotation library
already referenced. Try these lines at the prompt.

```fsharp
open DotNetProve.Quotations;;
prove <@ fun (x: int) -> x + 1 > x @>;;
// Counterexample ["x = 2147483647 (0x7FFFFFFF)"]

prove <@ fun (x: int) -> x = System.Int32.MaxValue || x + 1 > x @>;;
// Proved
```

Both properties cover all signed 32-bit integers. At the largest one,
`x + 1` wraps to the smallest. The second property allows that case.

You can splice quoted lambdas into a larger property. This example asks
whether adding two positive integers always gives a positive result.
The prover finds a pair whose sum wraps.

```fsharp
open DotNetProve.Quotations;;
let positive = <@ fun (x: int) -> x > 0 @>;;
prove <@ fun x y -> not ((%positive) x && (%positive) y) || x + y > 0 @>;;
```

Each call translates the quotation into a temporary IL method marked
`[<Prove>]`, runs the same installation's prover and deletes the temporary
directory. No project build is needed. The input must be a curried function
with one or more distinct named `int` or `bool` parameters and a `bool`
result. Use literals, immutable `let`, `if`, `&&`, `||`, `not`, equality,
signed comparisons, unchecked integer `+`, `-`, `*` and direct applications
of quoted lambdas.

| Result | Meaning |
| --- | --- |
| `Proved` | The property holds for every input without assumptions. |
| `Counterexample inputs` | The prover found inputs that make the property false. |
| `Unsupported reason` | Translation stopped. Examples include division, checked arithmetic, mutable bindings, property reads and ordinary helper calls. |
| `Unresolved reason` | The prover could not establish a verdict, for example when Z3 is missing or a check times out. |

The default prover budget is 10 seconds. Use `proveWithBudget 30000 quotation`
for 30 seconds. To check methods in a compiled project, use a
[Boolean spec](specs.md) that calls the actual implementation.

**Mutation testing.** Use two quotations to find mistakes a postcondition misses.
The first describes the implementation. The second takes the same inputs in
order, followed by the result, and returns a Boolean. Both use the subset above.
The implementation can return an `int` or a `bool`.

```fsharp
open DotNetProve.Quotations;;
let eligible = <@ fun (income: int) -> income <= 10 @>;;
let rejectHigh = <@ fun income accepted -> income <= 10 || not accepted @>;;
let exact = <@ fun income accepted -> accepted = (income <= 10) @>;;

mutate eligible rejectHigh;;
mutate eligible exact;;
```

`mutate` checks the original unconditionally, then applies [body mutations](topics/spec-strength.md#checking-spec-strength-with-mutations)
only to `eligible`. Changing 10 to 9 survives `rejectHigh` at income 10.
The exact postcondition catches that edit. The two stages share a 10 second
budget. Use `mutateWithBudget 30000 eligible exact` for 30 seconds.

- `Analyzed report` contains the JSON mutation report. Check each row of
  `report.GetProperty("mutations")`, especially `survived` rows and their
  counterexamples. Even a complete run only covers the edits generated.
- `Incomplete (reason, report)` leaves the analysis open. Inspect the partial
  results and errors, including when there were no supported edits.
- `NotAnalyzed verdict` means the original was refuted, translation failed
  or the check could not finish.

**Existing session.** Run `dotnet prove fsi --path` in a terminal. In FSI,
use `#r @"<printed path>";;` followed by `open DotNetProve.Quotations;;`.

**Scripts.** Run `dotnet prove fsi --exec Check.fsx` on a trusted script.
FSI executes the script normally. The prover reads the quoted property
without calling it. The command forwards the FSI exit code, so make the
script fail explicitly when you require a proof.

```fsharp
open DotNetProve.Quotations

match prove <@ fun x -> x = System.Int32.MaxValue || x + 1 > x @> with
| Proved -> printfn "Increment checked"
| result -> failwithf "Increment check failed: %A" result
```

From a checkout, run `dotnet run -c Release --project src/DotNetProve -- fsi`
if the installed version lacks this command.

### Add the annotations to your project

Attributes such as `[Prove]` and helpers such as `Prove.Assume` come from a
source file that you add to your project. The installed tool can write it for you:

- `dotnet prove annotations fsharp` creates `Prove.fs`.
- `dotnet prove annotations csharp` creates `Prove.cs`.

To choose a different path, add an output file at the end. The command refuses
to overwrite existing files. In F#, compile the file before any code that uses
the markers.

### Use it with an AI agent or an editor

For a guided setup, see [Codex](agents/codex.md) or [Claude Code](agents/claude-code.md).
Two commands support agents:

- `dotnet prove mcp --root /path/to/trusted/repo` starts the
  [MCP server](mcp.md), which lets an agent run checks.
- `dotnet prove skill` prints the directory containing `SKILL.md` and the C#
  and F# examples. Those files teach an agent how to use the tool. Copy that
  directory into `~/.agents/skills/` or `~/.claude/skills/`, and refresh the
  copy after tool updates.

The [VS Code extension](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove)
includes the prover and Z3. It enables `CONTRACTS_FULL`, the setting that keeps
`Contract` calls in the compiled code, in a separate build.

### Supported platforms

Z3 is the solver that DotNetProve asks whether any input breaks a claim. On
these platforms the package already includes it:

| System | Processors | Notes |
| --- | --- | --- |
| macOS | x64, Arm64 | |
| Linux | x64, Arm64 | Needs glibc 2.27 on x64 or 2.38 on Arm64. |
| Windows | x64, Arm64 | The package includes the Visual C++ runtime DLLs for `z3.exe`. |

On other platforms the tool looks for `z3` on PATH.

The bundled Z3 comes from the `z3-solver` wheels on PyPI. Its MIT license is in
`z3/z3-LICENSE.txt`.

## Run from source

You can skip this section if you installed the tool. Run from source to try
changes on `main`, or to run the examples with the matching version of the
prover. Clone the repository and switch to its root directory.

```sh
git clone https://github.com/OnurGumus/DotNetProve.git
cd DotNetProve
```

To use the same Z3 as the packaged tool, run this once on a supported platform
with Bash, Python 3 with pip, curl and unzip.

```sh
scripts/fetch-z3.sh --host
```

The next source build copies the solver and license from `z3/<host-rid>/`
beside the CLI in its `z3` directory. Builds never download Z3 automatically.
You can also use `z3` on PATH, pass `--z3 path/to/z3` or set the `Z3`
environment variable to the executable. For example, to reuse the solver
from a global tool installation on macOS or Linux, run

```sh
export Z3="$(dotnet prove skill)/../../z3/z3"
```

Then build an example and run the prover against the compiled assembly.

```sh
dotnet build examples/quicksort -c Release
dotnet run -c Release --project src/DotNetProve -- examples/quicksort/bin/Release/net10.0/QuickSort.dll
```

Other pages write `dotnet prove`. To follow them from source, replace
`dotnet prove` with `dotnet run -c Release --project src/DotNetProve --` and
stay in the repository root. Keep the assembly path and options after the final
`--`, which separates the prover's arguments from those of `dotnet run`.

### Build the tool packages locally

To build the packages locally, you'll need Bash, Python 3 with pip, curl and unzip.

```sh
scripts/fetch-z3.sh                     # z3 for every platform, into z3/<rid>/
dotnet pack src/DotNetProve -c Release -o packages
dotnet tool install -g --add-source packages DotNetProve
```

`<rid>` stands for a .NET platform name, such as `osx-arm64`.

## Options

Most runs need only the DLL and perhaps `--only`. For example, this checks one
spec at both native integer sizes:

```sh
dotnet prove MySpecs.dll --only MySpec --widths 32,64
```

Here is the full syntax. Square brackets mark optional parts, and `|` separates
alternatives.

```text
dotnet prove <specs.dll> [--ref a.dll] [--shim Name=model.dll] [--corelib p.dll] [--no-neighbours] [-v] [--z3 path]
                         [--only name] [--check-callers] [--use-bodies] [--mutate | --mutate-contracts | --infer | --suggest [--suggest-budget ms] [--suggest-null-checks] [--suggest-initial state] [--suggest-specs]] [--fsharp-purity] [--widths 32,64] [--zero-promotion-oom] [--object-limit n] [--opaque Type::Method] [--trust-file path] [--require-trusted | --require-unconditional [--allow-assumption Type::Method]] [--solver-memory MB] [--timeout s] [--budget ms] [--jobs n] [--replay] [--coverage] [--coverage-assembly name] [--min-line-coverage percent] [--max-crap score] [--min-branch-coverage percent] [--diff ref] [--save-baseline file] [--baseline file [--fail-on-regression]] [--with-mutations] [--report text|msbuild|json]
dotnet prove mcp [--root <trusted-directory>]
dotnet prove skill
dotnet prove fsi [--path | <FSI arguments>]
dotnet prove annotations <fsharp|csharp> [output-file]
dotnet prove export --base <ref> --branch <new-branch> [--dry-run] [--squash [--message <text>]] [--project <path> | --no-verify]
```

The last command, `dotnet prove export`, removes proof code from a branch
before a review. It has [its own page](topics/review-branch.md).

### Choose what to check

| Option | Effect |
| --- | --- |
| `--only name` | Select all overloads with this exact, case-sensitive name and check the contracts they rely on. Supply the option once. A blank name is invalid. |
| `--widths 32,64` | Check both native integer sizes. The default is the host process width. [More on widths](#native-integer-widths). |
| `--use-bodies` | Accept callers proved by retrying with the callee implementations. Each accepted result names the bodies it depends on. |
| `--check-callers` | Include unannotated methods in the input assembly that directly call a method with an emitted `Contract.Requires`. Use `--only` with the **caller** name. Incompatible with mutation analysis and `--suggest`. |
| `--zero-promotion-oom` | Check both successful [Zero exception promotion](topics/exceptions.md#what-a-conditional-cleanup-proof-covers) and recoverable allocation failure in `Temporary.Run<int>`. Off by default. |
| `--fsharp-purity` | [Check eligible F# functions for side effects](topics/side-effects.md#checking-purity) in the input assembly. Off by default. |

When a caller fails a result check or postcondition, DotNetProve can spend up to two seconds
retrying the check with direct implementations. If this proves the caller,
the default report still fails and names the weak contracts in `weakContracts`
in JSON. With `--use-bodies` the check passes and `usedBodies` names its
implementation dependencies. Recheck the caller after changing any of them.

The retry keeps call-site checks and preconditions. It excludes calls with
argument invariants, virtual calls, recursion, trusted
contracts, opaque helpers and shims. It must finish without assumptions or
further contract dependencies. An inconclusive retry leaves the original
result intact. The option applies to verification runs only.

For example, `dotnet prove Specs.dll --check-callers --only plain` checks
whether [`plain`](../tests/inlined-contracts-fsharp/Specs.fs) meets the
requirements of `percent 1 n`. The call fails at `n = 0` because `percent`
requires a positive total. Omit `--only` to include all such callers alongside
the usual checks. For supported async methods, select the source method
by name, including when the call occurs after an await. A Boolean caller
or a task returning a Boolean may return false unless marked as a spec.

Build the callee with `CONTRACTS_FULL`. Discovery follows resolved calls in
the compiled assembly and recognizes preconditions copied by the F# compiler
when their origin is known. A call through an interface uses the `Requires`
from its [contract class](topics/type-contracts.md). Calls through delegates,
unresolved targets and calls compiled away can be missed. Review skipped
callers individually.

A call inside a lambda or local function is checked as part of the method you
wrote, so guards around it count. In the same file, `safeClosure` tests `n > 0`
before it passes on a lambda that calls `percent part n`, and it proves.
`returnedClosure` only returns such a lambda. Nothing runs it there, so the
report says `skipped: did not run` and names the generated method. Check a
method that both creates and runs the lambda instead.

### Choose the output

| Option | Effect |
| --- | --- |
| `--coverage` | Print [proof line coverage and CRAP](#proof-coverage-and-crap) by module. |
| `--coverage-assembly name` | Measure a loaded assembly by name without the DLL extension. Defaults to the input assembly. |
| `--min-line-coverage percent` | Require at least this percentage in every measured module (0 to 100). |
| `--min-branch-coverage percent` | Require this percentage of branch outcomes in each module with decisions. |
| `--diff ref` | Apply coverage thresholds to the [changed code](#gate-changed-code) since a Git revision. |
| `--save-baseline path` | Save a [baseline](#prevent-regressions) after a successful run. |
| `--baseline path` | Compare the current results with a saved baseline. |
| `--fail-on-regression` | Fail when the comparison finds a regression. Requires `--baseline`. |
| `--with-mutations` | Include [mutation scores](#compare-proof-and-mutation-coverage) and require mutation expectations to pass. |
| `--max-crap score` | Fail if any measured method exceeds this nonnegative score. |
| `--report text` | Print readable lines. This is the default. |
| `--report json` | Emit one [JSON report](reference/reports.md#json-reports) for scripts and [MCP clients](mcp.md). |
| `--report msbuild` | Emit [source diagnostics](reference/reports.md#build-diagnostics) for editors and builds. |
| `--replay` | Run [supported counterexamples](topics/replay.md) in .NET. This executes your code, so use it only with code you trust. |
| `-v` | List the assemblies read. |

### Set limits

| Option | Effect |
| --- | --- |
| `--solver-memory MB` | Limit each Z3 process to a positive number of megabytes. By default, the prover divides one eighth of the memory available to .NET among the requested jobs, with a minimum of 64 MB and a maximum of 1,024 MB per process. An `out of memory` result leaves the check unresolved. |
| `--timeout s` | Set the time limit per Z3 query in seconds. The default is 300. Zero disables the timeout. One check can ask many queries, so this does not limit the whole run. A “could not decide” message means Z3 gave no answer. Increasing the timeout may help. The check still fails with JSON status `unknown`. |
| `--budget ms` | Set the time limit for the whole run in milliseconds. There is none by default. When it ends, the report keeps every finished result and lists the others as skipped. The assemblies are always read first, usually in under a second. With `--mutate` or `--mutate-contracts`, unfinished trials are `inconclusive` and JSON sets `partial` to true. Use `--suggest-budget` for `--suggest` instead. |
| `--jobs n` | Check up to `n` methods or native widths concurrently. The default is the number of available processors, capped at four. Use `--jobs 1` to limit memory use. Replay always runs serially. |
| `--object-limit n` | Allow up to `n` additional objects per type and `n` arrays per element type. Use a positive integer. The default is 4. See [following object references](reference/objects.md#following-object-references). |

For example, `--mutate --jobs 2 --solver-memory 512` allows two solvers
with a 512 MB limit each. If an interactive solver reaches half its limit
in peak resident memory, the remaining edits for that method run serially
after the active trials finish. Z3 enforces the limit on its own allocations.
The prover and other processes use additional memory. A custom `--z3`
wrapper must forward the `-memory:MB` argument. If a workflow query runs out
of memory, `--suggest` reports incomplete analysis. If only an optional
`--infer` query runs out of memory, the report keeps the original check
verdict and omits the suggestion.

Results appear while the run goes on. The report keeps its usual order, so a
finished check can wait for a slower one above it. If you press Ctrl+C, the
report still prints the checks that had finished. Coverage runs normally
wait until the end to print checks. If you interrupt the proof phase of
`--coverage --report json`, the report keeps finished checks and sets
`partial` to true. It omits the unfinished `lineCoverage` summary.

### Check Microsoft RulesEngine conditions

`dotnet prove rules-engine rules.json --input model.dll --type Orders.Customer`
checks a [typed JSON decision](business-rules.md#check-microsoft-rulesengine-json).
Use `--name` to select a workflow and `--checks overlaps,gaps,reachability`
to choose all or a subset of the checks. The command accepts `--report text`
or `--report json`, `--z3`, `--solver-memory`, `--timeout` and `--budget`.

### Get suggestions from existing code

`--suggest` and `--infer` both propose contracts. [Discovery and inference](#discovery-and-inference)
explains the difference.

| Option | Effect |
| --- | --- |
| `--workflow file.json` | [Diagram a workflow and check external rules](business-rules.md#diagram-a-workflow-and-check-external-rules) against the compiled transition. Produces Markdown with Mermaid, or a separate workflow report with `--report json`. Run annotation checks separately. |
| `--suggest` | [Discover contracts](topics/discover-contracts.md#discovering-contracts) on supported C# and F# methods, including `NoThrow` and complete `Throws` lists. Existing checks retain their exit status. Incompatible with `--infer` and `--replay`. |
| `--suggest-budget ms` | Allow this many milliseconds of speculative checking per method across all widths and caller checks. The default is 1000. Requires `--suggest`. |
| `--suggest-null-checks` | Include standalone null preconditions for parameters that can be null or lack nullability metadata. Requires `--suggest`. |
| `--suggest-initial state` | Start workflow discovery at a named state, for example `Pending`. Defaults to the named zero enum member, the first declared F# union case or the initializer function `initial` for [record states](topics/state-machines.md#record-states). Use with `--suggest` and optionally `--only Apply`. |
| `--suggest-specs` | Print proposed C# or F# state machine specs for manual review. Requires `--suggest`. |
| `--infer` | Check eligible static methods even without annotations and [suggest verified contracts](topics/discover-contracts.md#inferring-contracts). On proved data-carrying workflows, also check [which fields commands preserve](topics/workflow-identities.md#identity-retries-and-balances). Off by default. |

### Test your specs

These options change the code or a contract in the prover's memory and see
which checks notice. Your source and DLL stay as they are.

| Option | Effect |
| --- | --- |
| `--mutate` | [Check spec strength](topics/spec-strength.md#checking-spec-strength-with-mutations) by changing one operation at a time. Use `--only` to select the implementation. |
| `--mutate-contracts` | [Check caller dependencies](topics/spec-strength.md#which-guarantees-do-callers-need) by withholding one `Ensures` clause at a time. Select a referenced callee with `--only Namespace.Type::Method` or a full signature. Requires compiled contracts. |

### Handle code the prover can't follow

The first two options add an assumption to the run, so read the linked page before
you rely on a result. The third one rejects proofs that depend on an assumption.
For a single method, you can also
[trust a contract](topics/trusted-contracts.md) in your code.

| Option | Effect |
| --- | --- |
| `--opaque Type::Method` | Assume a static helper over string, `bool`, `char`, integer and enum values is pure, total and deterministic in every `Prove`, `ProveFails`, `StateMachine` and `Reachable` spec of this run. That means it has no side effects, always returns normally, and gives equal results for equal inputs. Use a full signature to select an overload. Repeat for multiple helpers. Incompatible with mutation, replay, discovery and inference. See [scope and limitations](reference/fsharp.md#opaque-deterministic-helpers). |
| `--shim Name=model.dll` | Substitute a [proof model](topics/shims.md) for one dependency. Repeat for multiple dependencies. |
| `--trust-file path` | Select a [trust policy](topics/assumptions.md#approve-external-contracts). By default the CLI searches upward from the input assembly directory to the Git root. Use `none` to disable automatic JSON discovery. |
| `--require-trusted` | Fail proofs with unapproved dependencies. Mutually exclusive with `--require-unconditional`, mutation analysis and `--suggest`. |
| `--require-unconditional` | Fail any proof that depends on a [trusted `Assume`](topics/assumptions.md), a [trusted contract](topics/trusted-contracts.md), an opaque helper or a shim. Its status stays `conditional`. Expected failures are unaffected. Incompatible with mutation analysis. |
| `--allow-assumption Type::Method` | With `--require-unconditional`, accept this exact, case-sensitive name of an `AssumeContract` witness. Repeat for additional names. The report still lists each assumption and warns on stderr about unused names. |

### Point to assemblies and Z3

The defaults usually work. [Assembly discovery](#assembly-discovery) describes them.

| Option | Effect |
| --- | --- |
| `--ref a.dll` | Read an additional assembly. Repeat for multiple assemblies. |
| `--no-neighbours` | Skip automatic discovery beside the input DLL and in shared frameworks. |
| `--corelib p.dll` | Use a specific core library, the assembly that defines basic types such as `int` and `string`. |
| `--z3 path` | Choose a Z3 executable. |

## Options in more detail

### Proof coverage and CRAP

Build in Release and keep the matching portable PDB beside the DLL or
embedded in it. Start with a report. Then choose thresholds for CI.

```sh
dotnet prove Specs.dll --coverage
dotnet prove Specs.dll --min-line-coverage 80 --max-crap 30
dotnet prove Specs.dll --coverage-assembly Pricing --report json
```

Each of these options enables coverage. The last command checks specs in
`Specs.dll` and measures `Pricing.dll`. Put the dependency beside the input
DLL or pass `--ref path/to/Pricing.dll`. Use one invocation per target assembly.
`--only` narrows which checks supply evidence. It leaves the measured code
unchanged.

The console shows covered lines, the percentage, the highest method score
and its signature for each F# module or .NET type. The total counts each
file and line pair once. The JSON report adds `lineCoverage.summary` with
`modules[]`, `maxCrap` and `violations[]`, plus [per-file line numbers and
evidence](mcp.md#inspect-line-coverage).

A line counts as covered when **every measured sequence point starting on
it** has unconditional proof evidence at every requested width. A violation
on that line takes precedence. Conditional, bounded and partial results
alone earn no credit, even if `--require-trusted` accepts every assumption.

For example, `lines 0/4 (4 conditional)` means that all four lines rely on
assumptions. The console shows nonzero conditional and bounded counts per
method, per module and in the total. JSON includes `conditional` and `bounded`
on `lineCoverage.summary`, its `modules[]` and each `methods[].metric`.
Each line appears in at most one count. A line needs evidence at every
point and width. If that requires a bound, it counts as bounded. Otherwise,
if it requires an assumption, it counts as conditional. These counts leave
the coverage percentage, CRAP score and thresholds unchanged.

A static ownership or lifetime check can cover an
operation without showing it executes at runtime. A symbolic path may
rely on a contract summary. For a loop proved by induction, coverage includes
the test, the body and the code after the loop on paths the prover can
satisfy. Those paths can start from any state the invariant allows, even if
no execution reaches that state. Use [mutation analysis](#test-your-specs)
to check what changes a spec catches.

A proved `Ensures` can cover a helper expanded while checking the
postcondition. Only paths reachable with the returned value earn coverage.
For example, when a clamping function always returns a nonnegative number,
the negative branch of a range predicate remains uncovered.

A check can also cover a helper it expands, including a predicate passed to
`Seq.exists`. The solver must find an input that reaches the call and an
element that reaches the predicate line before the scan stops. For example,
`Seq.exists isSeven (seq { 7 .. 10 })` stops at 7, so that call cannot
cover the false return in `isSeven`.

An optimized F# build can copy the comparison into the caller or a generated
function and remove the call to `isSeven`. The original helper then has no
evidence from this check. To keep the call visible, open
`System.Runtime.CompilerServices`, add
`[<MethodImpl(MethodImplOptions.NoInlining)>]` to the helper and rebuild.

Coverage tries up to 64 distinct paths per input arrangement. For rune
scans it first looks for a witness with one UTF-16 code unit. The general
query gets 50 ms per remaining path. Unanswered paths that could add
coverage get one retry. The sample and retries share up to 10 seconds,
capped at 5 seconds per path and subject to `--timeout`.

An unanswered query earns no coverage and leaves the method's proof
verdict unchanged. Check `lineCoverage.files[].undecided` in the JSON
report for lines where a coverage query remained unresolved.

The denominator uses visible compiler sequence points. Optimizations can
merge or remove statements. Separately mapped `Requires`, `Ensures` and
`Assume` declarations and the tool's bundled annotation definitions are
excluded. Apply `System.Diagnostics.CodeAnalysis.ExcludeFromCodeCoverage`
to omit an assembly, type, method, constructor, property or event. Use
`[ExcludeFromCodeCoverage]` in C# or `[<ExcludeFromCodeCoverage>]` in F#.
Type exclusions include nested types. Method exclusions follow generated
task bodies, lambdas and local functions used only by excluded code.
**Excluded checks still run** and
can cover their callees or fail the command.

The [CRAP formula](https://github.com/unclebob/crap4java/blob/main/spec.md#crap-formula)
uses the method's proof coverage fraction `p` here. Its score is
`CC + CC² × (1 − p)³`. Cyclomatic complexity (`CC`) starts at one and
counts conditional IL branches, distinct extra switch destinations, and
catch or filter handlers. For recognized async methods, the report groups
the generated body under the source method and omits hidden dispatch,
compiler awaiter tests and the task builder's outer catch. Compiler
optimizations affect this count.
For a method with two decisions and two of five lines covered, the score
is `3 + 9 × 0.6³ = 4.944`. Full coverage would reduce it to 3.

Thresholds use the unrounded scores. Equality passes. A breach sets
`expectationsMet` to false and exits with code 1. With no eligible lines
(for example, a missing PDB), the report shows coverage as unavailable
and any requested threshold fails. Without thresholds the original proof
exit code applies. Coverage adds solver queries within the normal budget.
Run discovery separately.

#### Branches and guarantees

Each distinct successor of a conditional IL jump or switch is one outcome.
For example, exercising only the positive case of `n > 0 ? n + 1 : n - 1`
can cover one line and one of two outcomes. Shared switch destinations count
once. Compiler optimizations may remove a branch. Ownership and lifetime
analysis can follow both possible flows without producing concrete inputs.
Modules without decisions have no branch percentage and skip the branch gate.

Look in `lineCoverage.summary.methods[]` for a method's `metric`, source,
`branches`, individual `outcomes`, uncovered locations in `gaps` and
`guarantees`. Outcome offsets and destinations are IL byte offsets. An outcome with
`line: null` precedes the first visible source location and contributes
to whole-method totals only. It has no location for a changed-line gate.
`checks` lists zero-based references to proof evidence. A guarantee count
shows how many lines were covered by unconditional checks carrying that
property. For example, a caller with `[NoThrow]` can exercise part of a
helper. That evidence applies to the caller's inputs and guarantee. It
does not certify the helper independently for all inputs. A proved
`Contract.Ensures` can count toward the helper's guarantees even when
the caller is excluded from coverage or sits in a separate specs assembly.
Missing categories have no confirmed evidence. Counts for different
guarantees can overlap.

#### Prevent regressions

```sh
dotnet prove Specs.dll --save-baseline coverage.json
dotnet prove Specs.dll --baseline coverage.json --fail-on-regression
```

Keep the baseline under version control. Use the same assembly, native widths
and `--only` selection. Matching uses method signatures, so moving a method
between files preserves its history. The comparison reports lower line or
branch percentages, higher CRAP and new methods with coverage gaps. Removing
a method removes it from the comparison. A renamed method is new.
`--baseline` alone lists regressions without failing. A failed run never
replaces the saved baseline. JSON lists changes in `summary.regressions`.

#### Gate changed code

```sh
dotnet prove Specs.dll --diff main --min-line-coverage 90 --min-branch-coverage 80
```

Run inside the Git worktree after rebuilding the saved files. The comparison
uses the given commit and the current working tree, including staged edits,
unstaged edits and untracked, nonignored source files. For a pull request
use the merge base as the revision when the base branch has advanced.
Only mapped points overlapping added or modified lines are counted for the
thresholds. The CRAP gate uses the whole score of touched methods. Modules
with no applicable changes skip the gate. The command verifies mapped
source checksums before filtering paths to the worktree.
Missing or stale sources, including unresolved `PathMap`
paths, cause an error. New code absent from the build cannot be measured.

The full report and baseline still describe the assembly. Inspect
`summary.changedLines`, `summary.changedBranches` and the `changed` list in
each file for the changed subset.

#### Compare proof and mutation coverage

```sh
dotnet prove Specs.dll --with-mutations --report json
```

This runs ordinary verification and implementation mutation analysis in the
same assembly. Mutations scan all eligible measured implementations, even if
`--only` limits proof selection. The named external assembly option cannot
redirect mutation analysis. The score is the percentage killed out of killed,
surviving and uncovered edits. Equivalent and inconclusive edits are reported
separately. A missing denominator produces no score. Widths contribute
separate trials. The mutation score leaves CRAP unchanged.

`lineCoverage.mutationAnalysis` contains the detailed verdicts, witnesses
and unresolved edits. The combined command requires both verification and
mutation expectations to pass. Use `--coverage` alone to avoid mutation work.
The [MCP target suggestions](mcp.md#prioritize-proof-targets) and
`lineCoverage.targets` identify methods to investigate first.

### Native integer widths

A native integer (`nint`) is 32 bits wide in a 32-bit process and 64 bits wide
in a 64-bit one. A claim can hold at one size and fail at the other. With
`--widths 32,64` each check runs once per size, and each result line names the
size it covers:

```text
ok   separation (nint 32): proved (all finite histories) [2351 ms]
ok   separation (nint 64): proved (all finite histories) [2268 ms]
```

### Discovery and inference

Both options read your code and propose contracts. Neither one edits your
source files.

| | `--suggest` (discovery) | `--infer` (inference) |
| --- | --- | --- |
| Good for | A broad scan of what your code already guarantees. | Trying to find a verified contract for one method. |
| What you get | Suggestions with a label that says how strong the evidence is. | Contracts the prover has verified. |
| Exit code | Existing checks keep their exit status. | A failing method still exits with code 1, even if a suggestion would fix it. |

#### Running discovery

Run `dotnet prove Specs.dll --suggest --widths 32,64` for an advisory scan. For
a method `Divide` that returns `100 / n`, the output includes these lines:

```text
  Proved  [Throws(typeof(global::System.DivideByZeroException))]
  Safety condition  Contract.Requires(n != 0);
```

The first line states a fact about the code today: the only exception it can
throw is a division by zero. The second proposes a restriction on callers, and
you decide whether you want it.

Review [range, result and collection suggestions](topics/discover-contracts.md#discovering-contracts)
with their labels. Two labels need care:

- Treat **Suggested** as unverified.
- Treat **Incomplete** as unknown.

Some things to know when you read the output:

- A successful run can have zero suggestions.
- To see source locations, include the portable PDB (the debug symbols file)
  next to the DLL.
- Use `--only` to limit the methods considered for edits. The caller check still
  scans the assembly.
- Discovery considers methods with fewer calls first and prints findings as it goes.
- `--timeout` limits individual solver queries. `--suggest-budget` bounds the
  speculative work for one method and leaves normal proof checks unchanged.
- A method that runs out of time can still receive copy-only hints: suggestions
  for you to copy and review by hand.

#### Running inference

To try inference on one method, run `dotnet prove Specs.dll --infer --only Divide`.
The CLI prints suggestions under the original result for each native width:

```text
FAIL Divide (nint 64): divides by zero at Examples::Divide IL_0003 when n = 0 (0x0) [523 ms]
       Verified suggestion for Examples::Divide(Int32)Int32
         Contract.Requires(n != 0);
         Contract.Ensures(Contract.Result<int>() == 100 / n);
```

Inference can reveal failures in methods that the default check would skip,
because it also checks eligible methods that have no annotations.

The extra queries, one for each contract it tries, have a short time limit of
150 ms each. If Z3 can't decide a candidate in that time, the candidate is omitted.

### How time limits are applied

You can skip this section unless you are tuning a slow run.

The prover sometimes sends Z3 several questions as one batch. This applies to
batches of fully quantified questions, meaning questions about every value of
something, such as every index of an array. When the timeout is above five
seconds, the prover spends up to five seconds per question in the batch. It
retries each undecided question in isolation with the remaining time. If the
answer is still unknown, the proof remains undecided.

### How answers are reused

You can skip this section unless you are debugging the prover.

- Workers reuse Z3 processes and reset them between scripts. A script is the
  text of one request to Z3.
- Reports keep their original order, whichever worker finishes first.
- Within a worker, identical scripts can reuse a result only when every question
  was answered `unsat`. That answer means no input breaks the claim.
- The CLI keeps this cache in memory. VS Code can also reuse successful queries
  from its private project cache.

To look at the scripts, set the environment variable `PROVE_KEEP=1`. The prover
then runs each script from a separate file and prints its path. This also
disables reuse of answers.

If you use a wrapper around Z3 that is named something other than `z3` or
`z3.exe`, it receives the script as a file.

## Assembly discovery

The prover needs the compiled code of everything your specs call. .NET
compilers write that code as instructions called IL, and the prover reads the
IL from DLLs.

The prover starts with the following assemblies.

- Every assembly beside the specs that contains IL.
- The `System.Private.CoreLib` of the target .NET version. This is the core
  library, which defines types such as `int` and `string`.

When using an installed runtime, even one selected with `--corelib`,
the prover also follows references to
libraries such as `Microsoft.Extensions.Configuration` in the shared
frameworks. It checks the selected runtime directory and matching versions
of `Microsoft.AspNetCore.App` and `Microsoft.WindowsDesktop.App`.
A loaded dependency can be the same version as the reference or newer.
Its name, public key token and culture must match. Assemblies beside the
input and explicit `--ref` files take precedence.
Use `-v` to see the paths. Use `--no-neighbours` to select dependencies
yourself with `--ref`. For `System.*`, the prover loads libraries needed
for ownership parameters and results, including array elements and generic
arguments. It keeps the built-in models for collections and spans.

The core library depends on the target framework and installed runtimes.

| Situation | Core library used |
| --- | --- |
| The target .NET version is installed | The newest installed stable patch, in preference to previews. |
| The build is self-contained | The build's own copy, beside the specs. |
| The requested minor version is missing | The lowest higher minor of the same major. |
| The target is .NET Standard, or no such runtime is installed | The tool's own CoreLib. The tool reports this on stderr. |

Use `--corelib` to override this choice. The prover ignores `rollForward` settings.

## Exit codes

| Code | Meaning |
| --- | --- |
| 0 | All checks met their expectations. |
| 1 | A coverage threshold failed, there was an unexpected failure or skip, or no check matched, for example because `--only` named a spec that doesn't exist. |
| 2 | The command or its setup was not valid. For example, `--only` was blank or given twice, or Z3 was not found. |

"Expectations" matters for specs marked `[ProveFails]`. Such a spec is meant to
fail, so finding a counterexample meets its expectation. See
[expected failures](specs.md#test-an-expected-failure) for how `[ProveFails]` changes the expected outcome.

### Requiring a proof in CI

Exit code 0 alone doesn't tell you that a particular claim was proved. For CI
that requires a proof, run without `--suggest` and look in the
[JSON report](reference/reports.md#json-reports) for all three:

- the intended signature
- each required width
- status `proved`

Add `--require-unconditional` to fail the run on a
[`conditional` proof](topics/assumptions.md).

If CI permits [approved dependencies](topics/assumptions.md#approve-external-contracts),
use `--require-trusted` instead. For a conditional result, verify the
signature and width, check `expectationMet` and review each
`assumptions[].accepted` flag. Approval leaves the JSON status unchanged.

You can also select a spec with the environment variable `PROVE_ONLY`, which
requires a nonblank name when used. The command-line `--only` name overrides it.
See the [worked examples](self-verification.md#when-can-a-run-with-no-checks-succeed).
