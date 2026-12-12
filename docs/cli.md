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

To build the packages locally, you'll need Bash, Python 3 with pip, curl and unzip.

```sh
scripts/fetch-z3.sh                     # z3 for every platform, into z3/<rid>/
dotnet pack src/DotNetProve -c Release -o packages
dotnet tool install -g --add-source packages DotNetProve
```

Once the first release is on NuGet, you can install it with `dotnet tool install -g DotNetProve`.
After installation, run `dotnet prove path/to/bin/Release/net10.0/MySpecs.dll`.

Packages for macOS, Linux and Windows on x64 and Arm64 include Z3 from the `z3-solver`
wheels on PyPI. Linux needs glibc 2.27 (x64) or 2.38 (Arm64). Windows packages include the
Visual C++ runtime DLLs for `z3.exe`. The MIT license for Z3 is in `z3/z3-LICENSE.txt`.
On other platforms the tool looks for `z3` on PATH.

## Options

```text
dotnet prove <specs.dll> [--ref a.dll] [--corelib p.dll] [--no-neighbours] [-v] [--z3 path]
                         [--only name] [--widths 32,64] [--timeout s] [--replay] [--report msbuild]
```

| Option | Effect |
| --- | --- |
| `--only name` | Check one method and the contracts it relies on. |
| `--widths 32,64` | Check both native integer sizes. The default is the host process width. |
| `--timeout s` | Set the time limit per Z3 query in seconds. The default is 300. |
| `--ref a.dll` | Read an additional assembly. Repeat for multiple assemblies. |
| `--corelib p.dll` | Use a specific core library. |
| `--no-neighbours` | Skip automatic discovery of assemblies beside the input DLL. |
| `-v` | List the assemblies read. |
| `--z3 path` | Choose a Z3 executable. |
| `--replay` | Run supported counterexamples in .NET. |
| `--report msbuild` | Emit source diagnostics for editors and builds. |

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
