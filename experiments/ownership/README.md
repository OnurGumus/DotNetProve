# Ownership inference in C# and F#

The prover follows a reference through helpers and branches without a new
ownership annotation. A stable F# `let` preserves a binding. Its target can
still be shared or mutable. The [reference examples](../../docs/reference/objects.md#combining-reference-and-scalar-writes)
show which writes affect the original child, a replacement or both.

## What changed in the proof results?

Both provers read the same Release assemblies at 64 bits. Each row counts
method signatures checked by both builds, including dependencies. The
fixtures deliberately exercise the new support. These results describe
test coverage, not an expected improvement on arbitrary applications.

| Fixture | Shared checks | Proved at `1c91d3b` | Proved on the spike | Expected counterexamples on the spike | Expected skips on the spike |
| --- | ---: | ---: | ---: | ---: | ---: |
| C# | 131 | 49 | 88 | 43 | 0 |
| F# | 281 | 48 | 187 | 81 | 13 |
| Total | 412 | 97 | 275 | 124 | 13 |

All 97 previous proofs survived. We repeated the comparison after integrating
the exception contracts from `fc9bc31`. At both 32 and 64 bits, the
integrated prover and that baseline reproduced the counts in the table.
The spike also reached and proved six additional F# constructors.
The 13 expected skips cover unsupported list
operations, predicates or element types and a loop that changes a reference.
A skip leaves the claim open.

The last change, handling reference replacement and scalar updates together,
added proofs for `mixedTargets`, `MixedPublishedFrame` and `MixedParent`.
It also made `MixedForwardedWrite` fail on its false assertion as intended.

## Controls

The C# control is `WordOperations.Compare` from the prover itself and six
dependencies. The F# control is the [FCQRS document model](../fcqrs/README.md)
from `abf07a6`, with 30 workflow rules and a constructor. The extraction
explored 15 states and 13 commands. The rules apply to the extracted model.
Removing the slug check broke eight rules and persisting duplicate completion
events broke one at each width. Both faulty histories were replayed on
the sample.

The timings below compare the original spike with `1c91d3b`, before
the exception contracts landed. Both builds returned identical verdicts
on each control. Each timing is
the median of three fresh processes per build at 64 bits, alternating
the order with one proof worker. A separate run counted SMT queries.
Peak memory covers the prover process alone. Three samples are too few
to draw conclusions about small timing differences.

| Control | Build | Proved | SMT queries | Median time | Median peak memory |
| --- | --- | ---: | ---: | ---: | ---: |
| C# comparison | Base | 7 | 115 | 3.38 s | 123.2 MiB |
| C# comparison | Spike | 7 | 115 | 3.36 s | 125.2 MiB |
| F# document model | Base | 31 | 7435 | 17.48 s | 134.2 MiB |
| F# document model | Spike | 31 | 3879 | 11.75 s | 134.9 MiB |

## Reproduce

Use the same .NET SDK and Z3 for both builds. This run used .NET SDK
11.0.100 and the bundled macOS arm64 Z3. Set `Z3` to the executable and
`BASE` to the Release DotNetProve.dll built from `1c91d3b` with its dependencies.
Run from the spike checkout.

```sh
dotnet build src/DotNetProve -c Release
dotnet build tests/immutability -c Release
dotnet build tests/immutability-fsharp -c Release -p:CopyLocalLockFileAssemblies=true
dotnet build tests/fsharp -c Release
python3 scripts/benchmark-immutability.py "$BASE" --runs 3
```

The benchmark's `met` count includes expected counterexamples and skips.
For the integration comparison, build the baseline from `fc9bc31` and run
both tools with `--report json --widths 32,64` on the two ownership
assemblies. Join the reports within each project by `width` and
`signature`, then count entries with `status` equal to `proved` at each
width.

For the controls, build the [FCQRS sample](../fcqrs/README.md#reproduce-the-experiment).
Save the original model with the 29 inferred rules and one handwritten
rule. Use a separate build directory for the prover's own contracts.

```sh
work=$(mktemp -d)
dotnet build src/DotNetProve -c Release -p:SelfProof=true --artifacts-path "$work/build" -o "$work/self"
export SELF="$work/self/DotNetProve.dll" MODEL="$work/Specs.dll"
python3 experiments/fcqrs/run.py ../FCQRS --save-model "$MODEL"
python3 scripts/benchmark-immutability.py "$BASE" --assembly "$SELF" --only Compare --runs 3
python3 scripts/benchmark-immutability.py "$BASE" --assembly "$MODEL" --runs 3
```
