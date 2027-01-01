# Proving parts of DotNetProve

DotNetProve checks parts of its own code. This page is for contributors and for
readers who want to know how far to trust the tool. You don't need it to use
DotNetProve, and it assumes that you know the terms in the
[glossary](concepts/index.md#words-used-in-these-docs).

Run the prover on its own production helpers with Z3 on your path.

```sh
tests/run.sh --self
```

The normal tool checks a separate Release build with `SelfProof=true`.
That build enables contracts and loop annotations on the
[C# helpers](../src/DotNetProve/SelfProof.props) and contracts on the
[F# policies](../src/DotNetProve.Core/DotNetProve.Core.fsproj). The C# tool
references the F# library. The library has no dependency on the tool.

| Checks in the [expected report](../tests/self.expected) | Count |
| --- | ---: |
| Production methods | 539 |
| Reference functions | 5 |
| Caller checks | 228 |

Of the 539 production methods in this report, 535 are in the F# library.
The four C# methods in [the type parser](../src/DotNetProve/TypeNames.cs)
are `GenericArgsAt`, `ArgumentEnd`, `SplitArgs` and `OpenName`. They use
loop invariants or call a parser that does. Body mutation currently rejects
[loop targets](../src/DotNetProve/Mutations.cs).

The count covers only methods checked by the self-proof build. For
example, [the exporter tests](../tests/export.sh) exercise source and
project edits in temporary Git repositories.

**What counts as a pass?** The [coverage check](../tests/self-coverage.py)
requires one proved result per signature at each width, 32 and 64 bits.
Each caller must use its intended callees. Each dependency must prove
at the same width. Skipped, bounded, missing and duplicate results fail
coverage. The [runtime tests](../tests/self/Program.cs) compile the same
helpers with contract calls erased. The suite checks the
[operand sizes](../src/DotNetProve.Core/DecodeRules.fs),
[integer conversion widths](../src/DotNetProve.Core/IntegerConversions.fs)
and three [constant folding references](../src/DotNetProve.Core/ConstantBits.fs)
directly in the F# assembly. The mutation build also compares both opcode
tables with their implementations and checks the switch marker separately.

**How far does this reach?** Each guarantee depends on its preconditions,
the IL interpreter, the models and Z3. These checks cannot establish the
soundness of the whole prover or compliance by every caller.

### Find a proof by topic

- **Calls and instructions** · [General proofs](../tests/self/CallerProofs.cs), [constant folding](../tests/self/FoldingProofs.cs), [instruction effects](../tests/self/InstructionProofs.cs), [control flow](../tests/self/ControlFlowProofs.cs)
- **Data** · [Collections](../tests/self/TableProofs.cs), [byte ranges and initializers](../tests/self/RangeProofs.cs), [state machines](../tests/self/HistoryProofs.cs)
- **Ownership** · [Origin bits, transfers, field moves, branch joins, mutable loans, shared projections, collection facts, item removal and return sources](../src/DotNetProve.Core/OwnershipRules.fs)
- **Execution** · [Evidence](../tests/self/PolicyProofs.cs), [worker scheduling](../tests/self/WorkerProofs.cs), [solver queries](../tests/self/QueryProofs.cs)

## How far do contracts reach?

A proof must establish the preconditions of the calls it reaches. It can
then use the callee's postconditions. For example,
[`Capacity`](../src/DotNetProve.Core/TableRules.fs) must establish a nonnegative
width for `EntryBits`. Its postcondition uses `QueryRules.wordMask` only
for widths from 1 through 30. The report names both dependencies.
A separate proof checks how `CountLimit` interprets the result.
The next caller, `ConstrainTableCounts` in
[Collections.cs](../src/DotNetProve/Collections.cs), builds symbolic
constraints in the full engine. Integration tests exercise that step.

The [call chain test](../tests/usage/callers/CallChain.cs) starts with
`--only Root`. The prover follows `Root` to `Bridge` and then through the
unannotated `Inline` wrapper to `Leaf`. At 32 bits, `Leaf(0)` breaks its
postcondition and both callers report `dependency_unproved`. At 64 bits,
all three methods prove. The wrapper has no separate verdict. Passing
`-1` through it breaks the precondition at the call inside `Inline`
at both widths. The test checks both width orders and every dependency.

### Can a caller use a proof from another width?

In [WidthEvidence.cs](../tests/usage/callers/WidthEvidence.cs), `Limited`
promises to return zero for every nonnegative length. On the two narrower
targets it returns one at length three. At 32 bits, `Prove.UpTo(length, 2)`
excludes that counterexample. What can the prover infer for `Forward`,
which returns `Limited(length)` without restricting the length to two?

```sh
dotnet build tests/usage/callers -c Release -o out/callers
dotnet run -c Release --project src/DotNetProve -- out/callers/Callers.dll \
    --only Forward --infer --widths 16,32,64 --report json
```

The command exits with status 1 because two caller proofs remain open.

| Native width | `Limited` | `Forward` | Suggested postcondition for `Forward` |
| --- | --- | --- | --- |
| 16 | Refuted | `dependency_unproved` | None |
| 32 | Bounded to length two | `dependency_unproved` | None |
| 64 | Proved | Proved | `Contract.Result<int>() == 0` |

[`DependencyEvidence`](../tests/self/CallerProofs.cs) checks the two decisions
together. [`VerifiedAt`](../src/DotNetProve.Core/OutcomePolicy.fs) accepts only an
exact proof at the requested width. [`BlocksCaller`](../src/DotNetProve.Core/ProofRules.fs)
propagates a missing proof for a contract or object check at that width.
A result at another width can do neither.

The [CLI tests](../tests/usage/compare.py) also check mutual recursion.
`Left` and `Right` decrease their argument only at 64 bits. Both narrow
targets must report the failed decrease, regardless of which width runs
first. In a temporary build that ignored the width, the recursive pass
overwrote results for other targets and inference offered the 64-bit
postcondition at all three widths.

### What if a recursive proof changes its dependencies?

Imagine that `Left` passes the first check using only the contract of
`Right`. On the second pass it also needs a contract from `Helper`. The
first pass never established that dependency. Even if the second pass
returns `proved`, the [driver](../src/DotNetProve/Program.cs) must mark
`Left` as skipped. Now `Right` depends on an unproved method.

[`RecursiveEvidence`](../tests/self/CallerProofs.cs) checks this decision
for changes in either the contracts or the object checks. If the second
pass already found a failure, the original diagnostic should survive.
To see why a separate caller matters, imagine removing the contract-set
comparison from both `ChangedDependencies` and its specification. They
still agree. The caller fails on `result = "proved"`, `sameContracts = false`
and `sameBoundaries = true`.

## Which postconditions support a caller proof?

The self-check also tries [contract mutations](topics/spec-strength.md#which-guarantees-do-callers-need).
For example, `StorageLayout.ReferenceBytes` calls `StorageLimits.StorageBytes`
with `reference = true`. Its proof needs the guarantee that the returned
byte count times eight equals the native width. Withhold that clause and
the caller can no longer prove that a 64-bit reference occupies eight bytes.
The implementation still returns eight. The caller has lost the information
it needs to establish that fact.

To reproduce this check from the repository root, build the annotated
assembly separately from the CLI.

```sh
dotnet build src/DotNetProve -c Release -p:SelfProof=true --artifacts-path out/self-build -o out/self
dotnet run -c Release --project src/DotNetProve -- out/self/DotNetProve.Core.dll \
    --mutate-contracts --only DotNetProve.Core.StorageLimits::StorageBytes --widths 32,64
```

Expect `required` at each width. The qualified name selects a callee in
the F# library. Omit the `--only` filter to examine supported clauses in
the input assembly. Many helpers have callers only in
the full engine, outside the smaller self-proof assembly. These clauses
can appear as `uncovered`. A failure that depends on a hypothetical
loop state stays `inconclusive` unless the analysis can also reach the
failed check from the [loop entry](#why-check-two-iterations).

### What if the code and its contract agree on the same mistake?

Consider [`ReachableFailure`](../tests/vacuity/Specs.cs). The method always
returns `true`, but an allowed input reaches a failing assertion.

```csharp
[Prove]
static bool ReachableFailure(int n)
{
    Prove.Assume(n >= 0);
    if (n == 1) Contract.Assert(false);
    return true;
}
```

Try both checks after building the annotated assembly above.

```sh
dotnet build tests/vacuity -c Release -o out/vacuity
dotnet run -c Release --project src/DotNetProve -- out/vacuity/Specs.dll \
    --only ReachableFailure --widths 16,32,64
dotnet run -c Release --project src/DotNetProve -- out/self/DotNetProve.dll \
    --mutate-contracts --only DotNetProve.Core.ProofRules::Obligation --widths 32,64
```

`ReachableFailure` exits with status 1 and shows `n = 1` at all three widths.
With `--mutate-contracts`, DotNetProve withholds each guarantee of
`DotNetProve.Core.ProofRules::Obligation` separately. All three are `required`
by [`PendingObligation`](../tests/self/PolicyProofs.cs) and exits with status 0.
That caller asks what happens to the same assertion in two contexts.
A speculative pass must flag doubt about an unresolved assertion. The
ordinary pass must record it for the solver. Both passes may drop an
assertion already known to hold or on an unreachable path.

We also changed each helper **and** its contract together in separate
temporary builds. Each helper passed its own proof. The independent
caller failed at 16, 32 and 64 bits in every case.

| Deliberate change | Caller that caught it | Effect on the modified prover |
| --- | --- | --- |
| Discard checks in the ordinary pass | `PendingObligation` | Proved `ReachableFailure` despite the assertion at `n = 1`. |
| Drop `NoAlloc` on an inline call | `InlineChecks` | Proved [`Allocating`](../tests/diagnostics/Failures.cs) even though `MakeBuffer` creates an array when `n = 7`. |
| Treat contradictory preconditions as a warning | `CoverageSeverity` | Proved `Impossible` even though no integer is both above 100 and below 50. |
| Require a possible rejection to report redundancy | `RedundantGuard` | Lost warning `PROVE005` for `n != 0` after `n > 10`. |
| Convert unsigned integers through `double` in every case | `UnsignedPrecision` | Incorrectly refuted [`UnsignedSingleRounding`](../tests/conversions/IntegerCasts.cs). |

The rounding example uses `x = 2⁶³ + 2³⁹ + 1`. Near 2⁶³, adjacent
`float` values are 2⁴⁰ apart. The extra one puts `x` just above the
midpoint, so `(float)x` rounds up. Converting to `double` first loses
that one. The remaining tie rounds to the even neighbor below. The
compiled C# test checks that `(float)x > (float)(double)x`.

The [runtime checks](../tests/self/CallerTests.cs) also enumerate all 256
pairs of input sets and guards over four values. A guard is redundant
only when it leaves a nonempty input set unchanged. An empty set would
make every guard look redundant, and an unknown solver answer leaves
the question open.

### Can three preserved guarantees still protect a proof?

Consider the [seven-byte initializer](../tests/conversions/ConstantArrays.cs)
`new byte[] { 1, 2, 3, 4, 5, 6, 7 }`. The [prover](../src/DotNetProve/ArrayInitializers.cs)
represents the data as a tree of choices. For index 6 the correct lookup
follows the right branch at every step.

| Current indices | First index on the right | Indices still in play |
| --- | ---: | --- |
| 0 through 6 | 3 | 3 through 6 |
| 3 through 6 | 5 | 5 and 6 |
| 5 and 6 | 6 | 6 |

[`InitializerLookup`](../tests/self/RangeProofs.cs) proves one step for
every valid index in every range of at least two bytes whose exclusive
end fits in an `Int32`. Both children together cover the original range.
The chosen child contains the requested byte and is strictly smaller.
The [runtime checks](../tests/self/MemoryChecks.cs) follow the entire path
for every index at lengths 1 through 256 and sample ranges ending at
`int.MaxValue`.

Use the annotated build above to try the mutation check.

```sh
dotnet run -c Release --project src/DotNetProve -- out/self/DotNetProve.dll \
    --mutate-contracts --only DotNetProve.Core.ByteRanges::Middle --widths 32,64
```

All three guarantees are `preserved` at each width. Why? The exact
midpoint gives the split directly. The right child's length and the
original end also determine that split. Either route puts the midpoint
strictly inside the range. The command removes **one clause at a time**.

#### Try a faulty implementation

In a temporary build we moved the split one byte left for even lengths
above two and weakened the contract to allow that change. The helper
passed, but the caller failed. For indices 3 through 6 the right child
now starts at 4 and still has length two. Index 6 falls outside it.
The lookup returns the byte at index 5, so the faulty prover accepts
`bytes[6] == bytes[5]`.

Try the positive and negative examples with the normal prover.

```sh
dotnet build tests/conversions -c Release -o out/conversions
dotnet run -c Release --project src/DotNetProve -- out/conversions/Specs.dll \
    --only OddInitializer --widths 16,32,64
dotnet run -c Release --project src/DotNetProve -- out/conversions/Specs.dll \
    --only RepeatedLastByte --replay
```

`OddInitializer` proves that every byte equals its index plus one.
`RepeatedLastByte` expects a counterexample. Replay runs the compiled
example and confirms that comparing 7 with 6 returns false.

The same distinction matters for [string slices](../tests/csharp/Strings.cs).
Taking two characters at offset one gives `"as"` from `"east"` and
`"es"` from `"west"`. A shortcut that checks only offset and length
would incorrectly report equality. `TextSlice` checks the backing region
as well as both ends of the byte range.

### How can four GiB look like zero?

[`FourGiBArray`](../tests/array-limits/ArrayLimits.cs) asks for 2³⁰
elements of four bytes each. The count fits in an `Int32`. The payload
needs 2³² bytes, which would wrap to zero in a 32-bit unsigned product.
The [memory check](../src/DotNetProve/Program.cs) compares the full
byte count with the space available on the target.

```sh
dotnet build tests/array-limits -c Release -o out/array-limits
dotnet run -c Release --project src/DotNetProve -- out/array-limits/Specs.dll \
    --ref out/array-limits/ArrayTypes.dll --only FourGiBArray --widths 32,64
```

Expect exit status 1. The 32-bit check rejects the allocation, while the
64-bit check proves it fits the address space. This symbolic check says
nothing about available RAM.

In a temporary build we truncated the product in both
[`KnownBytes`](../src/DotNetProve.Core/ByteRanges.fs) and its contract.
The helper still proved, and the faulty tool accepted the 32-bit
allocation. [`ScaledRegion`](../tests/self/RangeProofs.cs) caught the
error by comparing the shortcut with the full 64-bit product used by
the expression evaluator.

### Which bound applies across cases?

Suppose two arguments can refer to the same object. The proof handles
that case up to length eight and the distinct-object case up to length
three. The overall result must say three in either order. Try the command
above with `--only DotNetProve.Core.OutcomePolicy::Bound`.

* The exact merge rule is `required`. An upper limit alone would allow
  zero, even though both cases cover length three.
* The separate upper-limit guarantee is `preserved`. With the exact rule
  available, `CaseBounds` can derive both limits.

### Could an impossible guard look safe?

Consider a proposed precondition `items.Length > 2147483647`. No array
with an `Int32` length satisfies it. Every attempt to find a failing input
under that guard would come back empty. [Inference](../src/DotNetProve/Inference.cs)
uses two checks to avoid this trap.

1. `LengthGuard` checks that each accepted cutoff leaves room for a
   larger length. For example, 2,147,483,646 leaves exactly one.
2. `MinimizedGuard` checks that after redundant conditions are removed,
   the solver still finds a legal execution (`sat`) and rules out a
   violation (`unsat`). Either answer being `unknown` rules out the guard.

The next solver answers belong to candidate postconditions. For three
candidates the answers occupy slots 2, 3 and 4. `CandidateAnswers` checks
that the indices stay in bounds and distinct candidates never share an
answer. Try `--only DotNetProve.Core.SuggestionRules::PostIndex` in the mutation command.

Why does one slot matter? [`DenyAll`](../tests/discovery/Examples.cs)
always returns `false`. In a temporary build we changed the offset from
two to one in both `PostIndex` and its contract. The first candidate,
`Result == true`, picked up the `unsat` answer from the domain check.
The tool suggested that `DenyAll` always returns `true`. The caller proof
caught the indexing mistake at 16, 32 and 64 bits. The [discovery
tests](../tests/discovery.py) check the actual suggestion in C# and F#.

An input name can also change what a suggestion means. For example, if
an F# function takes an integer named `isNull`, the hint `isNull items`
would call that integer as a function. Both [inference](../src/DotNetProve/Inference.cs)
and [fallback hints](../src/DotNetProve/SafetyHints.cs) now check for names
that shadow identifiers in generated contracts. For F# identifiers such as
`mod` or `__LINE__`, the renderer restores the double backticks that the
compiler removed. The [round-trip test](../tests/inference-roundtrip.py)
compiles the inferred clauses and proves them at both widths.

### What can a preserved guarantee tell us?

Suppose we drop the guarantee that [`GrowthLimit`](../src/DotNetProve.Core/StorageLimits.fs)
returns a count that fits in the available space. Its caller `GrowthCount`
used to check only that the two buffers fit at that count and would exceed
the limit at the next count. Both checks use unsigned addition, which can wrap.
For a stride of 8 and a maximum of 2,147,483,591, a deliberately faulty
implementation returned 18,446,744,072,098,938,933 and passed both checks.
There are only 536,870,908 slots. Bounding the count directly catches the
fault and makes the caller depend on the omitted guarantee.

A similar gap arose in [`ArrayLimit`](../src/DotNetProve.Core/StorageLayout.fs).
Checking division against the local payload still passes if that payload
is incorrectly set to zero. The proof now checks the payload against the
address width and header size before using it. For a normal 32-bit CLR
array, that leaves `uint.MaxValue - 12` bytes.

The [caller checks](../tests/self/CallerProofs.cs) also ask what values
consumers can expect. For example, `KnownReachability` requires every solver
answer to produce `Possible`, `Impossible` or `Unknown`. Try the command above
with `--only DotNetProve.Core.SolverProtocol::Coverage`. Without the fallback
guarantee, an unrecognized answer could produce an unnamed enum value
under the weakened contract. The other checks cover atomic operation names, witness kinds,
argument boundaries and [byte extraction](#which-bits-does-a-store-write).

### Can one input arrangement settle the question?

[`SameArray`](../tests/vacuity/Specs.cs) takes two non-null arrays and
assumes `a == b`. The prover considers two arrangements. The arguments can
refer to the same array or to distinct arrays. Only the first arrangement
admits a call, but that one witness is enough to rule out contradictory
preconditions.

| Same array | Distinct arrays | Can the method body run? |
| --- | --- | --- |
| `sat` | `unsat` | Yes |
| `sat` | `unknown` | Yes |
| `unknown` | `unsat` | Unresolved (`PROVE007`) |
| `unsat` | `unsat` | No (`PROVE004`) |

The [solver test](../tests/solver.sh) replaces one kind of coverage
answer at a time with `unknown`. It repeats the check with the opposite
assumption, `a != b`, so the witness comes from the other arrangement.
In a separate temporary build we changed [`InputCases.Union`](../src/DotNetProve.Core/InputCases.fs)
and its contract to require a witness in **every** arrangement. The helper
passed its contract. The faulty tool rejected `SameArray` as contradictory.

Two [caller proofs](../tests/self/PolicyProofs.cs) catch that mistake.
`AliasGuard` permits a redundancy warning only if some input passes the
guard and no arrangement can reject an input. `AliasCoverage` also passes
the combined result to the next call. That call requires a valid enum
value. Without the guarantee that the result equals one of the operands,
the weakened contract could return an unnamed value when reachability
is unresolved.

```sh
dotnet run -c Release --project src/DotNetProve -- out/self/DotNetProve.dll \
    --mutate-contracts --only DotNetProve.Core.InputCases::Union --widths 32,64
```

Using the [annotated build](#which-postconditions-support-a-caller-proof),
look at the third guarantee. It is `required` for `AliasCoverage` and
`preserved` for `AliasGuard`. The overall result is `required`.

### Can a count limit hide a counterexample?

Consider the claim that a string map can never have exactly two entries.
The F# value `Map.ofList [("a", 1); ("b", 2)]` disproves it. For string keys,
[`Capacity`](../src/DotNetProve.Core/TableRules.fs) returns zero to signal that
the key space adds no upper bound. In a deliberately faulty build,
interpreting zero as the maximum count excluded that map and the prover
accepted the false claim.

`CountLimit` translates the signal to `Int32.MaxValue`. It also handles
scalar keys of 31 bits or more this way. For Boolean keys it returns two,
and for byte keys it returns 256. Try the annotated build from above.

```sh
dotnet run -c Release --project src/DotNetProve -- out/self/DotNetProve.Core.dll \
    --mutate-contracts --only DotNetProve.Core.TableRules::Capacity --widths 16,32,64
```

At each width, the exact capacity is `required` for the caller proof.
The separate guarantee that the result fits in an `Int32` is `preserved`
because the exact formula already implies it.

The [C# checks](../tests/csharp/Collections.cs) exercise missing keys.
If two distinct bytes are absent, at most 254 remain. Looking up the same
absent byte twice still allows 255. The [F# checks](../tests/fsharp/Collections.fs)
also cover a set of 32-bit integers. Excluding two keys still leaves enough
values to reach `Int32.MaxValue`. That test checks the symbolic boundary
without allocating a set of that size.

### Can a dictionary shrink when you insert a key?

Suppose a dictionary contains one entry, `7 → 10`. These calls start
from separate copies of that dictionary.

| Call | Result | New count | Value at key 7 | Writes to the dictionary? |
| --- | --- | ---: | ---: | --- |
| `d[8] = 20` | Setter returns void | 2 | 10 | Yes |
| `d[7] = 20` | Setter returns void | 1 | 20 | Yes |
| `d.TryAdd(7, 20)` | `false` | 1 | 10 | No |
| `d.Remove(8, out var value)` | `false`, `value` is 0 | 1 | 10 | No |

The [C# checks](../tests/csharp/Collections.cs) compare the resulting
count with a prediction made in `long`. Using `int` on both sides could
hide an overflow because both calculations could wrap together.

```csharp
[Prove]
static bool DictionaryCount([DefaultComparer] Dictionary<int, int> d, int k, int value)
{
    Prove.Assume(d != null);
    long before = d.Count;
    bool present = d.ContainsKey(k);
    d[k] = value;
    return d.Count == before + (present ? 0 : 1) && d[k] == value;
}
```

The original model admitted a missing key at `Count == int.MaxValue`
and let the next count wrap to `int.MinValue`. That produced a spurious
counterexample. The [write handler](../src/DotNetProve/Collections.cs)
now requires the **result** of each successful mutable update to fit in a
nonnegative `Int32`. Checking the input count instead would exclude a
replacement that needs no extra entry. The model checks logical counts
and contents. It does not establish that the runtime can allocate a
dictionary this large.

```sh
dotnet build tests/csharp -c Release -o out/csharp
dotnet run -c Release --project src/DotNetProve -- out/csharp/Specs.dll \
    --only DictionaryCount --widths 16,32,64
dotnet run -c Release --project src/DotNetProve -- out/csharp/Specs.dll \
    --only ReplacementNeedsSpace --widths 16,32,64
```

`DictionaryCount` proves at all three widths. `ReplacementNeedsSpace` expects a
counterexample at the symbolic count limit. Both commands exit successfully.

### When does an unchanged count hide a write?

The second and third rows above leave the same count. Only the setter
changes what another reference to the dictionary will read.
[`TableWrite`](../tests/self/TableProofs.cs) checks which updates push
a Boolean onto the evaluation stack and when the interpreter must check
write permissions. In a temporary build we made the setter report changes
like `TryAdd` and changed its helper contract to match. The helper passed,
but the caller failed. The faulty prover accepted `OverwriteOutsideFrame`
even though the method may write only to an array.

The [F# example](../tests/fsharp/Collections.fs) illustrates a separate
question. Removing an existing key from an immutable map can allocate
a new path through its tree. The `NoAlloc` check flags that call.
Removing a key and returning its old integer value through a C# dictionary
out parameter passes the same allocation check.

### Where do uncovered helpers run?

Run the [caller map](../scripts/map-self-callers.sh) with Z3 on PATH.
Pass a type-qualified name to check one helper. For an F# helper include
its namespace. Without a name the script scans both self-proof assemblies,
which can take several minutes.

```sh
scripts/map-self-callers.sh DotNetProve.Core.StorageLayout::SameSpan
scripts/map-self-callers.sh DotNetProve.Core.MachineRules::Spec
scripts/map-self-callers.sh > callers.csv
```

The [scan](../scripts/scan-self-contracts.py) checks the C# and F# assemblies
separately. For each F# guarantee it also checks callers in the C# assembly.
A clause is uncovered only when neither assembly has a checked caller. An
inconclusive result in either assembly keeps the clause unresolved.

The full scan and follow-up checks of changed methods cover 774
postconditions at each of 32 and 64 bits. Withholding a single clause
breaks a caller proof in 688 cases. In the other 86 cases the callers
still prove. Every clause has a checked caller and every result is
conclusive, so the CSV contains just its header.
The underlying `--mutate-contracts` command still exits with code 1 because
some guarantees are [preserved](#can-three-preserved-guarantees-still-protect-a-proof).
Two clauses can each be dispensable as long as the other remains.

#### Read the caller report

Each CSV row identifies an uncovered postcondition and the widths at which
it was uncovered. The [reader](../tests/self/ProductionCallers.cs) looks up
the helper in the normal Release builds. It follows direct calls through
metadata references from the CLI into the F# library and lists the methods that
reference it, their IL offsets and source locations when symbols are available.
It requires a unique type and method name in Release and stops on ambiguous
overloads. A `Call` names a call site. A `Ldftn` loads a method reference,
which may be invoked later. Neither establishes that execution reaches the
site or that the caller needs that particular clause.

The report puts storage, arithmetic, solver and collection helpers first,
ranking them by distinct referencing methods and then by IL sites. Use this
as a starting point for review. One call that determines whether a proof
succeeds can matter more than many calls that format a diagnostic.

For example, [`CheckInputGrowth`](../src/DotNetProve/LiveStorage.cs) calls
[`InputGrowthLimit`](../src/DotNetProve.Core/StorageLayout.fs) when a list might
need a larger backing array. The full engine builds a symbolic comparison,
so the helper's four guarantees originally appeared as uncovered.
[`ReferenceGrowth`](../tests/self/CallerProofs.cs) now checks that comparison
for lists of strings. On the 32-bit CLR, the old and replacement arrays
must fit together. The proof counts two 12-byte headers and four bytes per
slot in both buffers. Withhold any of the four guarantees and the proof
fails. The [mapping test](../tests/run.sh) also builds the helpers with
contracts alone to check that the map still finds the production call.

## Testing both callers and the prover

The current snapshot names callee contracts in 257 of the 539 production
proofs. For example, [`SuccessorCandidates`](../src/DotNetProve.Core/WorkerRules.fs)
must show that the selected worker is runnable and awake before calling
`SleepCandidates`. [`LocalOperandSize`](../src/DotNetProve.Core/DecodeRules.fs)
must exclude a switch before asking for a fixed operand size.

Two callers exposed a gap in the storage contracts.
[`ReferenceBytes`](../src/DotNetProve.Core/StorageLayout.fs) and
[`Size`](../src/DotNetProve.Core/ScalarLayout.fs) need an exact byte count.
With 32-bit multiplication, both 4 and 536,870,916 satisfy
`bytes * 8 == 32` after wrapping. Both implementations returned the right
size, but their postconditions allowed either answer. Using `8L` in
[`StorageLimits`](../src/DotNetProve.Core/StorageLimits.fs) and
[`PrimitiveRules`](../src/DotNetProve.Core/PrimitiveRules.fs) proved both callers.
Restoring only the old postconditions refuted both callers at both widths.

The [ownership caller checks](../tests/self/OwnershipProofs.cs) exercise
31 postconditions across 16 helpers. For example, ending mutable loans and
then using the owner must invalidate the same views as relocating storage.
The three precise effects of `AfterOwnerUse` already imply its first
guarantee that no flag is cleared. Removing that one clause preserves the
proof. Removing any of the other three breaks it.

### Checks in the production build

`tests/run.sh --usage` also evaluates explicit `Requires` expressions in the
running CLI, including calls from methods outside the self-proof assembly.
The C# tool and F# library share a test-only [recorder](../tests/usage/CallerChecks.cs).
It records the file and line of each precondition reached once per process
and saves a stack trace on failure. The [invoice test](../tests/usage/invoice/Invoice.cs)
forces a retry outside the solver's small decimal sample, then reopens the
cache. The [solver tests](../tests/solver.sh) force an isolated retry with
the remaining time budget. The self-checked helpers have 316 explicit
preconditions, including 315 in the F# library. The suite reports the
number of distinct sites reached and fails on a violation. Each site identifies a file
and line, and several callers can reach it. This checks the executed inputs
only. It cannot establish that every call satisfies the contract.

The [runtime comparisons](../tests/self/CompositionChecks.cs) cover all pairs
of signed bytes, all worker and sleep masks for four workers, shift boundaries
and switch offsets. The [end-to-end check](../tests/usage/compare.py) runs
44 closed C# claims on .NET and compares each result with the 32-bit and
64-bit proofs. It caught a skipped pointer round-trip when `conv.u` discarded
the symbolic location of a stack slot. The interpreter now keeps that
location for [supported accesses](reference/objects.md#stack-addresses). Two separate
checks require a skip for numeric address use and for passing the pointer
to another method. Neither skip contributes to the proof count.

### Caller tests and target widths

[Caller tests](../tests/self/CallerTests.cs) check storage limits against
`BigInteger` and round-trip every UTF-16 code unit. In the self-proof build,
[`DivideWords`](../src/DotNetProve.Core/WordOperations.fs) asserts the exact
arithmetic on local operands. [`ArrayLimit`](../src/DotNetProve.Core/StorageLayout.fs)
proves the payload matches the target width and array header before passing
it to `ArrayCapacityForPayload`. That helper checks the exact element count
for every positive stride. Callers of `ArrayLimit` see only its three
postconditions.

The [width tests](../tests/usage/oracle/WidthChecks.cs) exercise discovery
in both width orders. Discovery used to stop when it could no longer suggest
a common edit, or let the last width decide whether the body was safe. It
now checks each width even after rejecting the edit. The tests require the
zero divisor at the failing width and no guard on the already safe method.

The [failure reason tests](../tests/usage/oracle/Reasons.cs) check the
verdict and the expected outcome separately. A trailing separator used to
make `[ProveFails("overflows|")]` accept a false return. The
[matching rule](../src/DotNetProve.Core/OutcomePolicy.fs) now requires a nonempty
alternative for each problem, including when two problems occur in one method.
The checker reads the constructor signature to distinguish an omitted
reason from an explicit empty string. A parameterless attribute can still
have named arguments.

### Scheduling and fault injection

[WaitGraph](../src/DotNetProve.Core/WaitGraph.fs) follows monitor owners.
With at most four workers, a chain that survives four edges must repeat.
The proof checks that a reported worker lies on a cycle. The
[independent traversal](../tests/self/EngineChecks.cs) checks the first
repeated worker from every start in all 698 graphs of two to four workers,
including self-edges. A reentrant monitor acquisition never creates such
an edge in the scheduler.

In temporary copies of the 500-method build, we changed one method at a
time. All 43 injected faults were refuted at both widths. Sixteen broke a
callee precondition, including swapping the spent and total retry budgets,
misreading a short branch displacement and deferring an invalid worker.

In a temporary copy of the 400-method build, all 30 injected faults were
refuted at both widths. Seven broke callee preconditions, including a
swapped divisor, an invalid worker index and a shortened sign-extension
width.

In an earlier build, 25 deliberately faulty implementations were refuted
at both widths. Three failed a callee's precondition. They let a sleeping
worker run, passed a switch to the fixed-size decoder, or swapped the
time budget and elapsed time in a solver retry. Other faults included
ignoring a solver protocol error and interpreting an unknown answer as
proof that a state was unreachable.

## Interpreter and metadata checks

- [InstructionSemantics](../src/DotNetProve.Core/InstructionSemantics.fs) and
  [InstructionEffects](../src/DotNetProve.Core/InstructionEffects.fs) compare
  opcode names against CLI encodings, including short and long branches.
- [ControlFlow](../src/DotNetProve.Core/ControlFlow.fs) checks branch boundaries
  in contracts and loops. The backwards scan for an `OldValue` operand
  accumulates stack depth in 64 bits.
- [SymbolicRules](../src/DotNetProve.Core/SymbolicRules.fs) checks Boolean folding,
  narrowing, reference comparisons and pointer arithmetic. The
  [caller proofs](../tests/self/CallerProofs.cs) check that folding AND
  and OR preserves the expression for both values of an unknown operand.
  [NumericModel](../src/DotNetProve.Core/NumericModel.fs) covers floating-point
  operations, quiet NaNs, decimal scales and memory writes.
- [Time rules](../src/DotNetProve.Core/TimeRules.fs) check the scalar types
  and comparison names. The [runtime tests](../tests/self/CompositionChecks.cs)
  exercise exact overload selection and tick units. The CLI still checks
  that a recognized type belongs to the runtime assembly.
- [InitializerRules](../src/DotNetProve.Core/InitializerRules.fs) checks metadata,
  section bounds and progress of the balanced byte lookup.
  [TableRules](../src/DotNetProve.Core/TableRules.fs) checks key capacity and
  whether operations have enough arguments to read a value or out location.
- [MachineRules](../src/DotNetProve.Core/MachineRules.fs) checks workflow
  signatures, command matching and the boundaries between witness steps.
  [HistoryMethods](../tests/self/HistoryProofs.cs) checks that every usable
  transition passes the initial screen for discovery.
- [PrimitiveRules](../src/DotNetProve.Core/PrimitiveRules.fs) checks storage and
  stack widths. [CandidateRules](../src/DotNetProve.Core/CandidateRules.fs) checks
  inference, discovery and comparison eligibility. A shared active pattern
  recognizes scalar inputs and results. Inference accepts Booleans and
  fixed-size 32-bit and 64-bit integers. Native integers remain outside
  that set even when their storage size on the host is four or eight bytes.
  The [caller proof](../tests/self/PolicyProofs.cs)
  checks that every arithmetic operation accepted for inference has a
  source symbol. Unsigned division and remainder can appear in a trace,
  but have no signed source expression.

[Runtime checks](../tests/self/SemanticsChecks.cs) compare branch encodings
against Reflection.Emit, check managed storage sizes against
`Unsafe.SizeOf<T>()`, exercise three-valued Boolean logic and check every
binary16 bit pattern. In a temporary copy we introduced 20 faults across the
new helpers. All 20 were refuted at both widths. Dropping the out argument
check admitted a one-argument `TryGetValue`. Removing signed remainder from
the division guard failed for opcode `0x5d`.

### Why can a discarded result matter?

Suppose `cell` contains one integer, initially zero. Consider these three
lines from [`DivideBeforeEnsures`](../tests/csharp/ContractBranches.cs).

```csharp
_ = 1 / cell[0];
Contract.Ensures(cell[0] == 1);
cell[0] = 1;
```

C# evaluates the division before discarding its result. The method throws
`DivideByZeroException` before reaching the assignment. If the prover
evaluated everything leading up to `Ensures` after the body, the divisor
would already be one. Both the division and the postcondition would pass.

The contract reader therefore checks for `pop`, the IL instruction that
discards the result. It also checks for writes that could change what the
body reads. Run both examples from the repository root.

```sh
dotnet build tests/csharp -c Release -o out/clauses
dotnet run -c Release --project src/DotNetProve -- out/clauses/Specs.dll --only DivideBeforeEnsures
dotnet run -c Release --project src/DotNetProve -- out/clauses/Specs.dll --only StoreBeforeEnsures
```

Both examples use `[ProveFails]`. The expected outcome is a skip with
the reason shown below. An `ok` means the tool detected the unsupported
statement. Neither method earned a proof.

| Example | Instruction | What happens on `[0]` |
| --- | --- | --- |
| `DivideBeforeEnsures` | `pop` drops the quotient | Division throws before the store |
| `StoreBeforeEnsures` | `stelem.i4` writes one into the array | The body returns one, violating the promise to return zero |

In two temporary builds we removed one instruction from both its helper
and its contract. Each helper still proved its own contract. Both faulty
builds incorrectly proved the corresponding example. The independent
[`ClauseExit` and `ClauseMemory` checks](../tests/self/InstructionProofs.cs)
identified `pop` (`0x26`) and `stelem.i4` (`0x9e`) at all three widths.
The [runtime checks](../tests/self/DecoderChecks.cs) also compare the
classifications against the mnemonics and operand kinds from `Reflection.Emit`.

### Where should the choice go in an OldValue expression?

Suppose a method selects one element of `[7, 11]`, clears both elements
and returns the selected value. With `first = false`, the result should
be 11 even though the array now contains `[0, 0]`.

The [two C# methods](../tests/csharp/ContractBranches.cs) have identical
bodies. Their postconditions put the choice in different places.

| Method | Expected result in the postcondition | Verdict |
| --- | --- | --- |
| `ChooseSnapshot` | `first ? Contract.OldValue(pair[0]) : Contract.OldValue(pair[1])` | Proved |
| `ChooseInsideSnapshot` | `Contract.OldValue(first ? pair[0] : pair[1])` | Proved |

Both methods use the Boolean argument `first`, which stays the same throughout
the call. If the selector reads a mutable element such as `pair[0] > 0`,
the placement changes the meaning. A selector inside `OldValue` runs on entry.
A selector outside runs when the method returns. The
[replay tests](../tests/replay/Specs.cs) exercise both cases.

```sh
dotnet build tests/csharp -c Release -o out/csharp
dotnet run -c Release --project src/DotNetProve -- out/csharp/Specs.dll \
    --only ChooseSnapshot --widths 16,32,64
dotnet run -c Release --project src/DotNetProve -- out/csharp/Specs.dll \
    --only ChooseInsideSnapshot --widths 16,32,64
```

In `ChooseInsideSnapshot`, one path jumps straight to the call with its
value already on the stack. Walking backwards along just the other path
would miss that value. The reader follows both paths to find the start of
the expression and checks that each path supplies one argument. It skips
an expression if it can't establish a single entry and matching stack
depths. The [`OldValueEdges` proof](../tests/self/ControlFlowProofs.cs)
covers the boundary case where the jump lands on the call itself.

### Where may a loop jump?

Imagine the loop condition starts at byte 20 and the loop exits at byte 30.
Assume each destination below starts an instruction. For a jump from the
body, the [loop reader](../src/DotNetProve/Loops.cs) distinguishes three cases.

| Destination | Meaning | Decision |
| ---: | --- | --- |
| 20 | A `continue` evaluates the whole condition. | Allow |
| 23 | The jump bypasses part of the condition. | Skip induction |
| 30 | A `break` leaves the loop. | Allow |

There is a second check for compilers that store a Boolean condition in a
temporary, load it and then branch. In the [`IntoLoad` fixture](../tests/self/LoopFixtures.cs),
a false flag jumps directly to the load. If the first iteration stored
`true`, the next iteration reads that old value again, even after the
body cleared the flag. This loop can run forever. The self-test analyzes
the generated IL without running the loop.

Run `bash tests/run.sh --self` to check the accepted and skipped shapes.
[`LoopEntry` and `TestLocal`](../tests/self/ControlFlowProofs.cs) check the
branch boundaries and temporary uses for arbitrary offsets. They cover
the helper decisions. The compiled fixtures check how the reader applies them.

### What survives when two paths merge?

Start with an array `[0, 0]`. Pick a one-element span with
`first ? pair.AsSpan(0, 1) : pair.AsSpan(1, 1)`, then write 7 through
`selected[0]`. Both spans have length one and share the same array.
Their starting offsets determine which element changes.

| `first` | Start index | Array after the write | Is `pair[0] == 7`? |
| --- | ---: | --- | --- |
| `true` | 0 | `[7, 0]` | Yes |
| `false` | 1 | `[0, 7]` | No |

Run both [span checks](../tests/conversions/BranchValues.cs).

```sh
dotnet build tests/conversions -c Release -o out/conversions
dotnet run -c Release --project src/DotNetProve -- out/conversions/Specs.dll \
    --only SliceWrite --widths 16,32,64
dotnet run -c Release --project src/DotNetProve -- out/conversions/Specs.dll \
    --only SliceAlwaysFirst --widths 16,32,64
```

`SliceWrite` proves the contents of both elements. `SliceAlwaysFirst`
expects a counterexample at `first = false`. In a temporary build we let
[`ReuseScalar`](../src/DotNetProve.Core/SymbolicRules.fs) reuse a span when
the two internal terms matched. Both terms used the same placeholder.
The prover lost the choice of offset and falsely proved `SliceAlwaysFirst`.
We changed the helper's contract to match that behavior. The helper passed
its own check, but the [`ScalarReuse` caller proof](../tests/self/CallerProofs.cs)
still caught the mistake.

### How do you test identity separately from contents?

In `SelectedString`, the input has the text `"same"` and a different
identity from the literal. You can make such a value on .NET with
`new string("same".ToCharArray())`. Comparing text after the choice
would pass whichever branch ran. Casting to `object` checks whether the
selected reference is the input exactly when `useInput` is true.

Now try [`PickedLiteral`](../tests/csharp/Strings.cs), which chooses
between two literals. An input already carries a symbolic string ID.
Literals start as spans of UTF-16 characters. A temporary rule requiring
an existing ID still proved `SelectedString` but skipped `PickedLiteral`.
The `StringIdentity` caller check caught the missing case at all three
widths. A skip leaves the claim open.

The same principle applies to numbers. `ByteRoundTrip` starts with 256.
Converting it to a byte discards the high bit, so the value is zero when
it returns to the 32-bit stack. A temporary rule that kept the original
value whenever the stack widths matched falsely proved the round trip.
`ConversionPlan` checks whether the intermediate conversion loses bits.

## When can a history search stop?

In the [approvals example](../tests/histories-payload/Orders.fs),
`Approve Manager` takes a draft straight to `Approved`. The predicate
`neverApproved` holds in the initial state. A search that stopped there
would give a false proof.

The [search](../src/DotNetProve/StateMachines.cs) asks the solver whether
there is a successor it still needs to explore.
[HistoryChecks](../src/DotNetProve.Core/HistoryChecks.fs) interprets
the answer and checks the bounds of encoded record fields. The same three answers
matter when checking that a record initializer produces exactly one state.

| Solver answer | Searching for a successor | After excluding the first initial state |
| --- | --- | --- |
| `sat` | Explore the new state | A second initial state is possible |
| `unsat` | This node is complete | The initial state is unique |
| `unknown` | Reachability is unresolved | Uniqueness is unresolved |

In a temporary build we changed both `Successor` and its contract to
close the node on `sat`. The helper passed its own proof and the faulty
tool proved `neverApproved`. The independent [`HistoryInitial` check](../tests/self/HistoryProofs.cs)
failed with `failed = false` and `answer = "sat"` at 16, 32 and 64 bits.
Removing each of the three original guarantees individually also breaks
that caller proof.

Run the example with the normal tool. The spec `neverApproved` intentionally
fails with `history = [Approve(Manager)], state = Approved`.

```sh
dotnet build tests/histories-payload -c Release -o out/approvals
dotnet run -c Release --project src/DotNetProve -- out/approvals/Specs.dll --only neverApproved
dotnet run -c Release --project src/DotNetProve -- out/approvals/Specs.dll --only requiresDecision
```

### Which commands count as observed?

The spec `requiresDecision` checks the transition `grant`. Only `Allow true`
can approve a draft. Both predicates below ask whether an approved state
has seen the named command.

| Predicate | Watched command | Result |
| --- | --- | --- |
| `requiresDecision` | `Allow` | Proved for every finite history |
| `requiresDenial` | `Allow(false)` | Refuted by `[Allow(true)]` |

Replace `--only requiresDecision` with `--only requiresDenial`. A bare case matches
either payload. An explicit `false` must match the stored value, even
though its encoding is zero. `HistoryObserved` also checks that a later
command cannot erase a match.

A failing transition needs the command that caused it. For example,
`--only invalidEdge` reports `[Submit(Invoice), Approve(Clerk)]` and
`Pending -> Approved`. Without the second command a replay stops at
`Pending`. `HistoryWitness` checks when to append that command, including
after the search has removed the initializer checks from its numbering.

## Which results can support a proof?

[SolverRules](../src/DotNetProve.Core/SolverRules.fs) checks when a response can
settle an obligation, witness reachability or enter the cache. A batch needs
one answer per requested ID in order and a clean solver run. A proof cache hit
requires unanimous `unsat`. Reachability requires unanimous `sat` for reuse.
An `unknown` answer can trigger a retry but cannot settle either question.

[Protocol tests](../tests/solver.sh) exercise the reader and cache together.
A test solver could previously make a false method pass by printing `unsat`
followed by an indented error, a conflicting answer or an unexpected ID.
The same happened on an unexplained exit code of 1. The tests submit each
bad response twice and check that the second request reaches the solver.
Z3 can legitimately return 1 for a request for a model after `unsat`. The
reader checks the diagnostic and the question it follows.

A missing-model diagnostic is legal only in place of a model. The old
reader could include that diagnostic or the next query ID in a multiline
counterexample. [ModelContinuation](../tests/self/QueryProofs.cs) checks
both cases against the [F# protocol rules](../src/DotNetProve.Core/SolverProtocol.fs).
The reader tests send both malformed responses through the CLI.

[ProofRules](../src/DotNetProve.Core/ProofRules.fs) checks when to retain an
obligation, how body checks propagate and when a dependency invalidates a
caller. A result bounded by length cannot justify an unrestricted call.
A negative `Prove.UpTo` bound used to exclude every array, even proving
a method that always returned false. The [boundary cases](../tests/broken/LengthBounds.cs)
now require a skip for a negative bound and a counterexample at length zero.

In temporary builds we changed 18 decisions across the solver, proof rules,
arithmetic, storage, IL and scheduler. Each changed method was refuted at
both widths. For example, allowing a worker to treat a field write as a local
operation failed at opcode `0x7d` (`stfld`). Replacing the left shift count
guard with a strict greater-than test failed at a width and count of 64.

### When is a mismatch inconclusive?

In [ObligationCases.cs](../tests/usage/callers/ObligationCases.cs), both
`Weak(n)` and `Exact(n)` return `n`. Only `Exact` promises that result in its
postcondition. When checking determinism, the prover compares two calls
with the same arguments. The contract of `Weak` lets those calls choose
different results. That leaves the question open.

| Method | Verdict | What the prover knows |
| --- | --- | --- |
| `WeakComparison` | `skipped` | The contract leaves the return value open. |
| `ExactComparison` | `proved` | Both results must equal `n`. |
| `WeakLoop` | `skipped` | The invariant fixes the final index but says nothing about the returned total. |
| `ConcreteComparison` | `refuted` | The two calls can read different values of the mutable field `Offset`. |
| `MixedComparison` | `refuted` | In `Weak(n) + 1 / n`, the division fails at `n = 0` regardless of the return value. |

Run `MixedComparison`. DotNetProve exits with status 1 and reports
one division by zero at each width.

```sh
dotnet build tests/usage/callers -c Release -o out/callers
dotnet run -c Release --project src/DotNetProve -- out/callers/Callers.dll \
  --only MixedComparison --widths 32,64 --report json
```

The same priority applies to folds. Try tracing `WeakFold` on `[1, 1]`.
The accumulator starts at zero, becomes one, then becomes minus one.
The claim that the final value is nonnegative is false. The prover's
fold invariant leaves the question open, so treating that result as
success would prove a false claim. In `MixedFold`, the independent
assertion still fails at `divisor = 0`. The [CLI checks](../tests/usage/compare.py)
require the concrete witness in both mixed cases and no witness for skipped cases.

[`ObligationOutcome`](../tests/self/CallerProofs.cs) models the final
decision in `CheckObligations`. It needs the comparison rule and both
skip rules from [OutcomePolicy](../src/DotNetProve.Core/OutcomePolicy.fs).
Removing the guarantee for `Continue` preserves the proof because the
caller only tests for `SkipInvariant` and `SkipComparison`.

### What makes an expected failure pass?

Consider the claim `1 / n == 1`. At `n = 2` it returns false. At `n = 0`
it divides by zero. The [examples](../tests/usage/oracle/Reasons.cs)
check both problems with different expectations. In `BothReasons`, the
attribute is `[ProveFails("returns false | divides by zero")]`.

| Method | Expected reason | Test result |
| --- | --- | --- |
| `TwoFailures` | `returns false` followed by an empty alternative | Fails because division by zero has no match. |
| `BothReasons` | `returns false` or `divides by zero` | Passes because each problem has a match. |
| `MisleadingInput` | `returns false` | Fails even though the input text also says `returns false`. |

Now restrict `n` to zero or one, as in `OnlyThrows`. The only possible
outcomes are a division by zero and a true return. The solver gives
division a value even at zero. The interpreter records the exception
and continues only on the path where division succeeds. Without this
guard, a second problem could incorrectly report a false return at zero.

Build the examples and run `MisleadingInput`. The command exits with status 1.
Look for two problems per width, a `refuted` status and `expectationMet`
set to false.

```sh
dotnet build tests/usage/oracle -c Release -o out/oracle
dotnet run -c Release --project src/DotNetProve -- out/oracle/Oracle.dll \
  --only MisleadingInput --widths 32,64 --report json
```

The old matcher searched the entire printed report for each problem.
That let the input text hide the division by zero. It also mistook the
input `"z3 says unknown"` for a solver response in `LiteralUnknown`.
The checker now reads the failure description and solver answer separately.
The [solver test](../tests/solver.sh) pairs a counterexample with an actual
`unknown` response. Even `BothReasons` must fail in that case.

[`FailureEvidence`](../tests/self/PolicyProofs.cs) checks the same combination
against both inference and expected failures. In a temporary build, we let a
refutation take precedence over an unknown answer in the [F# rules](../src/DotNetProve.Core/ProofRules.fs)
and changed both contracts to match. Both helpers proved. The caller failed
at 32 and 64 bits with `refuted = true`, `unknown = true`, `dependency = false`
and `reason = false`.

[`FailureExpectation`](../tests/self/CallerProofs.cs) checks the decision
for one alternative and one problem, using two flags to summarize the other
alternatives and the other problems. Withholding either `ReasonMatches`
or `Expected` breaks that proof. The [CLI tests](../tests/usage/compare.py)
also check how the prover builds those flags from concrete reports.

### When can a run with no checks succeed?

The [ArrayTypes library](../tests/array-types/Volatile.cs) has two `Read` overloads
and no proof annotations. Build it once, then run these commands separately.

```sh
dotnet build tests/array-types -c Release -o out/array-types
dotnet run -c Release --project src/DotNetProve -- out/array-types/ArrayTypes.dll \
  --only Read --widths 32,64 --report json
dotnet run -c Release --project src/DotNetProve -- out/array-types/ArrayTypes.dll \
  --only Read --widths 32,64 --report json --suggest
```

Both reports contain an empty `checks` list. The proof command exits
with 1 because there is no spec named `Read`. Discovery exits with 0.
It examined two methods and offered no edits. The evidence for that
distinction is `discovery.examined`, which counts methods across the
requested widths, and `discovery.methods`, which lists findings.

| Selection | What ran | Exit code |
| --- | --- | ---: |
| Proof with no matching spec | Nothing | 1 |
| Unfiltered discovery with no candidates or checks | An empty scan | 0 |
| Filtered discovery matching only an excluded helper | Nothing | 1 |
| Filtered discovery of `Read` | Two candidates, no suggestions | 0 |
| Discovery alongside a failed expectation | At least one failing check | 1 |

[`RunOutcome`](../tests/self/CallerProofs.cs) checks how
[`Missing` and `Success`](../src/DotNetProve.Core/OutcomePolicy.fs) combine.
Removing either guarantee breaks the proof. The [CLI tests](../tests/usage/compare.py)
compare the process exit code in text, MSBuild and JSON modes with
`expectationsMet`. They also check that a blank filter cannot silently
select the whole assembly.

### When should the editor show a proof?

The [JSON report](reference/reports.md#json-reports) answers two questions for each
method and width. `status` records what the prover established.
`expectationMet` records whether the result matched the test's expectation.
For example, a counterexample makes a matching `[ProveFails]` test pass.

| Check | JSON status | Expectation met | Editor proof badge |
| --- | --- | --- | --- |
| Ordinary proof | `proved` | Yes | Yes |
| Proof up to length two | `bounded` | Yes | No |
| Proof using a shim | `conditional` | Yes | No |
| Expected counterexample found | `refuted` | Yes | No |
| Expected counterexample, but the claim proved | `proved` | No | No |

[`ReportedOutcome`](../tests/self/CallerProofs.cs) checks that
[`Status`](../src/DotNetProve.Core/OutcomePolicy.fs) returns one of the eight
ordinary report values and that `EditorProof` agrees with the unrestricted
success case. [`StatusPrecedence`](../tests/self/PolicyProofs.cs) compares
the F# result with the original C# decision order. For example, if one
obligation has a counterexample and another is undecided, the status must
be `unknown`. The [runtime check](../tests/self/CallerTests.cs) repeats the
comparison for all 128 flag combinations with contracts erased.

[`CoverageEvidence`](../tests/self/CallerProofs.cs) checks how assumptions
affect badges and coverage. A policy can approve an assumption for the
badge. The underlying coverage still depends on it. If the proof also
uses a length bound, the editor and CLI both classify its lines as bounded.
[`LimitedAssumption`](../tests/usage/callers/WidthEvidence.cs) exercises this
case with a bound at 32 bits and the same assumption alone at 64 bits.
The JSON report lists the assumption at both widths.

The [coverage check](../tests/self-coverage.py) follows the C# callers into
`DotNetProve.Core` and checks each dependency at the same width. This includes
the shared [active pattern](../src/DotNetProve.Core/EvidenceRules.fs) that
limits a simple witness to four inputs of at most 64 bits each.
The [suggestion rules](../src/DotNetProve.Core/SuggestionRules.fs) use it
to accept up to 32 guards before minimization and up to four afterward.
They also use the [exact proof pattern](../src/DotNetProve.Core/OutcomePolicy.fs)
to reject bounded evidence when checking a caller.

[`WitnessWord`](../tests/self/QueryProofs.cs) compares the [F# query rules](../src/DotNetProve.Core/QueryRules.fs)
with [the constant folder](../src/DotNetProve.Core/ConstantBits.fs) for
every word width from 1 through 64.
This includes words with unused high bits set and the minimum signed
value, whose magnitude only fits in an unsigned word of the same width.

The self-test also runs `--mutate` on a contracts-only build of the F#
assembly. Body mutation skips methods marked `[NoOverflow]`, so the
fully annotated build checks overflow and determinism separately. Every
F# method in the proof report must detect a mutation at each width.
A changed branch must either violate a check or prove equivalent. For
example, accepting zero bits violates the active pattern's postcondition.

The [CLI tests](../tests/usage/compare.py) match editor records to JSON by
assembly, method signature and width. The [shim test](../tests/shims.py)
checks that a conditional success sets `ok` to true and `proved` to false.
The [VS Code renderer](../vscode/presentation.js) previously counted a
message beginning with `proved (assuming …)` as a full proof. It now
labels that result **Conditional** and keeps it out of the proved total.

### Why can two partial searches keep opposite answers?

Suppose the full question is whether a counterexample exists. A decimal
trial restricts the inputs to a sample. A local pass replaces quantified
constraints with selected instances, which can admit extra candidates.

| Pass | What a `sat` answer tells us | What an `unsat` answer tells us |
| --- | --- | --- |
| [Decimal reachability trial](../src/DotNetProve/Vacuity.cs) | The sample contains a witness, so the point is reachable. | The sample missed. Search the full domain. |
| [Local instances](../src/DotNetProve/Program.cs) | The candidate may violate a missing constraint. Check again. | Even the weaker constraints exclude every candidate. Keep the proof. |

Neither pass settles its question on `unknown`.
[`PartialEvidence`](../tests/self/QueryProofs.cs) checks the distinction
and when a smaller candidate can replace an existing counterexample.

### Can a complete answer still be invalid?

Consider [`Wrong`](../tests/diagnostics/Failures.cs), which claims
`a + 1 > a` for every `int`. Real Z3 finds `a = 2147483647`. The
[protocol test](../tests/solver.sh) substitutes a test solver that
prints `unsat`, writes a diagnostic to stderr and exits with code zero.
The answer count matches, but the run must fail and the next check must
ask the solver again.

In a temporary build we made [`CleanExit`](../src/DotNetProve.Core/SolverRules.fs)
and its contract ignore stderr. The helper passed its own check and the
tool incorrectly proved `Wrong`. [`SolverExit`](../tests/self/QueryProofs.cs)
rejected the change because a dirty exit must force the whole batch to
`Reject`. Other tests put a second solver answer inside a multiline model
or omit a requested witness. Both must produce a solver error.

### When can the solver compare two products?

The [product query](../src/DotNetProve.Core/ProductQuery.fs) can replace
multiplication with a commutative function that returns zero for a zero
factor. Real multiplication satisfies those rules, so the prover can keep
an `unsat` reply. A model for the replacement function may use values that
real multiplication cannot produce.

For a pair of 32-bit products, the query can also order the results when
each unsigned factor is at most 32,767 and the corresponding factors are
ordered. For 64 bits the limit is 2,147,483,647. The
[caller proof](../tests/self/QueryProofs.cs) checks that the largest
permitted product stays below the sign bit and that mismatched or
unsupported widths disable the bound. The [runtime tests](../tests/self/CompositionChecks.cs)
check both directions of the implication and the separate comparison query.

### When is a batch safe to cache?

Suppose a proof asks two questions. A cache hit lets the prover supply
`unsat` for both without calling Z3. That shortcut would hide a possible
counterexample if the second question had returned `unknown`.

| Reply to the two proof questions | Decision | Effect |
| --- | --- | --- |
| `unsat`, then no answer | `Reject` | Report an incomplete response |
| `unsat`, `unsat`, then an unexpected ID | `Reject` | Report a protocol error |
| `unsat`, `unknown` | `Accept` | Keep the second question unresolved unless a retry settles it |
| `unsat`, `sat` with a model | `Accept` | Examine the counterexample in this run |
| `unsat`, `unsat` on a clean run | `Cache` | Allow reuse of the whole proof batch |

The [caller checks](../tests/self/CallerProofs.cs) cover two parts of this
decision. `BatchDisposition` checks [`Complete`](../src/DotNetProve.Core/QueryPlan.fs)
for arbitrary counts, process status and parser error flags. `CacheEvidence`
picks one answer in a nonempty batch and counts matches among the others.
Even if every other answer matches, a single disagreement prevents reuse.
The worker cache holds proofs. The disk cache can also reuse coverage
queries when every answer is `sat`.

The proofs rely on the [reader](../src/DotNetProve/Solver.cs) to supply
accurate counts and error flags. The [protocol tests](../tests/solver.sh)
send each example through the CLI twice and count calls to a test solver.
They use identical scripts at two widths for one worker and separate
processes at the same width for the disk cache.

### Can a proof for one question answer another?

Try proving `ClampInRange` and then checking [`Wrong`](../tests/diagnostics/Failures.cs)
with the same disk cache. `Wrong` asks whether `a + 1 > a` for every
`int`. At `Int32.MaxValue`, the addition wraps to `Int32.MinValue`.
The [CLI test](../tests/solver.sh) first confirms a cache hit for a repeat
of `ClampInRange`, then requires the counterexample for `Wrong`. In a
temporary build that omitted the solver script from the key, the second
method inherited the first proof.

The [disk cache](../src/DotNetProve.Core/SolverCache.fs) looks for the key in
the previous run and the current run. The cache context includes both the
CLI and F# core module versions, so rebuilding either with changed code
invalidates old answers. If only the previous run has the key,
the lookup can copy it into the current set while space remains. At
100,000 entries the old key still answers the question, but it drops
out when the prover saves the current set.

[`CacheLookup`](../tests/self/CallerProofs.cs) proves that a hit requires a
known key, copying stays within capacity and a repeated lookup cannot
insert a second copy. With `--mutate-contracts --only DotNetProve.Core.QueryPlan::Reuse`,
the miss and copy rules are `required`. The range guarantee is `preserved`
because the caller checks only for zero (miss) and two (copy).

The proof takes key membership as input. The self-proof build leaves out
`SolverCache.fs`, which handles hashing and file I/O. The [runtime checks](../tests/self/CacheChecks.cs)
exercise that implementation by changing the script, width, expected answer,
CLI module identifier, solver contents and cache context one at a time.
They also damage the checksum and reopen a full cache to check which entries survive.

### Can a five-second cap lengthen a one-second timeout?

The local solver pass gets at most five seconds. If the user supplies
one second, the pass gets one. Zero keeps its special meaning of unlimited.
The original [`LocalSeconds` contract](../src/DotNetProve.Core/QueryPlan.fs)
allowed a positive result up to five, required it to be either five or
the requested timeout, and reserved zero for an unlimited request.
With a one-second request, **both one and five satisfied those promises**.

The implementation already chose one. The [`LocalBudget` caller](../tests/self/QueryProofs.cs)
could not prove that it agreed with the first pass of a two-question
quantified batch. Adding `Contract.Result<int>() <= seconds` to the
range guarantee closed that gap. The [CLI test](../tests/solver.sh)
also inspects the actual timeout sent for `QuickSort.Partition`.

| Requested seconds | Local timeout sent to Z3 |
| ---: | ---: |
| 0 | 0 (unlimited) |
| 1 | 1,000 ms |
| 12 | 5,000 ms |

After [building the annotated assembly](#which-postconditions-support-a-caller-proof),
try withholding each guarantee individually.

```sh
dotnet run -c Release --project src/DotNetProve -- out/self/DotNetProve.dll \
    --mutate-contracts --only DotNetProve.Core.QueryPlan::LocalSeconds --widths 32,64
```

The range and the choice between the two values are `required`. The
zero rule is `preserved` because the other two together already force it.
The command exits with 1 to flag the surviving mutation.

### Can an exhausted budget start an unlimited retry?

Zero has two meanings here. [`RetryBudget`](../src/DotNetProve.Core/QueryPlan.fs)
returns zero when the caller should stop. Sending that zero to Z3 as
`:timeout` would give it unlimited time.

Suppose one question in a quantified batch returns `unknown`. The caller
can retry just that question in a fresh solver. The two paths reserve
different amounts for the first pass.

| Path | CLI timeout | First pass | Isolated retry |
| --- | ---: | ---: | ---: |
| Proof obligations, multiple questions | 5 s | 5,000 ms | None |
| Proof obligations, multiple questions | 6 s | 5,000 ms | 1,000 ms |
| Coverage | 1 s | 1,000 ms | None |
| Coverage | 12 s | 1,000 ms | 11,000 ms |

These are per-question allocations. The prover subtracts the first pass
allocation even if the solver answered early. An explicit `--timeout 0`
allows unlimited time on the first pass and schedules no isolated retry.

The [caller checks](../tests/self/CallerProofs.cs) compose the production
helpers. `ObligationRetry` checks the split in seconds and the conversion
to milliseconds, including the cap at `Int32.MaxValue`. `CoverageRetry`
checks the split in milliseconds and excludes unquantified queries.
Run the [contract mutation command](#which-postconditions-support-a-caller-proof)
with `--only DotNetProve.Core.QueryPlan::RetryBudget`. Both proofs require the eligibility
rule and the exact remaining time. The separate nonnegative guarantee is
`preserved` because these first passes never exceed the total budget.

The [protocol tests](../tests/solver.sh) check the actual requests from
[`CheckObligations`](../src/DotNetProve/Program.cs) and
[`CheckCoverage`](../src/DotNetProve/Vacuity.cs). A test solver returns
`unknown` for question `#1` and records the IDs and timeouts. In a temporary
build the tests caught both an extra retry with a zero timeout and a
five-second retry with only one second left.

## How can a test catch a false proof?

Imagine a fold that returns its accumulator unchanged at every step. Give
it a record with `Count = 42` from the head of a list. After nine steps,
what should the count be?

An earlier model read a placeholder zero when converting this record into
the initial state for induction. It could prove `result.Count = 0`.
Running the compiled function immediately exposes the error. Nine items
matter because a short fold can run step by step and miss the faulty
conversion in the inductive proof.

The full `tests/run.sh` suite checks the model from three directions.

| Check | What it catches |
| --- | --- |
| [Prove field preservation](../tests/fsharp/FilterChecks.fs) for arbitrary initial fields and list lengths | Losing the seed, swapping fields or rejecting a valid fold |
| Check the deliberately false zero claim with `ProveFails` | Accepting a false theorem. The current induction engine reports this claim as inconclusive because an abstract final state alone supplies no concrete execution. |
| [Run the compiled specs](../tests/fsharp/RecordRuntime.fsx) with concrete inputs | A disagreement with F# semantics, including at lengths eight and nine |

Replay provides another independent check when a concrete input exists.
For example, two records can both display the name `"Ada"` while holding
different string objects. The [identity tests](../tests/broken-fsharp/ListExample.fs)
check that the original spec fails again in the worker for both shared and
distinct references. Replay alone cannot detect a false proof because a
successful proof supplies no counterexample to replay.

## Contract inference

The full `tests/run.sh` suite also compiles the production helpers with checked
arithmetic and their contract calls omitted. At both native widths, [inference](topics/discover-contracts.md#inferring-contracts)
finds that `ComparisonBits` needs both arguments below `int.MaxValue` and
returns at least as much as either argument. For `Milliseconds`, the positive
branch already caps large timeouts. The solver finds the lower bound
`seconds >= -2147483` for safe multiplication. We keep the stronger
`seconds >= 0` in the source because a negative timeout is invalid.

## Determinism

The self-proof build checks [determinism](topics/side-effects.md#checking-determinism)
at both native widths for all 16 [ownership helpers](../src/DotNetProve.Core/OwnershipRules.fs)
and for `Mask`, `SignExtend`, `CanFoldSignedDivision`, `ArithmeticBits`, `ComparisonBits`
and `Milliseconds`. The three [word shifts](../src/DotNetProve.Core/WordShifts.fs)
are checked for determinism, overflow and exceptions. Each ownership helper
also has `NoThrow` and `NoAlloc` checks.

In a temporary copy of [`Milliseconds`](../src/DotNetProve.Core/SolverTimeout.fs),
we replaced its exact result contract with a weaker nonnegative bound and
let a mutable flag round zero seconds up to one millisecond. The two-call
check caught the change at both widths. For the same input of zero seconds,
one call returned 1 and the other returned 0.

## Equivalence

The self-proof build compares three [constant-folding helpers](../src/DotNetProve.Core/ConstantBits.fs)
with reference functions at both native widths. The references exist only in that build.

| Helper | Reference calculation |
| --- | --- |
| `Mask` | Shift an all-ones word right to keep the low bits. |
| `SignExtend` | Inspect the sign bit, then fill or clear the upper bits explicitly. |
| `CanFoldSignedDivision` | Check masked operands for zero and the minimum signed value divided by minus one. |

In a temporary build, clearing the high bits for negative inputs in
`ReferenceSignExtend` failed at both widths. With `k = 1` and `w = 1`, the
production method returned `-1` and the changed reference returned `1`.
The original postconditions still held, so the failure came from the
[equivalence check](topics/compare-implementations.md).

## Exceptions

The self-proof build checks [`NoThrow`](topics/exceptions.md#checking-for-exceptions) on
32 production helpers at both native widths. Sixteen cover ownership and
three cover word shifts. Six cover signed and unsigned
division, including masking, sign extension and the signed division guard.
Seven cover the [type parser](../src/DotNetProve/TypeNames.cs) and
[name rules](../src/DotNetProve.Core/TypeNames.fs), including
`TypeNames.FrameworkReference`. Running [discovery](topics/discover-contracts.md#discovering-contracts)
on the Release assembly identified this helper outside the original self-proof
set. The proof checks the exact name and token pairs. `FrameworkFacade`
checks that an accepted pair names a framework assembly.

`OpenName` strips generic
arguments from a type name and `Short` strips the parameter list from a
method key. Each accepts any non-null string. If there is no delimiter,
the search can return −1. In a temporary build, slicing directly at the
search result made both methods fail at both widths. The original methods
check the index before slicing. `MethodKey` also checks that `Short` stops
at the first opening parenthesis and preserves every preceding UTF-16
code unit. The exception check alone missed mutations that returned a
different string without throwing.

The other ten helpers already had proofs that checked for exceptions.
The annotation makes that guarantee explicit across calls. For example,
`DivideWords` needs a separate promise from `SignedDivision`. Omitting
that promise failed the caller check even though the helper itself proved.
The checks use the original input domains, including the divisor restrictions.

## Integer overflow

The self-proof build checks these calculations for overflow and purity.

- [OwnershipRules](../src/DotNetProve.Core/OwnershipRules.fs) checks origin shifts,
  slice sums, range endpoints and loop boundaries.
- [OverflowMath](../src/DotNetProve.Core/OverflowMath.fs) checks which signed and
  unsigned interpretations to test given the available type information.
  It verifies that addition and subtraction get an extra bit, multiplication
  gets twice the operand width, and comparisons across integer conversions
  have room for both values and a sign bit.
- [ConstantBits](../src/DotNetProve.Core/ConstantBits.fs) checks low-bit masks,
  sign extension and the guard for signed division and remainder.
- [InputCases.Union](../src/DotNetProve.Core/InputCases.fs) combines results from
  different ways inputs can share storage. Any witness establishes reachability.
  Impossibility requires every case to be impossible. The runtime test checks all
  nine pairs of answers, including unknowns.
- [SleepCandidates](../src/DotNetProve.Core/ScheduleReduction.fs) checks the subtraction
  used to select workers before the chosen one.
- [SolverTimeout](../src/DotNetProve.Core/SolverTimeout.fs) caps long Z3 timeouts
  before converting seconds to milliseconds. The previous multiplication
  could wrap above 2,147,483 seconds.

In temporary copies, restoring the unchecked timeout multiplication,
using a single operand width for products or reversing the comparison
in `InputCases.Union` failed at both native widths. For the reversed
comparison, the prover found a possible input in one case and an
impossible one in another. The faulty helper discarded the witness.
Independent runtime checks compare the bit operations with `BigInteger`
and test the timeout boundary. The remaining sections describe the broader
self-verification trials on the linked revisions.

### When is widening too late?

The magnitude of `int.MinValue` is 2,147,483,648. A signed 32-bit result
can only reach 2,147,483,647. The position of the cast selects the overload
that must produce the result.

```csharp
static long Before(int x) => Math.Abs((long)x); // The long result fits.
static long After(int x) => (long)Math.Abs(x);  // The int call can throw.
```

[`AbsoluteMagnitude`](../tests/self/CallerProofs.cs) checks that the
integer model selects the two signed overloads on framework assemblies
and that its sign-bit check excludes exactly the minimum value before
negation. The [compiled examples](../tests/conversions/IntegerCasts.cs)
also test the actual call. Try both on this trusted test assembly.

```sh
dotnet build tests/conversions -c Release -o out/conversions
dotnet run -c Release --project src/DotNetProve -- out/conversions/Specs.dll \
    --only WidenBeforeAbs
dotnet run -c Release --project src/DotNetProve -- out/conversions/Specs.dll \
    --only WidenAfterAbs --replay
```

`WidenBeforeAbs` proves. `WidenAfterAbs` expects a failure at `int.MinValue`,
and replay confirms `OverflowException`. The same exception occurs for
`Math.Abs(long.MinValue)`. In a temporary build that dropped the 64-bit
overload from both the helper and its contract, the helper passed,
`AbsoluteMagnitude` failed and the faulty tool skipped `GuardedAbs64`.

## Purity

The self-proof build checks [`[Pure]`](topics/side-effects.md#checking-purity) on the
production helpers and reference implementations.

The F# modules and the type parser mark individual methods. For example, `ReadLocal`
advances its caller's reader, while `SplitArgs` writes only to fresh storage.

In temporary builds, incrementing a static counter in `Mask`, `FixedOperandSize` or
`SplitArgs` left the return value unchanged. The purity check caught each write at
both widths.

## Constant folding

[ConstantBits](../src/DotNetProve.Core/ConstantBits.fs) specifies the low-bit mask, sign
extension, the guard against division or remainder by zero and signed overflow,
signed ordering, zero-operand identities and shifts in both directions,
including counts at least as large as the word.
The mask accepts any nonnegative width. The other width-dependent helpers cover widths 1 through 64.

The runtime checks use `BigInteger` as a separate reference, including every pair
of words through eight bits and boundary values through 64 bits. In temporary
copies the prover caught a mask branch that missed width 64, a logical shift in
sign extension, missing division guards and a shift without the count clamp.

### Which operand can you drop?

Suppose the prover knows one operand is zero and the other is a symbolic
integer `x`. It can replace `0 + x` with `x` and `0 * x` with zero.
Doing the same for subtraction would give a false proof.

```csharp
static int Zero() => 0;

[ProveFails("returns false")]
static bool ZeroMinusIsIdentity(int x)
{
    Prove.Assume(x == 1);
    return Zero() - x == x;
}
```

The call to `Zero()` leaves the subtraction in the compiled IL. The
[example](../tests/conversions/FoldedWords.cs) returns false because
`-1 != 1`. In a temporary build we let subtraction use the addition rule
and changed the helper's contract to match. The helper still proved and
the faulty tool accepted the equality. [`ZeroOperand`](../tests/self/FoldingProofs.cs)
caught the mistake by checking which rewrites the original IL instruction
allows. It also keeps `0 / x` symbolic. At `x == 0` the division throws.

```sh
dotnet build tests/conversions -c Release -o out/conversions
dotnet run -c Release --project src/DotNetProve -- out/conversions/Specs.dll \
    --only ZeroMinusIsIdentity --replay
dotnet run -c Release --project src/DotNetProve -- out/conversions/Specs.dll \
    --only ZeroQuotient --replay
```

Replay executes the compiled examples on the host. Expect a false return
for the first example and a `DivideByZeroException` for the second.

### Where does a shifted bit come from?

Take the eight-bit word `11111000`. Interpreted as signed it represents
−8. Shift it right by two positions and the instruction determines the
two new bits.

| Instruction | Result | Interpretation |
| --- | --- | --- |
| `shr` | `11111110` | Copies the sign bit, giving −2 |
| `shr.un` | `00111110` | Fills with zeros, giving 62 |

[`ShiftBit`](../tests/self/FoldingProofs.cs) picks any output position
in a word of 1 to 64 bits. For a right shift by two, bit 0 must come
from input bit 2. For bit 7 in the example there is no input bit 9, so
the proof checks the fill rule. Withholding either postcondition of
`ConstantEvaluator.Shift` breaks this proof.

The SMT operation defines a result even when the count reaches the word
width. Every output bit then comes from the fill rule. The IL interpreter
checks the count before folding. C# masks shift counts, so writing
`x >> 32` for an `int` would exercise a shift by zero. The
[runtime checks](../tests/self/Program.cs) pass large counts directly to
the folder and compare the resulting words with `BigInteger`.

## Schedule reduction

The scheduler checks eligibility against the sleep set and limits workers to
two through four. Monitor checks cover reentrant acquisition, release depth
and the finally regions exited by a jump. [Runtime tests](../tests/self/RuleChecks.cs)
enumerate owners and workers, including attempts to release an unowned lock.

The [monitor state](../src/DotNetProve.Core/Monitors.fs) records each
held gate with its owner and recursion depth. Only a blocking enter
can add a wait edge. A failed try-enter and an invalid exit both leave
the snapshot unchanged. The [release proof](../tests/self/WorkerProofs.cs)
checks the remaining depth and which workers still wait after a release.
[Runtime tests](../tests/self/MonitorChecks.cs) exercise the six overloads
in 408 transitions across four worker slots, with a second gate held.
They also check that sibling schedules retain the original ownership.
In the [nested lock example](../tests/concurrency-enumeration.py), one
worker writes 1 before its inner exit and 2 before its outer exit. A
second worker can read 0 or 2, or fail to acquire the lock. Reading 1
would mean the inner exit released the gate too soon.

A [worker](../src/DotNetProve.Core/Worker.fs) holds either a live frame
or an optional return value. A finished action has no value but still
counts toward completion. A result tuple requires a value from every
worker in delegate order. The runtime checks cover all 117 combinations
of active, finished without a value and finished with a value for two
through four workers, finishing slots in reverse order.

An [async worker](../src/DotNetProve.Core/AsyncPhase.fs) starts in
`Running`. After a yield, it must return from `MoveNext` before the
scheduler records a resume. Ordinary async proofs resume inline. Only
`Completed` carries a result, so a saved continuation cannot be both
waiting to resume and finished. The self-proof checks the builder guard.
[Runtime tests](../tests/self/CallerTests.cs) exercise every transition
from each phase and check that schedule comparison distinguishes phases
and completed results.

The [visited set](../src/DotNetProve.Core/ScheduleKey.fs) compares
the spec continuation by identity and the shared path, memory, locks,
sleep mask and ordered workers by their execution state. Each saved
frame contributes its code identity, instruction position, loop budget,
arguments, locals, stacks and async state. Resuming a frame replaces
its stale path and memory. The trace stays with the schedule so the
visited set can discard it while the first witness remains available.
[Runtime checks](../tests/self/ScheduleKeys.cs) compare independently
built keys and vary individual fields, including values omitted from
the hash. The generic comparer is covered by these tests and the
[schedule enumeration](../tests/concurrency-enumeration.py).

[FirstCycle](../src/DotNetProve.Core/WaitGraph.fs) selects the first
cycle found across four wait chains in delegate order. Its
[caller proof](../tests/self/WorkerProofs.cs) checks that the chosen
worker lies on a cycle and that a negative answer means all four chains
terminate. Missing workers have no outgoing edge. Runtime tests check
which owner each worker waits for.

The [scheduler](../src/DotNetProve.Core/Scheduler.fs) checks for a
monitor cycle before selecting a local or shared step. A cycle remains
a deadlock even when another worker can advance. If no worker can move,
the checker reports an unsupported state. If shared steps exist but all
are asleep, it can prune the schedule. The [runtime comparison](../tests/self/EngineChecks.cs)
checks these choices against graph traversal for all 21,800 combinations
of worker steps, non-reentrant wait targets and sleep masks for two to
four workers.

[ScheduleReduction](../src/DotNetProve.Core/ScheduleReduction.fs) checks two decisions
that let the [scheduler](concurrency.md#reducing-the-number-of-schedules) avoid
repeating equivalent worker orderings.

- `Independent` checks one-byte Boolean and four-byte integer accesses at any
  pair of 64-bit offsets. Two reads commute. When at least one access writes,
  the operations must use different regions or disjoint bytes. The contract
  checks individual byte addresses while the implementation compares distances.
- `SleepCandidates` checks each bit of the runnable and sleeping masks for up to
  four workers. Only runnable workers that were already asleep or precede the
  selected worker are candidates. The scheduler then tests independence before
  deferring any candidate.

The previous calculation added the byte count to each offset. For a four-byte
write starting at `ulong.MaxValue - 3`, the exclusive end wrapped to zero.
The calculation classified a read at `ulong.MaxValue - 1` as independent,
even though it reads the third byte. Both native widths exposed the error.
A separate check of the original calculation passed for offsets through
`int.MaxValue`, which covers current field layouts. The counterexample
therefore concerns the general address calculation. We found no missed
schedule from a supported field access.

Runtime checks compare actual byte sets at boundary offsets and enumerate all
256 eligible combinations of runnable mask, sleeping mask and chosen worker.
These local proofs assume correctly resolved fields and worker states.
[Schedule enumeration](../tests/concurrency-enumeration.py) separately compares
selected two-, three- and four-worker outcomes with explicit event orderings.

### When must a sleeping worker wake up?

In [`LostUpdate`](../tests/concurrency/Races.cs), two workers increment
the same `Stock` field, initially one. Each increment reads the field and
then writes the saved value plus one. The spec expects a final value of
three. Here is a schedule that violates it under sequential consistency.

| Step | Worker A | Worker B | Stock |
| ---: | --- | --- | ---: |
| 1 | Reads 1 | | 1 |
| 2 | | Reads 1 | 1 |
| 3 | Writes 2 | | 2 |
| 4 | | Writes 2 | 2 |

The two reads commute. Once A has read, its next operation is a write.
Moving B's read past that write changes what B sees. The scheduler must
keep the order above available. A worker in the sleep set is a candidate
for deferral only while its next operation remains independent.

[`RunnableSibling`, `WakeConflict` and `SharedBytes`](../tests/self/WorkerProofs.cs)
check who can run, which workers remain asleep and whether the two
accesses conflict. In a temporary build we made `Defer` keep every
candidate asleep and changed its contract to agree. The helper passed,
`WakeConflict` failed, and the modified prover incorrectly proved
`LostUpdate`. The [runtime test](../tests/self/CompositionChecks.cs)
also tries every pattern of independent operations for each eligible
choice among four workers.

### Which workers belong in a deadlock report?

In [`WaitingPrefix`](../tests/concurrency/Workers.cs), A sets a flag
under lock One. If A finishes first, B sees the flag and skips lock Two.
Try both examples with the normal tool. Both commands report a failure
and exit with code 1.

```sh
dotnet build tests/concurrency -c Release -o out/workers
dotnet run -c Release --project src/DotNetProve -- out/workers/Specs.dll --only LostUpdate
dotnet run -c Release --project src/DotNetProve -- out/workers/Specs.dll --only WaitingPrefix
```

In the failing schedule B takes One and reads `done = false`. C takes
Two. A and C both need One, and B needs Two. The resulting chain is
`A → B → C → B`. The report lists **B and C**. A is waiting, but neither
B nor C needs anything from A.

The [reporter](../src/DotNetProve/Synchronization.cs) follows lock owners
until it returns to its starting worker. Starting at A would never close
the walk. [`CycleStart`](../src/DotNetProve.Core/WaitGraph.fs) already checked
cycle membership internally, but its contract only promised that a
returned worker had an owner. That weaker guarantee also allowed A.
Even a guarantee of cycle membership lets the reporter start at C.
During migration, five edits at each width changed the first reported
worker without violating that guarantee.

[`CycleStart`](../src/DotNetProve.Core/WaitGraph.fs) now promises the first
repeated worker. The walk tracks visited workers in a bit mask. Its helper
compares positions in the chain to specify which worker repeats first.
[`DeadlockTrace`](../tests/self/WorkerProofs.cs) checks that the reporter starts
at the earliest worker visited twice and closes the walk in at most four
edges. The [runtime check](../tests/self/EngineChecks.cs) compares every start
across 698 wait graphs with a traversal using a hash set.

## Type names

### Which brackets belong to the name?

Consider the name the metadata reader builds for a nested enumerator.

```text
System.Collections.Generic.Dictionary`2/Enumerator<System.Collections.Generic.Dictionary`2<Int32[,],String>,Boolean>
```

The enumerator inherits two arguments from its outer type. The first comma
sets the array rank. The second separates the inner dictionary's key and
value types. Only the third separates the enumerator's two arguments.
The [runtime test](../tests/self/Program.cs) checks the boundary and both
pieces together. A name such as `Outer/<>c__DisplayClass0_0<T>` illustrates
another trap. The first angle bracket belongs to the generated class name.

[GenericArgsAt](../src/DotNetProve/TypeNames.cs) returns the first eligible `<`,
or −1 if none exists. An opening bracket at the beginning or immediately after
`/`, `.`, `<` or `,` can start a compiler-generated name. The loop invariant rules
out any earlier eligible bracket. Changing the first acceptable index from 1 to 2
broke that invariant on both widths.

#### Finding the outer brackets

[`OpenTypeBoundary`](../tests/self/CallerProofs.cs) checks the selected
bracket against an arbitrary candidate. If the candidate can open a type
argument list, the chosen bracket must exist and come no later. A parser
that always returned −1 would satisfy the result bounds alone. A parser
that always returned zero would leave no earlier candidate. The caller
needs both guarantees.

`SplitArgs` calls `ArgumentEnd` at each top-level boundary. The scanner proves its
result is between the start and the string length, and points to a comma or the
end. When the first character is a comma, it must return the starting index.
For example, `",A"` starts with an empty argument. Returning the string length
at that comma used to satisfy the bounds and separator checks.
Two counters in the proof build count opening and closing brackets separately, including `[` and `]` in array ranks.
The loop checks that depth is their difference and that it stops at a comma exactly
when the counts match. Changing the split depth from zero to one broke the assertions
on both widths. Unbalanced input can have negative depth, as in the original parser.

#### Checking each slice

The `SplitArgs` proof uses the contract of `ArgumentEnd`. It checks that the
array is non-null and has between one and `list.Length + 1` entries. After each
append the proof build reads the stored string back and adds its length to a
running total. At loop exit this total plus one comma per boundary equals the
input length. Both widths rejected mutations that skipped the final part, added
an extra part or started every slice at index zero.

The proof build also reads each part back and compares every UTF-16 code unit
with the input slice selected by `ArgumentEnd`. A separate array remembers the
verified strings. The loop invariant requires each previous entry to remain
non-null and keep its reference. After `ToArray`, a quantified assertion checks
the string reference at each output position against that array. Replacing every slice with
a prefix of the same length broke the character check at both widths.
Overwriting an earlier list entry broke the loop invariant. Changing the first
entry after `ToArray` broke the snapshot check at 32 bits. For that mutation the
64-bit solver timed out at 60 seconds per query and found a counterexample
when restricted to the empty input. The unmodified proof has no such restriction.

#### Testing the parser at runtime

An additional run with `--widths 16` proved 504 helpers and refuted `SplitArgs`.
For a 32,767-character input the verification array alone would need 32,768
two-byte references, or 65,536 bytes. Removing that array in a diagnostic
build also exposed a list growth failure under the loop invariant. A concrete
input of 32,767 commas produces 32,768 empty parts in the production parser,
as confirmed on the host runtime. Its result array would exceed the 16-bit
payload limit. The 32- and 64-bit proofs keep the full input domain.
The host runs the parser even when analyzing a 16-bit assembly.

The slice and snapshot assertions check the implementation. Callers using only the method's
postconditions learn the array's nullness and length bounds. The scanner checks
comma decisions inside its loop, while its contract with `SplitArgs` covers
the index bounds, the comma or end condition and the leading comma case.
Those postconditions alone do not specify the first top-level comma for every input.

[`TypeArgumentSlots`](../tests/self/CallerProofs.cs) checks that there is a
first slot and that every additional slot has room for a separator. Removing
the length guarantee loses this proof even on the empty string. Removing
only the non-null guarantee preserves it because the remaining guarantee
reads the array's length.

### Why check two iterations?

Take the input `,A`. The first call to `ArgumentEnd` must stop at index 0
because the list begins with a comma. The next call starts at index 1.
Without the lower bound on the result, the remaining contract would let
the scanner report the **previous** comma at index 0. The caller would
then try to take the slice `list[1..0]`. The actual scanner never does this.

A failed induction step alone could describe an unreachable cursor.
Contract mutation checks the first two iterations from the entry state
to look for the same failure. This reaches the second slice with the
weakened contract. The normal proof still covers the entire loop.
To try it, use the [annotated build](#which-postconditions-support-a-caller-proof).

```sh
dotnet run -c Release --project src/DotNetProve -- out/self/DotNetProve.dll \
    --mutate-contracts --only World::ArgumentEnd --widths 32,64
```

Look at the individual callers. `SplitArgs` needs the range bound.
`ArgumentBoundary` also needs the separator and leading-comma rules.

### What does the runtime test cover?

Runtime checks compare the actual output with a linear search and the original split loop
on all 299,593 strings of length zero through six over `a/.,<>[]`. They also check
512 triples of known arguments, including nested generics, array ranks, empty arguments,
compiler-generated names and Unicode.

## IL decoding

### What if the prover reads 8 as 7?

The IL instruction `ldc.i4.8` puts 8 on the stack. Its opcode carries the
value, so there are no operand bytes to read. Both the interpreter and the
mutation pass ask [`ImplicitInt`](../src/DotNetProve.Core/InstructionStream.fs)
for that value.

In a temporary build we changed the helper and its contract to give 7 for
this instruction. The helper still proved its own contract. The altered
prover then proved a false claim. Given `Prove.Assume(x == 8)`, it accepted
`return x == 7;` because it had read the assumption as `x == 7`.
The normal prover returned the counterexample `x = 8`.

Two independent checks expose that mistake.

* [`MutationLiteral`](../tests/self/CallerProofs.cs) checks the decoded value
  against the opcode's distance from `ldc.i4.0`. The normal prover rejected
  the faulty helper's result for opcode `0x1e` at 16, 32 and 64 bits.
* [`CountsBytes`](../tests/mutation/Rules.cs) counts complete bytes in an
  unsigned bit count. The implementation divides by 8 and the spec shifts
  right by 3. For 45 bits both give 5. The faulty build divided by 7 and
  got 6, so the spec failed before mutation testing even began.

Prove `CountsBytes`, then ask DotNetProve to try other divisors in `WholeBytes`.

```sh
dotnet build tests/mutation -c Release -o out/mutation
dotnet run -c Release --project src/DotNetProve -- out/mutation/Mutation.dll \
    --only CountsBytes --widths 16,32,64
dotnet run -c Release --project src/DotNetProve -- out/mutation/Mutation.dll \
    --mutate --only WholeBytes --widths 16,32,64
```

The normal build proves `CountsBytes` with divisor 8. During mutation
testing DotNetProve replaces 8 with 7, 9 and 16 in separate runs.
The shift in `CountsBytes` stays at 3. Each modified calculation disagrees
with the shift for at least one input, so all three mutations are
`killed` at each width.

### Where does a switch jump?

Suppose a `switch` starts at byte 1 and has two cases. The opcode takes one
byte and the count takes four, so the first table entry starts at byte 6.
Both four-byte displacements use byte 14 as their base. In a 15-byte body
with an instruction at byte 0 and a `ret` at byte 14, the readers agree as follows.

| Displacement | Destination | Valid branch | Forward-only fold |
| ---: | ---: | --- | --- |
| −14 | 0 | Yes | Reject the backward edge |
| 0 | 14 | Yes | Accept the edge |
| 1 | 15 | No, past the body | Reject the edge |

[`SwitchTable`](../tests/self/CallerProofs.cs) checks that the validator,
starting at byte 1, and the table reader, starting at byte 6, compute the
same end. It also checks the size against the available bytes before
multiplication can wrap. `FoldEdge` checks the forward restriction.
The [runtime test](../tests/self/DecoderChecks.cs) decodes the actual bytes
and checks that each accepted destination starts an instruction.

### What else does the decoder check?

[IlRules](../src/DotNetProve.Core/IlRules.fs) compares named instructions with
numeric encodings for branch behavior, call stack effects, receiver depth,
load and store widths and the instruction sets allowed in summaries. Runtime
checks also use the .NET opcode names to determine integer load widths,
signedness and promotion independently of those encodings.

[BlockRules](../src/DotNetProve.Core/BlockRules.fs) uses the branch kind to
distinguish a test on one value from a comparison of two values.
[ExecutionRules](../src/DotNetProve.Core/ExecutionRules.fs) classifies
the comparison operator. The caller proof checks that every two-value
branch selects a recognized operator.

[DecodeRules](../src/DotNetProve.Core/DecodeRules.fs) checks fixed operand widths
against a separate numeric encoding table. The [IL reader](../src/DotNetProve.Core/IlDecoder.fs)
uses the [stream checks](../src/DotNetProve.Core/InstructionStream.fs) before
consuming operands and validating branch targets. The symbolic tests cover
the pure rules. The prover cannot construct a by-reference `BlobReader`
input, so [runtime tests](../tests/self/DecoderChecks.cs) exercise the
reader on real method bodies and malformed byte streams.
[IlOperands](../src/DotNetProve.Core/IlOperands.fs) checks argument and
local indices, switch sizes and instruction ends. The switch size includes
the count and every displacement. The end of a complete instruction must advance
the reader without passing the end of the method.
[`BranchTarget`](../src/DotNetProve.Core/ControlFlow.fs) measures relative jumps
from the end of the instruction, including the entire table for a switch.
The switch size, instruction end and branch target helpers return −1 for
invalid results and use wider arithmetic in their contracts to catch overflow.

#### Faults caught by the tests

In temporary copies, both widths rejected a four-byte operand for `ldc.i8`,
rejection of the largest representable switch, rejection of an exact fit at the
end of a body and acceptance of a jump to the first byte past the body.

The [runtime checks](../tests/self/DecoderChecks.cs) compare widths with
`System.Reflection.Emit.OpCodes` and try truncated instructions and malformed
destinations. Before scanning each method for side effects, the CLI checks the
stream and requires explicit jumps to land on instruction starts, including the
first prefix of a chain. This scan is runtime-tested. The first four proofs cover its
arithmetic. They leave metadata tokens, stack effects and prefix legality unchecked.

#### Bounds before analysis

Five more contracts cover the slots used by array scans, loop recognition and
F# tail-call induction. `ArgumentLoad` recognizes a direct read. `ArgumentIndex`
also includes stores and address loads. `LocalIndex` identifies all three forms
of access, while `LoadsLocal` and `StoresLocal` exclude address loads. The
contracts compare named opcodes with their numeric encodings and distinguish
implicit slots 0 through 3 from explicit unsigned operands.

Before analysis the decoder checks each slot against the declared counts,
including the receiver of an instance method. Runtime tests check the reader
offset and both sides of each slot boundary, with operands up to 65535. A
temporary build with a wrong argument offset, a missing argument address load,
a wrong local store offset, a misclassified local address load and a missing
long store broke all five contracts at both widths. The proofs cover the slot
calculations. Signature parsing, reader movement and the consumers' control
flow remain outside the contracts.

## Memory layout and bounds

[StorageLimits](../src/DotNetProve.Core/StorageLimits.fs) checks reference sizes,
headers, array and string limits and simultaneous list buffers. Given room
for a fixed number of elements, the growth limit must fit both buffers
and the next count must exceed the available space.

For example, a 32-bit CLR list of four-byte elements may have to double
its capacity. At 357,913,939 elements the old and new buffers plus two
12-byte headers need 4,294,967,292 bytes. One more element would require
4,294,967,304 bytes. [The list tests](../tests/array-limits/LiveStorage.cs)
exercise both sides of that boundary. The [runtime checks](../tests/self/CallerTests.cs)
use `BigInteger` to count bytes independently, including cases where the new
buffer is capped at the maximum array length.

### How many bytes does a reference occupy?

The prover stores a string ID in four bytes of symbolic memory. A list or
array on the target stores a pointer to the string. The two sizes happen
to agree at 32 bits, so a test at that width alone can miss a sizing mistake.

| Element | Logical bytes | 16-bit target | 32-bit target | 64-bit target |
| --- | ---: | ---: | ---: | ---: |
| String ID | 4 | 2 | 4 | 8 |
| Class with two `long` fields and a presence byte | 17 | 2 | 4 | 8 |
| Inline `int` | 4 | 4 | 4 | 4 |

[`SequenceStride`](../src/DotNetProve.Core/StorageLayout.fs) selects the physical
size from the element kind. Its proof requires the `ReferenceBytes` guarantee.
With the annotated assembly built above, run

```sh
dotnet run -c Release --project src/DotNetProve -- out/self/DotNetProve.Core.dll \
    --mutate-contracts --only DotNetProve.Core.StorageLayout::ReferenceBytes --widths 16,32,64
```

Each width should report `required` for `SequenceStride`. The proof takes
the element kind as input. The [allocation tests](../tests/array-limits/LiveStorage.cs)
exercise the engine paths that supply it. In the 16-bit model, a list with
capacity for 32,767 string references fits in 65,534 bytes. The next slot
would take the payload to 65,536 bytes. The same boundary applies to a
pair of live arrays holding class and string references.

The input bound matters too. `MissingStringInput` asks whether the length of
an input string array can never be 32,767. It must fail with that length.
Using the four-byte ID size would exclude this valid input and allow a false
proof.

### Can a smaller array limit hide a counterexample?

Take a 32-bit CLR array of class records. Each reference occupies four
bytes, and the model reserves 12 bytes for the array header. The largest
count that fits is `(4,294,967,295 - 12) / 4`, rounded down to 1,073,741,820.
This checks the target address space. It makes no promise about free memory.

The [array tests](../tests/array-limits/ArrayLimits.cs) exercise both sides
of that boundary symbolically, without allocating a large array.

| Check | Expected result on the 32-bit model |
| --- | --- |
| `LastRowInput` claims the length can never be 1,073,741,820. | Refuted by exactly that length. |
| `LastRowAllocation` creates that many references to large records. | Proved. |
| `NextRowAllocation` creates one more reference to small records. | Refuted because the array exceeds the address space. |

In a temporary build we used the symbolic row size for the array slot.
The large record cost 17 bytes and the small one cost two. The first
claim then falsely proved, the valid allocation failed and the oversized
allocation passed. [`RecordStorage`](../tests/self/CallerProofs.cs) caught
the change even when we changed the helper's contract to match.

`ArrayLimit` previously guaranteed only an upper bound on narrow targets.
That would allow a limit of zero. Its new guarantee gives the exact limit
for pointer-sized slots. `ArrayCapacity` checks whether each candidate
length fits using multiplication and addition, independently of the
division used to compute the limit. To check all three guarantees, run the
mutation command against `out/self/DotNetProve.dll`, which contains
`ArrayCapacity`, with `--only DotNetProve.Core.StorageLayout::ArrayLimit`.

### Which bits does a store write?

[`StoreMem` and `Span.Fill`](../src/DotNetProve/Program.cs) share the code
that prepares a word and extracts its bytes. Numeric list updates use
`StoreMem` too. For a 32-bit value, consider two store sizes.

| Bytes written | Prepared width | Last byte extracted |
| ---: | ---: | --- |
| 2 | 32 bits | Bits 8 through 15 |
| 8 | 64 bits | Bits 56 through 63 |

The two-byte store keeps the original word and writes its low two bytes.
The eight-byte store first extends the word with zeros. The decimal path
packs the value into 128 bits separately.

[`StoreByteFits`](../tests/self/CallerProofs.cs) checks an arbitrary byte
index `i` in a store. It requires the inclusive endpoints to be `8*i` and
`8*i + 7`, with the high endpoint strictly below the prepared width. It
also checks that the width is exactly the larger of the input width and
the number of bits being written. A zero-byte store needs no extraction.

Run the contract mutation command above with `--only DotNetProve.Core.NumericModel::StoreWidth`.
Both guarantees are required. One rules out a word too short to hold the
source or the store. The other rules out unnecessary widening. For example,
63 bits would make bit 63 invalid in the second row. A width of 65 would
fit the byte but violate the exact-width requirement.

The arithmetic proof relies on the engine passing the right index to the
helpers. The [array and span test](../tests/csharp/SpanMembers.cs) and
[list test](../tests/csharp/Lists.cs) check what a read returns after the
write. In a temporary build, copying the previous byte in place of the last
one broke `StoreAndFillAllBytes` for `0x8000000000000000`.

### Can a string round trip hide a byte-order bug?

Consider `"Aλ"`. In the prover's UTF-16 memory model the bytes are
`41 00 BB 03`. The literal writer can omit the zero at offset 1 because
the memory starts at zero. Omitting the byte at offset 3 would turn
`λ` (U+03BB) into `»` (U+00BB).

Swapping both the writer and reader can make a round trip pass while
leaving the bytes in the wrong order. [`LiteralUnit`](../tests/self/CallerProofs.cs)
checks each byte against the original code unit before decoding it.
The [runtime test](../tests/self/CallerTests.cs) uses .NET's
`BinaryPrimitives.WriteUInt16LittleEndian` as an independent reference
for all 65,536 code units. In a temporary build we swapped both operations
and changed their contracts to match. The helpers still proved, but
`LiteralUnit` failed at 16, 32 and 64 bits.

The [replay examples](../tests/replay/Specs.cs) show why the unit matters.
A string preview holds 16 UTF-16 code units. The emoji 😀 occupies two.

| Input | Code units | Replay |
| --- | ---: | --- |
| `12345678901234😀` | 16 | The entire input fits and replay confirms the counterexample. |
| `123456789012345😀` | 17 | The preview ends after the high surrogate. Replay skips the incomplete input. |

Try `--only DotNetProve.Core.TextMemory::StoredBytes` in the contract mutation command.
This limit applies to the symbolic bytes of a constructed string. At
length 64 the prover records all 128 bytes. At 65 it retains the length
without enumerating bytes. The exact rule is required by the caller and
already implies the separate 128-byte cap.

### Memory ranges

[MemoryRanges](../src/DotNetProve.Core/MemoryRanges.fs) covers four concrete calculations.

- `FieldEnd` appends a byte-aligned field to the logical layout only when its
  ending bit offset fits in an `int`. This layout packs fields without CLR padding.
- `ByteOffset` widens an unsigned index before multiplying by a supported element
  width. The contract checks each width against a shift.
- `FitsRegion` checks that a half-open byte range fits, including the empty range
  at the end. Its contract requires the sum to stay within the region without wrapping.
- `DecimalOverlap` checks intersecting 16-byte writes, including addresses that
  wrap modulo 2⁶⁴ in the SMT memory model. The decimal load optimization may
  skip an earlier write only if the regions are disjoint.

Two F# helpers rely on `FitsRegion`.
[`FitsSection`](../src/DotNetProve.Core/InitializerRules.fs) widens both
addresses before subtracting the section start from the data address to
check the file-backed range. [`InBounds`](../src/DotNetProve.Core/ByteRanges.fs)
rejects negative lengths before checking a memory read. Removing the
no-wrap guarantee breaks both caller proofs at 32 and 64 bits.

[Runtime checks](../tests/self/MemoryChecks.cs) use `BigInteger` and explicit
sets of addresses as independent references. At both widths, temporary mutations
that rejected a legal final field, multiplied in 32 bits, omitted the size check
or missed one byte of overlap all broke their contracts.

[Allocation tests](../tests/array-limits/ArrayLimits.cs) read IL without allocating
the arrays. They cover element count limits, widening a copy, string references
and the 32-bit address limit. The suite repeats the enum checks without the
referenced assembly and checks a 65,536-byte payload in 16-bit mode.
[Live storage tests](../tests/array-limits/LiveStorage.cs) cover simultaneous
arrays, aliasing, intervening allocations and the 32-bit list growth threshold.
[ZeroCore tests](../tests/zero/ArrayLimits.cs) distinguish input bounds from
the conservative limit on fresh allocations.
The arithmetic proofs cover the concrete helpers.
The symbolic expressions, allocation model and callers still need separate review.

## Numeric conversions

### Can the expected value share the same bug?

`-1L` and `ulong.MaxValue` have the same 64 bits, all ones. Converting
them to decimal should give −1 and 18,446,744,073,709,551,615 respectively.
How would you check the second result?

The obvious comparison is `Convert.ToDecimal(unsigned) == 18446744073709551615m`.
In this build the C# compiler constructs the literal with `Decimal(UInt64)`.
Both sides use the prover's rule for unsigned input. When we deliberately
treated that input as signed, the comparison still passed. Both sides gave −1.

[`DecimalSourceSign`](../tests/conversions/IntegerCasts.cs) builds the expected
value independently with `new decimal(-1, -1, 0, false, 0)`. The first two
arguments set all 64 low bits of the coefficient. The high word is zero,
the sign is positive and the scale is zero. This version caught the fault
at all three widths. So did the [`DecimalSource` caller check](../tests/self/CallerProofs.cs),
even when we changed the helper's contract to match the faulty implementation.

Try the same approach at the edge of a valid range. Pair an input that
should succeed with one that should fail.

| Operation | Valid input | First invalid input above the range |
| --- | --- | --- |
| `checked((byte)x)` for a `double` | `255.75` truncates to 255. Even `-0.75` truncates to zero. | `256.0` overflows. |
| `Math.Round(x, digits)` for a `decimal` | 28 digits preserve every representable value. | 29 digits throw `ArgumentOutOfRangeException`. |

Run the conversion examples at all three widths.

```sh
dotnet build tests/conversions -c Release -o out/conversions
dotnet run -c Release --project src/DotNetProve -- out/conversions/Specs.dll \
    --only DecimalSourceSign --widths 16,32,64
```

Replace `DecimalSourceSign` with `CheckedByteWindow` or `FullDecimalScale`
to check the valid inputs. For `PastByteWindow` and `PastDecimalScale`,
look for an expected counterexample.

### When do 16 bits become 32?

Consider two array loads on a 16-bit target. Both read two bytes. The
next instruction sees different operands.

| Array element | Load | Stack width | Example |
| --- | --- | ---: | --- |
| `ushort` | `ldelem.u2` | 32 | Zero minus one gives −1. |
| `nint` | `ldelem.i` | 16 | Adding 32,767 to itself overflows in checked arithmetic. |

[`ShortDifference` and `NativeArraySum`](../tests/conversions/IntegerCasts.cs)
exercise these cases. The first load zero-extends the value before signed
`Int32` subtraction. The second keeps the target's native width. Try both
checks by changing the method name after `--only` in the command above.

`NativeArraySum` expects overflow at each width. At 16 bits the input is
32,767. A temporary build that promoted native loads to 32 bits falsely
proved the addition safe. In a separate build, treating a promoted
`ushort` as unsigned arithmetic reported an overflow on zero minus one.

The opposite problem occurs in `NarrowThenPromote`. Converting the
`int` value 256 to `byte` discards the high bit. Returning the result as
`int` restores the stack width but the value is now zero. The
[`NarrowingCheck` proof](../tests/self/CallerProofs.cs) checks the
conversion against the destination's storage width.

### Why can all three load guarantees be preserved?

Use `--mutate-contracts --only DotNetProve.Core.ScalarLayout::LoadWidth`
on `out/self/DotNetProve.dll` to check the two C# callers.
One guarantee gives the stack width directly from the opcode. Another
derives it from the storage width and the promotion rule. Either one
also implies the third guarantee that the stack is wide enough.
The scan removes one clause at a time, so each omission leaves enough
information for both caller proofs. Changing both exact guarantees and
the implementation to promote native loads together broke `IntegerLoad`.

### How does the prover check a conversion?

[IntegerConversions](../src/DotNetProve.Core/IntegerConversions.fs) checks the destination
width, signedness, checked source interpretation and stack width against numeric
IL encodings. A checked `.un` conversion reads an unsigned input even when its
destination is signed. A short result is promoted to 32 bits on the evaluation
stack, while a native result retains the target's pointer width.

The endpoint contracts cover signed and unsigned widths from 1 through 64.
Floating-point and decimal conversions form the exclusive upper bound by adding
one to the maximum in `BigInteger` arithmetic. This includes 2⁶⁴ for `ulong`.
[ResizeWord](../src/DotNetProve.Core/ConstantBits.fs) checks which low bits survive a
constant conversion, when the sign bit is replicated and that no bits remain
above the target width.

The [runtime checks](../tests/self/ConversionChecks.cs) compare every opcode
value through 0xffff with the runtime's instruction names at native widths
16, 32 and 64. They check range endpoints and constant resizing against
`BigInteger`. The [conversion specs](../tests/conversions/IntegerCasts.cs)
exercise the compiled IL at all three widths, including the signed and unsigned
64-bit boundaries. The contracts cover the concrete helpers. The symbolic
overflow test, rounding and IL dispatch still rely on the interpreter.

In a temporary build, both native widths rejected all seven changes to the
implementations. These changed an 8-bit destination to 16 bits, swapped signed
and unsigned destinations, missed the first checked `.un` opcode, left a short
on the stack, shifted the signed minimum one bit too far, swapped the maxima,
and reversed the choice between sign and zero extension.

## Findings from the trials

| Issue | Finding | Treatment in this trial |
| --- | --- | --- |
| [#49](https://github.com/OnurGumus/DotNetProve/issues/49) | An unrelated static initializer blocks a pure helper | Keep the production arithmetic in a separate class. |
| [#50](https://github.com/OnurGumus/DotNetProve/issues/50) | Character search lacked a model | Model the first match or absence in the requested suffix, with null and range checks. |
| [#51](https://github.com/OnurGumus/DotNetProve/issues/51) | The string receiver diagnostic hid the unsupported call | Include the member signature in the diagnostic. |
| [#52](https://github.com/OnurGumus/DotNetProve/issues/52) | The splitter needed a local `List<string>` builder | Model a fresh list, its count and elements, and independent `ToArray` snapshots. |
| [#53](https://github.com/OnurGumus/DotNetProve/issues/53) | The splitter needed a string array result | Model fresh arrays and the lengths of inputs and contracted results. |
| [#54](https://github.com/OnurGumus/DotNetProve/issues/54) | A compiler-generated switch prevents loop analysis | Move the character pattern into a helper. |
| [#55](https://github.com/OnurGumus/DotNetProve/issues/55) | Read-only string getters were rejected in annotated loops | Accept framework length and index reads and retain their safety checks. |
| [#58](https://github.com/OnurGumus/DotNetProve/issues/58) | The CLI function shadowed the annotation type | Rename the CLI function to `ProveMethod`. |
| [#59](https://github.com/OnurGumus/DotNetProve/issues/59) | Four repeated index reads led to a solver timeout | Pass the character to the pattern helper once. |
| [#60](https://github.com/OnurGumus/DotNetProve/issues/60) | Character search inside a quantified predicate needs a separate result for each index | Refuse this case until the model can express that dependency. |
| [#61](https://github.com/OnurGumus/DotNetProve/issues/61) | An unconditional back edge prevents loop induction | Give the splitter an explicit condition that includes a final empty slice. |
| [#62](https://github.com/OnurGumus/DotNetProve/issues/62) | The loop checker rejected `List<T>.Count` | Allow the framework getter on modelled lists. |
| [#63](https://github.com/OnurGumus/DotNetProve/issues/63) | `ForAll` skips string elements selected by the predicate index | Carry the id, length and characters through each predicate instance. |
| [#64](https://github.com/OnurGumus/DotNetProve/issues/64) | Predicate analysis treated a list index read as a possible write | Recognize the framework string list indexer and count getter. |
| [#65](https://github.com/OnurGumus/DotNetProve/issues/65) | Storing a variable-length slice lost its text | Relate the stored characters to the source over the slice's full length. |
| [#66](https://github.com/OnurGumus/DotNetProve/issues/66) | Checking character and part indices together slowed the solver | Try witness indices first and keep all instances for the quantified retry. |
| [#68](https://github.com/OnurGumus/DotNetProve/issues/68) | Distinct string classes can contain the same text | Compare every byte when a quantified predicate compares two stored strings of equal length. |
| [#69](https://github.com/OnurGumus/DotNetProve/issues/69) | String array metadata could reuse a scalar parameter name | Use a separate prefix for string array input symbols. |
| [#70](https://github.com/OnurGumus/DotNetProve/issues/70) | A switch in `Ensures` created a temporary local the prover rejected | Put the encoding table in a proof-only helper. |
| [#71](https://github.com/OnurGumus/DotNetProve/issues/71) | The reader could not resolve an `ILOpCode` local | Switch on an integer and cast the opcode constants. |
| [#73](https://github.com/OnurGumus/DotNetProve/issues/73) | A counterexample printed the array length and a scalar with the same name | Label the length as `a.Length` and omit it when the array is null. |
| [#74](https://github.com/OnurGumus/DotNetProve/issues/74) | Truncated opcodes, operands and switch tables caused unhandled exceptions | Check instruction bounds before reading operands and report invalid IL. |
| [#75](https://github.com/OnurGumus/DotNetProve/issues/75) | Unknown opcodes defaulted to zero operand bytes | Reject undefined opcodes before looking up widths. |
| [#76](https://github.com/OnurGumus/DotNetProve/issues/76) | Branches could target the middle of an instruction | Record valid starts and check branch and switch destinations against them. |
| [#77](https://github.com/OnurGumus/DotNetProve/issues/77) | Multiplying a switch count by four could wrap | Check the maximum count before multiplying. |
| [#82](https://github.com/OnurGumus/DotNetProve/issues/82) | An unrelated replay callback was selected for invariant checking | Discover captured writers only when some loaded assembly declares an object invariant. |
| [#83](https://github.com/OnurGumus/DotNetProve/issues/83) | Numeric arrays could exceed the runtime element count | Check new arrays against `Array.MaxLength`. |
| [#84](https://github.com/OnurGumus/DotNetProve/issues/84) | An array payload could occupy the entire 32-bit address space | Check payloads after widening the element count. |
| [#85](https://github.com/OnurGumus/DotNetProve/issues/85) | A logical field layout could overflow an `int` bit width | Refuse layouts before the first unrepresentable field. |
| [#87](https://github.com/OnurGumus/DotNetProve/issues/87) | A callback helper could mutate a captured object whose type was erased | Refuse calls with unknown effects and check the callback for every invariant consumer. |
| [#88](https://github.com/OnurGumus/DotNetProve/issues/88) | Constructors could hide the same writes | Include `newobj` in the refusal and exercise both native widths. |
| [#89](https://github.com/OnurGumus/DotNetProve/issues/89) | List storage could exceed the native address limit | Check the minimum backing array size at construction, growth and copying. |
| [#90](https://github.com/OnurGumus/DotNetProve/issues/90) | A final instruction with a fallthrough path could crash the interpreter | Require a terminal instruction before scanning the body. |
| [#92](https://github.com/OnurGumus/DotNetProve/issues/92) | Captures typed as a base class or interface could hide invariant writes | Scan the callback when the field's runtime type can vary. |
| [#93](https://github.com/OnurGumus/DotNetProve/issues/93) | An async callback could schedule another state machine that writes through a capture | Restrict the scheduling exception to the current generated state machine. |
| [#94](https://github.com/OnurGumus/DotNetProve/issues/94) | A near-limit array could leave no room for its header | Reserve at least three 32-bit words for a CLR vector. |
| [#95](https://github.com/OnurGumus/DotNetProve/issues/95) | A symbolic array could exceed the runtime length limit | Bound input vectors consistently, including aliases, field arrays and string arrays. |
| [#96](https://github.com/OnurGumus/DotNetProve/issues/96) | Several live arrays can exceed the address space together | Count distinct fresh arrays observed to survive other allocations in the same invocation. |
| [#97](https://github.com/OnurGumus/DotNetProve/issues/97) | List growth may temporarily require two backing arrays | Check 32-bit input list growth with a full buffer and capped doubling. |
| [#99](https://github.com/OnurGumus/DotNetProve/issues/99) | A direct callback receiver could hide a derived type | Inspect unsealed receivers as well as fields. |
| [#100](https://github.com/OnurGumus/DotNetProve/issues/100) | Missing interface metadata could hide a captured writer | Treat unresolved reference types as open. |
| [#101](https://github.com/OnurGumus/DotNetProve/issues/101) | Generic null checks on string arrays reported boxing allocations | Preserve the original reference for IL `box`. |
| [#102](https://github.com/OnurGumus/DotNetProve/issues/102) | A global class named `Object` could mask an erased capture | Check the primitive signature before looking up the user type. |
| [#103](https://github.com/OnurGumus/DotNetProve/issues/103) | Payload and header together could reach exactly 2³² bytes | Require the total minimum size to fit a native unsigned integer. |
| [#106](https://github.com/OnurGumus/DotNetProve/issues/106) | An invalid body diagnostic could name multiple constructors | Include the method token, declaring type and signature. |
| [#107](https://github.com/OnurGumus/DotNetProve/issues/107) | A reference array's logical row width can differ from the size of a pointer | Use native pointer width for the physical limits on inputs, aliases and allocations. |
| [#108](https://github.com/OnurGumus/DotNetProve/issues/108) | A struct's logical size may omit padding or a declared size | Skip new nonempty 32-bit arrays with unknown element stride and keep the count bound on inputs. |
| [#109](https://github.com/OnurGumus/DotNetProve/issues/109) | A user-defined field type could be mistaken for a primitive inside a record array | Refuse ambiguous scalar field names before using the layout. |
| [#110](https://github.com/OnurGumus/DotNetProve/issues/110) | Duplicate enum definitions could supply the wrong element width | Refuse conflicting definitions for elements and fields. |
| [#111](https://github.com/OnurGumus/DotNetProve/issues/111) | Shortening an enum name could select an unrelated record layout | Resolve enum storage by full name before shortening primitive names. |
| [#112](https://github.com/OnurGumus/DotNetProve/issues/112) | An unloaded dependency could borrow a local enum's width | Compare the reference scope with the defining assembly. |
| [#113](https://github.com/OnurGumus/DotNetProve/issues/113) | The 16-bit mode accepted impossible allocations | Check the payload against the native unsigned limit. |
| [#114](https://github.com/OnurGumus/DotNetProve/issues/114) | A signed conversion could produce a negative managed length on 16-bit targets | Require each length read to fit a signed native integer in that mode. |
| [#116](https://github.com/OnurGumus/DotNetProve/issues/116) | Four-byte symbolic string IDs overstated the cost of 16-bit list storage | Use the native reference width for growth and copies. |
| [#117](https://github.com/OnurGumus/DotNetProve/issues/117) | An impossible input list count could fail a valid copy | Apply the backing array limit wherever the list count is read. |
| [#118](https://github.com/OnurGumus/DotNetProve/issues/118) | Without CoreLib, an external enum could acquire a primitive's width | Check the reference scope even when no definition was loaded. |
| [#119](https://github.com/OnurGumus/DotNetProve/issues/119) | An unresolved scalar's width could hide an allocation branch | Check reference scope for scalar inputs as well as fields. |
| [#120](https://github.com/OnurGumus/DotNetProve/issues/120) | A global enum could narrow an ordinary primitive parameter | Refuse ambiguous primitive names before selecting enum storage. |
| [#121](https://github.com/OnurGumus/DotNetProve/issues/121) | Optimized F# reductions and scans bypassed the signed length check | Apply the same length obligation when a loop summary consumes a length read. |
| [#122](https://github.com/OnurGumus/DotNetProve/issues/122) | F# can leave a length read inside a library call | Check array folds and predicates even when the compiler does not inline them. |
| [#123](https://github.com/OnurGumus/DotNetProve/issues/123) | LINQ summaries could hide a signed length conversion | Check the managed length before summarizing an array query. |
| [#124](https://github.com/OnurGumus/DotNetProve/issues/124) | A span constructed from an array could bypass the signed length check | Guard non-null array conversions and leave native spans unrestricted by that check. |
| [#125](https://github.com/OnurGumus/DotNetProve/issues/125) | A ZeroCore byte-array copy can exceed the host count bound | Keep the wider input range and test the conservative allocation warning. |
| [#126](https://github.com/OnurGumus/DotNetProve/issues/126) | An unsigned assembly with a framework name could supply an enum with a different width | Check framework identity before borrowing primitive widths. |
| [#128](https://github.com/OnurGumus/DotNetProve/issues/128) | A checked cast could report a false return after throwing | Keep the overflow check and follow only successful conversions to the next instruction. |
| [#130](https://github.com/OnurGumus/DotNetProve/issues/130) | A throwing LINQ predicate could also report a false return | Check the reached element for overflow and require each visited predicate to return before continuing the scan or its caller. |
| [#131](https://github.com/OnurGumus/DotNetProve/issues/131) | Undeclared arguments and locals could crash analysis | Validate slot indices before inspecting method bodies for effects. |
| [#133](https://github.com/OnurGumus/DotNetProve/issues/133) | Tests with explicit counts bypassed signature parsing | Exercise generic and local slot boundaries in generated assemblies. |
| [#135](https://github.com/OnurGumus/DotNetProve/issues/135) | A read-only nested LINQ predicate was reported as a write | Identify nested `Any` and `All` predicates and keep skipping them until their effects can be checked. |
| [#137](https://github.com/OnurGumus/DotNetProve/issues/137) | A checked cast in an eager F# list filter could throw and still let the caller return false | Continue after a match or a miss and stop at the first overflow. |
| [#139](https://github.com/OnurGumus/DotNetProve/issues/139) | Some constant array initializers use `ldtoken` | Use the verified `ByteOffset` and `FitsRegion` helpers to check the size and source range before copying the bytes. |
| [#140](https://github.com/OnurGumus/DotNetProve/issues/140) | A checked conversion from `double` to `byte` in `All` timed out on two elements | Expand short scans of known length in order and check each conversion only if the scan reaches it. |
| [#141](https://github.com/OnurGumus/DotNetProve/issues/141) | A checked cast prevented recognition of an optimized F# predicate over a filtered list | Accept checked conversions in the existing loop shape and check each selected element. |
| [#142](https://github.com/OnurGumus/DotNetProve/issues/142) | A native integer literal in an optimized predicate can add an unchecked `conv.u` | The prover still skips this loop shape. |
| [#143](https://github.com/OnurGumus/DotNetProve/issues/143) | An initializer could have a data location even when .NET rejects its field | Require the field's `HasFieldRVA` flag and test inconsistent metadata on a temporary assembly. |
| [#145](https://github.com/OnurGumus/DotNetProve/issues/145) | Enum array literals can use the same initializer call | Skip the copy until the prover can establish the enum's physical storage type. |
