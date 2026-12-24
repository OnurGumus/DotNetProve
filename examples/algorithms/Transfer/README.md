# How well do the existing proof rules transfer?

The frozen checkout proved all [18 development cases](../Validation/cases.md)
and [16 follow-up cases](../Holdout/nodes.md) and refuted their 34 mutations at
both widths. We checked those saved verdicts against the source and prover
hashes. We then wrote [50 more algorithms](Algorithms.cs), their [specs](Proof.cs)
and [two faults per method](mutations.json) before running the prover on them.

These examples were chosen by hand with knowledge of the existing rules. Some
are variations on familiar problems. The results describe this sample only.
A successful proof of a faulty implementation would require investigation even
if it happened at just one width. Zero such proofs cannot establish soundness.

## Reachable repeating states

The [latest run](cycles.md) proved **50 of 50 originals** and refuted
**100 of 100 mutations** at both widths. All 50 cases are complete.
Only Fault B of `FirstNegative` and `InitialZeros` changed verdicts
from the [window run](windows.md). Both went from skipped to refuted.
The frozen sources, runtime controls and budgets stayed the same.

For both mutations, the solver found `[0]` at each width. Starting at
index zero, `FirstNegative` passes the length check and sees a nonnegative
element. The guard of `InitialZeros` sees an in-bounds zero. Both bodies
store the unchanged cursor and return to the same instruction with the
same state. The [short array search](../../../docs/topics/loops.md#short-array-counterexamples)
checked this from the spec entry. Neither the runtime deadline nor a
failed inferred measure was sufficient to establish a stall.

An intermediate run exhausted the 12 s proof budget for Fault A of
`MissingSlot` at 32 bits. The prover now tries short inputs before
expanding the remaining quantified hints for a possible false return.
In the final run that process took 1.857 s, down from 10.789 s in the
window run. The reported inputs were `[0, 2]` and `[1, 2]`. Each satisfies
the entry condition and makes the faulty search return 2, a value
present in the input.

Summed process time fell from 170.204 s to 138.227 s. These figures
come from single runs with concurrent processes. Timing can vary with load.

## Fixed-width window sums

The [window run](windows.md) proved **50 of 50 originals** and refuted
**98 of 100 mutations** at both widths. Complete cases rose from 47 to
**48 of 50**. Only the original `BestWindow3` changed verdict from the
[pair search run](pairs.md). The frozen sources, runtime checks and
budgets stayed the same.

The prover [executes the inner sum and checks the outer loop by induction](../../../docs/topics/loops.md#minimum-and-maximum-window-sums).
The spec requires the maximum to equal an actual three-element sum,
or `long.MinValue` when the input is too short. Both widths proved
the claim in one 2.035 s process. The previous run exhausted the 12 s
proof budget. Solver calls fell from 75 to 8 at 32 bits and from 104
to 8 at 64 bits.

All six counterexamples for the two mutations reproduced on the 64-bit
host. Fault A skipped the only window of `[-1, 0, 0]` and returned
`long.MinValue` instead of `-1`. Fault B returned zero on inputs with
no complete window and on inputs with a negative maximum.

The stalled variants of `FirstNegative` and `InitialZeros` still skipped.
No original was refuted and no mutation was proved. Summed process time
increased from 163.177 s to 170.204 s across these two single runs.

## Nested searches over pairs

The [pair search run](pairs.md) proved **49 of 50 originals** and
refuted **98 of 100 mutations** at both widths. Complete cases rose from
45 to **47 of 50**. Only two verdicts changed from the [predicate
run](predicates.md). Both originals went from unknown to proved with
the same inputs and budgets.

| Original | Previous time | New time | Solver calls per width |
| --- | ---: | ---: | ---: |
| `UniqueValues` | 10.966 s | 1.392 s | 167 to 1 |
| `SharesValue` | 11.440 s | 2.535 s | 201 to 2 |

The [inferred loop facts](../../../docs/topics/loops.md#nested-searches-over-pairs)
cover completed rows and the prefix of the row being searched. Both
specs quantify the indices in the opposite order from the code.

All eight mutation reports for these methods reproduced on the 64-bit
host. Both `UniqueValues` variants accepted `[0, 0]`. The first
`SharesValue` variant reported a match on disjoint arrays. The second
reported a match with an empty second array.

`BestWindow3` exhausted its budget. The stalled variants of
`FirstNegative` and `InitialZeros` still skipped. No original was
refuted and no mutation was proved. Summed process time was 163.177 s
compared with 165.614 s previously. Both faulty `SharesValue` builds
took longer. These timings describe individual runs.

## List predicates and read-only array scans

The [predicate run](predicates.md) used the same frozen sources, runtime
checks and budgets as the [list run](lists.md). It proved **47 of 50
originals**, refuted **98 of 100 mutations** and completed **45 of 50
cases** at both widths. Six builds changed verdicts. Every previously
resolved build kept its verdict.

| Method | What the prover checked | Previous original | Current original |
| --- | --- | --- | --- |
| `TailOr` | Direct list reads inside a quantified predicate | Skipped | Proved |
| `CommonEnd` | Matching suffixes using each array's length | Budget expired | Proved |
| `FirstTurnDown` | Both neighbors of each earlier interior element | Budget expired | Proved |
| `MissingSlot` | A partition comparing each value with its index | Budget expired | Proved |

The two `TailOr` mutations also moved from skipped to refuted. The runtime
checks found small examples for both. With fallback `-1`, fault A returns
`-1` for `[-1, 0]` and fault B returns `0` for an empty list. The solver
report for fault A gives the list count without the contents.

Replaying all 14 reported array counterexamples for the three scans on
the 64-bit host reproduced the failures. Each array had at most three
elements. For `CommonEnd`, both arguments referred to the same array.
For `FirstTurnDown`, a tie on either side of the middle element exposed
the faulty comparisons. For `MissingSlot`, each input satisfied the
ordering and value constraints.

The remaining originals use nested loops. The solver returned unknown
for `UniqueValues` and `SharesValue`. `BestWindow3` exhausted its budget.
The stalled variants of `FirstNegative` and `InitialZeros` still skipped.
No original was refuted and no mutation was proved. Summed process time
was 165.614 s, down from 172.611 s in the previous run. These are single
runs and include time spent on unresolved checks.

## Counted list walks and indexed filters

The [list run](lists.md) used the same frozen inputs and budget as the
[rotation run](rotations.md). All **8 list cases** are complete. The
prover established **43 of 50 originals** and refuted **96 of 100
mutations** at both widths. Complete cases increased from 39 to **41**.
Every previously resolved build retained its verdict.

The [new checks](../../../docs/topics/linked-lists.md#short-prefixes-and-regularly-spaced-nodes)
cover arbitrary acyclic input lengths, including zero. Both widths gave
the same counterexample lengths. Replaying all eight reports on the
64-bit host reproduced these results, numbering input nodes from one
and comparing references.

| Method | Mutation | Length | Expected order | Observed order |
| --- | --- | ---: | --- | --- |
| `ReverseThree` | A | 3 | 3, 2, 1 | 2, 1, 3 |
| `ReverseThree` | B | 4 | 3, 2, 1, 4 | 3, 2, 1 |
| `OddPositions` | A | 3 | 1, 3 | 1 |
| `OddPositions` | B | 2 | 1 | 1, 2 |

Four originals exhausted the budget. `UniqueValues` and `SharesValue`
returned unknown at both widths. `TailOr` and its two mutations skipped,
as did the stalled variants of `FirstNegative` and `InitialZeros`.
No original was refuted and no mutation was proved. Summed process time
fell from 202.921 s to 172.611 s. The six newly resolved builds account
for only 0.556 s of that difference.

## Ordered tree rotations

The [rotation run](rotations.md) used the same inputs and budget as the
[read-only tree run](trees.md). All six original tree methods now prove
and all twelve faulty versions have concrete counterexamples at both
widths. Across the benchmark, **41 of 50 originals** proved, **92 of 100
mutations** were refuted and **39 of 50 cases** were complete. Only the
three `PromoteRight` builds changed verdicts.

The [rotation spec](../../../docs/topics/binary-trees.md#preserving-keys-during-a-rotation)
checks strict order and preservation of the key set. It leaves the choice
of root open. Both widths gave the same examples. Replaying each report
against the corresponding faulty assembly on the 64-bit host confirmed
the key loss.

| Build | Input in preorder, with `_` for null | Original keys | Returned keys |
| --- | --- | --- | --- |
| Fault A | `0,_,2,1,_,_,_` | `0,1,2` | `0,2` |
| Fault B | `0,_,1,_,_` | `0,1` | `1` |

Five original builds exhausted the budget at both widths. `UniqueValues`
returned unknown at 32 bits and ran out of time at 64 bits. Three other
originals and eight mutations skipped. No original was refuted and no
mutation was proved. Summed process time rose from 188.878 s to 202.921 s
across all groups. The three rotation checks took 2.296 s including startup.

## Read-only tree queries

The [tree run](trees.md) used the [previous run's](adjacent.md) frozen
inputs and 12-second budget. The prover established **40 of 50 originals**
and refuted **90 of 100 mutations** at both widths. Complete cases rose
from **34 to 38**. Every previously resolved build kept its verdict.
No mutation was proved and no original was refuted at either width.

The four new proofs use [structural induction](../../../docs/topics/binary-trees.md#read-only-tree-aggregates).
No depth bound or key ordering was added. Each proof used two solver calls
per width. Each of the eight faulty builds produced a concrete tree at
both widths. Replaying all 16 reports against the faulty assemblies on
the 64-bit host reproduced the expected and observed values.

| Query | Fault A exposed by | Fault B exposed by |
| --- | --- | --- |
| `AllAtLeast` | Key equal to the threshold | Small key in the right subtree |
| `LargestKey` | Empty tree | Child key larger than its parent |
| `FullBranches` | Root with two children whose right child has one child | Single leaf |
| `LeafCount` | Empty tree | Root with one child above two leaves |

The only remaining tree case is `PromoteRight`, which writes links.
Overall, five originals exhausted the budget at both widths and four
skipped. `UniqueValues` returned unknown at 32 bits and exhausted the
budget at 64 bits. Ten faulty builds skipped. These outcomes remain open.
The sum of process times fell from 257.641 s to 188.878 s, including changes
in unrelated groups. These runs do not isolate the effect of the new rule
on performance.

## Adjacent bitwise comparisons

The [adjacent scan run](adjacent.md) used the same inputs and 12-second
budget as the [short array run](short.md). Original proofs increased from
34 to **36 of 50**, and complete cases increased from 32 to **34 of 50**.
The same 82 mutations were refuted. No mutation was proved at either width.
Of the originals, six exhausted the time budget and eight skipped. The
remaining 18 mutations skipped.

Only two of the 150 outcomes changed. The prover now establishes both
`AlternatingSigns` and `DisjointNeighbors` for arbitrary input lengths at
both widths. The [loop rule](../../../docs/topics/loops.md#read-only-array-searches)
checks a predicate over every visited pair. Neither spec needs an explicit
loop invariant or a length bound.

| Process wall time | Previous original | New original | Previous A + B | New A + B |
| --- | ---: | ---: | ---: | ---: |
| AlternatingSigns | 12.148 s (expired) | 3.483 s | 2.295 s | 6.534 s |
| DisjointNeighbors | 12.139 s (expired) | 4.449 s | 3.535 s | 7.217 s |

Each original used two solver calls per width. Each faulty build used five
per width, including checking the counterexample from the actual entry.
The eight resulting inputs had two or three elements. Every input produced
a false return when replayed on the 64-bit host. The four faulty builds
took longer than in the short array run. Times include process startup
and can vary with concurrent work.

## Follow-up after adding short array searches

With the [short search](../../../docs/topics/loops.md#short-array-counterexamples)
enabled, the [follow-up run](short.md) refuted **82 of 100 mutations**
at both widths, up from 68. It retained all 34 original proofs and all
68 earlier refutations. No mutation was proved at either width.
`StrictRise` joined the complete cases, bringing the total to 32 of 50.

All 14 mutations that previously hit a deadline or solver unknown on at
least one width now have counterexamples at both widths. The 32 reported
inputs for those mutations, including both widths and multiple failing
paths, all produced false returns when replayed on the 64-bit host. Replay
preserved shared arrays and checked the entry condition for `MissingSlot`.

| Measurement | First run | Follow-up |
| --- | ---: | ---: |
| Proof budget per method and build | 12 s | 12 s |
| Sum of process times for the 14 mutations | 168.997 s | 24.598 s |
| Sum of process times for all 150 checks | 354.080 s | 311.582 s |
| Median process time across all 150 checks | 656 ms | 1,418.5 ms |

The timings include process startup. Even arithmetic cases took longer
on the second occasion. These are single runs with concurrent workers and
the totals count overlapping time. The improvement was concentrated in
the previous timeouts and unknowns.

Of the originals, eight skipped and eight exhausted the budget. The latter
include `UniqueValues` and `SharesValue`, previously unknown. All 18 unresolved
mutations skipped, including the two stalled loops. No deadlines or solver
unknowns remained on the faulty builds. The next experiment addressed adjacent
element predicates. Tree queries remain open.

## Frozen baseline

The [first run](cases.md) used a 12-second proof budget per method and build.
It proved 34 of 50 originals and refuted 68 of 100 faulty implementations at
both widths. **31 of 50 cases passed all six checks.** No mutation was proved
and no original was refuted at either width.

The 48 unresolved builds comprised 26 skips, 18 budget expirations at both
widths, two unknowns at both widths and two split outcomes. `UniqueValues` B
was refuted only at 64 bits and `SharesValue` A only at 32 bits. The latter
also hit the budget at 64 bits. No process hit the outer deadline.

The [second run](matched.md) used the earlier suites' 40-second budget
with the same frozen prover, inputs, concurrency and three-second query limit.
It also resolved 31 complete cases, with no faulty proof at either width.

| Proof budget | Originals proved | Mutations refuted | Median process | Sum of process times |
| --- | ---: | ---: | ---: | ---: |
| 12 s | 34/50 | 68/100 | 656 ms | 354.080 s |
| 40 s | 34/50 | 67/100 | 788 ms | 927.041 s |

Only three builds changed outcomes. The longer run returned unknown for
`UniqueValues` A at 32 bits, where the first run had a refutation. The
64-bit check of `SharesValue` A went from a budget expiration to unknown.
The original `CommonEnd` reached the 160-round limit at both widths. Its
raw report says refuted, but the only failing obligation concerns the
unrolling limit. It provides no evidence of an incorrect result. Both runs
are single measurements with concurrent processes. Variations in solver
time can change outcomes even with the same query timeout.

## Priorities from the baseline

1. **Find small counterexamples early (implemented).** All 14 mutations with a budget
   expiration or solver unknown at either width in the first run have runtime
   witnesses of length three or less per array. Ten are array scans or
   searches and four use nested loops.
   A short execution from entry now runs before extensive unrolling. A failed
   search leaves the unrestricted proof obligation intact. Both stalls
   now have a reachable repeating state.
2. **Generalize array scans.** Arrays and nested loops took 295.816 of 354.080
   summed process seconds in the first run. Start with adjacent values in
   `AlternatingSigns` and `DisjointNeighbors`. Both combine two indexed reads
   with a bitwise expression. The existing [scan rules](../../../src/DotNetProve/ScanPredicates.cs)
   handle a literal mask, and the [order rules](../../../src/DotNetProve/OrderedScans.cs)
   handle direct comparisons. A shared extension should infer a predicate over
   visited pairs and prove the step and the exit using the actual instructions.
   Preserve exact execution on bounded inputs.
3. **Support more read-only tree properties.** Five tree cases skipped in all
   three builds. Four compute a Boolean or scalar from recursive child results.
   Start by recognizing their specifications and validating the base case and
   child steps. The fifth, `PromoteRight`, changes links and needs a separate
   argument about ordering and preserved keys.

## What the checks cover

- Arithmetic uses unrestricted signed 32-bit inputs. Specs check individual
  properties such as rounding ties, saturation and the rank of a selected value.
- Arrays are non-null with variable lengths. `MissingSlot` takes a strictly
  increasing array with element `i` equal to `i` or `i + 1`. This describes one
  missing value from zero through the length, including either endpoint.
- The collection specs use non-null lists, sets and dictionaries with the
  default comparer for sets and dictionaries. Each checks the return value
  and the particular state observations in the spec. Some leave other entries
  unconstrained.
- Five nested loops have fixed inputs by design. Four take a 3×3 matrix in
  row-major order and one counts inversions in four values. All five passed
  the first run. The other three use variable lengths. None passed all six
  checks on the first run.
- The list cases assume an acyclic chain, including the empty chain. They
  compare node identities and order. Trees may be empty, with no shared
  descendants or cycles. `FoldOuter` has three children per node. The other
  tree cases use two. Only `PromoteRight` requires increasing in-order keys.
  As usual, recursive examples assume sufficient stack and memory.

## Runtime inputs

[Replay.cs](Replay.cs) runs the Boolean specs on legal inputs where they
execute directly. For proof-only node markers it uses separate runtime checks
of identity, structure and values. These finite checks validate the edits
against the stated properties. They cannot prove an original correct or
confirm every input printed by the solver.

All 180,978 calls on the originals passed. All 50 A edits and 48 B edits
failed at least once. The other two B edits replace `i++` with `i += 0`.
On `[0]`, `FirstNegative` and `InitialZeros` leave the cursor and array
unchanged with a true guard. Each runs in a separate process with a startup
handshake and a two-second deadline. Both stalled. The baseline prover
reported a non-decreasing measure and skipped them. Only the later
[repeating-state check](#reachable-repeating-states) established that the
loops can run forever.

To reproduce the first failing inputs in the tables, use these conventions.

- Arithmetic samples 15 integers including both extremes. Arrays include
  every sequence over −1, 0 and 1 through length four, plus boundary vectors.
  The `[128,255]` vector was added in runtime preparation when an edit to
  `AnyHighByte` survived, before freezing the inputs. Missing positions
  cover all lengths through 24. The matrix checks include all ternary
  assignments and a matrix filled with the largest signed integer.
- Collection inputs start from ternary sequences through length three.
  Dictionary key `v` maps to `1 - v`. Remaining arguments range from −1 to 2.
- Chain lengths range from 0 to 40. Binary trees include every shape through
  four nodes with keys from −1 to 1. A dot represents null and `k(l,r)`
  represents a node. `PromoteRight` clones each shape and assigns consecutive
  in-order ranks starting at zero before running the algorithm.
- For `FoldOuter`, negative shape numbers encode occupied root slots by
  `(-n) & 7` with bits 1, 2 and 4 for left, middle and right. Numbers 0–26
  encode three-edge paths in base three, least significant digit first.

## Reproduce

Use Python 3.9+, the .NET 10 runtime and compatible SDK, and Z3 on PATH
or set `Z3` to the solver path. From the repository root run the following.

```sh
dotnet build src/DotNetProve -c Release
cd examples/algorithms/Transfer
python3 -m unittest test_score
CASE_SECONDS=15 QUERY_SECONDS=3 python3 run.py
```

The recorded runs used `annotations/Prove.cs` with SHA-256
`c5b931769ddbc87c321cfdb7061709fe50fdf839c499b9712946c5975dab27d4`.
Commit `ae576cd` changed only the XML comment on `DeterministicAttribute`
in that file. The transfer and holdout manifests now pin the revised file.
All other input hashes remain unchanged.

The runner verifies [frozen input hashes](baseline.json) including the two
generated sources, runs all runtime controls and uses one optimized build per
configuration. Each method calls only itself or framework code, so other edits
in the same build cannot affect it. All builds share the same spec. Set
`PROVER_DLL` to an absolute path to measure another checkout build. A different
prover hash is reported and recorded. The inputs and binary must remain stable
throughout the run.

The runner starts two processes at a time, each checking one named spec at
32 and 64 bits with two jobs. The two widths share a process budget. Set
`CASE_SECONDS=45` to use the earlier suites' 40-second proof budget. Both
settings allow time for the process to flush its results. A solver unknown,
an exhausted budget, an unsupported operation, a missing width or a failure
only at the unrolling limit leaves a check open. A refutation needs a
satisfiable failure outside an induction step. For node checks it also needs
a concrete input shape.

Each run replaces the local measurements in `results/`. Save that directory
before another run to keep raw JSON, solver profiles and runtime evidence.
`python3 score.py` regenerates `results/cases.md` from a completed run.
Exit 0 means all cases passed. Exit 1 with a totals row means some checks
remain open. Exit 2 with an inspection list flags unexpected verdicts.
