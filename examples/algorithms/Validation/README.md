# Checking the verifier against faulty implementations

The [18 worked projects](../README.md) exercise supported features. This separate
evaluation asks how the prover handles 14 additional tasks and four familiar
controls. Each [implementation](Algorithms.cs) has one [independent spec](Proof.cs).
The [mutation script](mutate.py) makes [one edit per method](mutations.json)
in a generated copy. Both builds use identical specs and input domains.

## Results

The [case report](cases.md) includes both native integer widths, the first
runtime witness for every faulty version and separate assisted experiments.
Count each task once. The two widths agreed on all completed checks.

| Group | Tasks | Proved original and refuted mutation | Skipped both | Timed out both |
| --- | ---: | ---: | ---: | ---: |
| Fresh list and tree tasks | 8 | 8 | 0 | 0 |
| Array searches | 4 | 4 | 0 | 0 |
| Integer arithmetic | 2 | 2 | 0 | 0 |
| Heap controls | 4 | 4 | 0 | 0 |

The prover verified all 18 original methods and refuted all 18 mutations
at both widths. Each counterexample came from an execution starting at
the input. No scored check timed out or skipped. We used these cases
while developing the prover, so this result cannot estimate success
on unseen code. See the [separate first run on 16 additional algorithms](../Holdout/README.md).

[Replay.cs](Replay.cs) checks both builds independently on 59,090 inputs each.
All original cases passed. Every mutation failed on some input, with 36,147
failures in total. Runtime success is finite evidence. The proof inputs have
no test-size limit. The runtime harness calls the implementations directly,
without evaluating proof markers.

## What changed during development

The initial run proved the four controls and two arithmetic tasks. All eight
fresh heap tasks skipped. The array processes exceeded the wall limit.
Seven changes improved the result without editing the algorithms or specs.

1. Keeping the original snapshot across local assignments made both reversal
   specs prove and reject the same faulty two-node result. Both spellings of
   tree mirroring also agree. See [syntax.py](syntax.py).
2. Segment reasoning proved rotation and insertion sort. Dropping the old
   head fails on a two-node rotation. Reversing the comparison fails on
   keys `[1, 0]`.
3. Indexed snapshots proved the middle-node walk. Starting the fast cursor
   one node ahead selects the earlier middle on even lengths. Two different
   nodes with equal values `[-1, -1]` suffice to expose the error.
4. [Array loop inference](../../../docs/topics/loops.md#read-only-array-searches)
   replaced repeated unrolling with induction over a prefix or a shrinking
   interval. All four original searches proved and all four faulty versions
   failed from their actual entry states at both widths. The runner requires
   those results on every full run.
5. [Ordered tree proofs](../../../docs/topics/binary-trees.md#searching-and-inserting-keys)
   check membership during search and strict ordering and set equality
   after insertion. On a tree containing only `0`, the faulty search
   misses `0` and the faulty insertion returns two copies.
6. [Captured node selectors](../../../docs/topics/linked-lists.md#adjacent-nodes-and-stable-groups)
   describe adjacent pairs and stable groups. The faulty exchange loses
   the order of the second pair on a four-node chain. The faulty partition
   leaves `[0, -1]` unchanged at pivot `0`.
7. [Preorder traversal](../../../docs/topics/binary-trees.md#flattening-a-tree-in-preorder)
   checks the saved iterator order against the resulting chain. A root
   with a left child and a right grandchild through that child exposes
   the overwritten link.

The [assisted experiment](assisted.py) inserts explicit invariants and
decreasing measures in separate copies. These explicit annotations take
precedence over automatic inference. First descent and weak peak prove.
For their mutations, the solver found failures under the supplied loop
invariants. The report marks these unconfirmed because the loop states
might be unreachable. The annotated maximum captures a changing variable
and skips. The annotated lower bound leaves quantified steps
unknown. These separate results are excluded from the table. The scored
algorithms contain zero proof annotations.

## Input domains

Include null heads and roots, finite acyclic chains and finite trees with
unique paths. BST inputs have strictly increasing in-order keys. Search
checks membership. Insertion checks strict ordering and the entire resulting
key set, including duplicate requests. Flattening checks preorder reference
identity and null left links. Sorting preserves the input nodes and permits
either order on ties. Stable partition uses a strict less-than split. Middle
selects the later node on even lengths. Its snapshot count is a mathematical
length. Each parent owns its child list. The move control assumes legal
transfers with the destination index measured after removal. Heap proofs
assume sufficient stack and successful allocations.

Arrays are non-null and may be empty. Only lower bound assumes sorted input.
A descent is strict, maximum ties select the last index and a peak may equal
a neighbor. Arithmetic specs use all signed 32-bit values.

Runtime checks include every sequence over −1, 0 and 1 through length seven,
extreme integers and every binary tree shape through seven nodes. Tree
witness strings use preorder, with `x` for a node and `.` for null.
Reference comparisons distinguish equal-valued nodes.

## Reproduce the experiment

On macOS or Linux with Python 3.9+, .NET 10 or newer and Z3 on PATH, run
from the repository root. If using `Z3`, give an absolute path. The recorded
experiment used Z3 5.5.0 and the .NET 11 SDK targeting .NET 10.

```sh
dotnet build src/DotNetProve -c Release
cd examples/algorithms/Validation
python3 test_reporting.py
python3 evaluate.py --quick
python3 syntax.py
python3 assisted.py
python3 summary.py
```

The quick run executes all runtime checks and omits the four slow array
proofs. For the complete table run `python3 evaluate.py` without `--quick`
and run `python3 summary.py` again. Generated reports and tool and source
hashes go into the ignored `results/` directory. The runner uses fresh
processes per case, two concurrent cases and `--widths 32,64 --jobs 2
--timeout 3 --budget 40000 --report json`. Set `QUERY_SECONDS` for each Z3
query and `CASE_SECONDS` for the process limit (default 45 seconds).
The runner reserves 20% of the process limit, up to five seconds, for
cancellation and writing the report. If the process reaches the outer
limit, the runner requests a partial report and allows three more seconds
before killing the process group.

Run `python3 summary.py` even after a nonzero exit. The summary keeps each
width visible, including any completed result returned beside an unfinished
check. It distinguishes an expired CLI budget, a process timeout, a missing
width, a skip, an unrolling limit and a solver unknown. The unresolved checks table includes
the original message and [per-check timing](../../../docs/reference/reports.md#investigating-slow-checks).
The checked-in table omits machine-specific timings.

A path past the unrolling limit only establishes that a loop can run
longer. The summary keeps it unresolved unless the check also reports a
concrete failure of the spec. The raw CLI verdicts remain in the JSON.

The runner requires a proof for each selected original and a refutation
for each mutation at both widths. A missing verdict, expired budget, process
error, skip, unknown answer or counterexample under an invariant fails the run.
