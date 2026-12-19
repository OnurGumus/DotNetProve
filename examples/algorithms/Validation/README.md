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
| Fresh list and tree tasks | 8 | 3 | 5 | 0 |
| Array searches | 4 | 0 | 0 | 4 |
| Integer arithmetic | 2 | 2 | 0 | 0 |
| Heap controls | 4 | 4 | 0 | 0 |

No faulty method proved. Nine faulty methods remain unresolved. These cases
were deliberately selected to challenge the prover and cannot estimate the
success rate for other .NET applications.

[Replay.cs](Replay.cs) checks both builds independently on 59,090 inputs each.
All original cases passed. Every mutation failed on some input, with 36,147
failures in total. Runtime success is finite evidence. The proof inputs have
no test-size limit. The runtime harness calls the implementations directly,
without evaluating proof markers.

## What changed during development

The initial run proved the four controls and two arithmetic tasks. All eight
fresh heap tasks skipped. The array processes exceeded the wall limit.
Three changes improved the result without editing the algorithms or specs.

1. Keeping the original snapshot across local assignments made both reversal
   specs prove and reject the same faulty two-node result. Both spellings of
   tree mirroring also agree. See [syntax.py](syntax.py).
2. Segment reasoning proved rotation and insertion sort. Dropping the old
   head fails on a two-node rotation. Reversing the comparison fails on
   keys `[1, 0]`.
3. Indexed snapshots proved the middle-node walk. Starting the fast cursor
   one node ahead selects the earlier middle on even lengths. Two different
   nodes with equal values `[-1, -1]` suffice to expose the error.

Pair swapping, stable partition, BST search, BST insertion and flattening
remain skipped. General recursive heap verification remains open.

The [assisted experiment](assisted.py) inserts explicit invariants and
decreasing measures in separate copies. First descent and weak peak then
prove and the corresponding mutations are refuted. Rightmost maximum
remains skipped and lower bound remains unknown. These results are excluded
from the table. The unassisted algorithms contain zero proof annotations.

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
--timeout 3 --report json`. Override `QUERY_SECONDS` or `CASE_SECONDS` to
change the solver budget or 45-second process limit.

A missing verdict, a proved mutation, a refuted original or a regression
in a previously proved pair makes the runner exit nonzero. In the full run
the eight array invocations timed out before returning a verdict, so run
the summary even after a nonzero exit. Inspect skipped and unknown checks
separately. The table is a snapshot of this experiment.
