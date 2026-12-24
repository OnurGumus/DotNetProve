# Checking 16 additional algorithms

These [implementations](Algorithms.cs) and [specifications](Proof.cs) were
written after the [18 development cases](../Validation/README.md) passed.
We chose the tasks by hand with knowledge of the supported features.
Four deliberately vary the comparisons in existing search families. The
other twelve test different loops, structures and arithmetic. This measures
transfer to this selection. It cannot estimate success on arbitrary C# code.

## Follow-up after extending node induction

The [latest run](nodes.md) proved all 16 originals and refuted all 16
mutations at both widths. The two remaining cases from the previous run
now have proofs for every allowed input. The algorithms, specs, mutations,
runtime harness and time limits are unchanged. This is a regression result
after tuning. The [first run](cases.md) remains the baseline for transfer.

- [Suffix reversal](../../../docs/topics/linked-lists.md#reordering-chain-segments)
  took 146 ms at each width. The faulty implementation loses the second
  node of a two-node chain when reconnecting the reversed part.
- [Tree membership](../../../docs/topics/binary-trees.md#searching-an-unordered-tree)
  took 136 ms at each width. The faulty implementation searches the left
  child twice. A root with key −1 and only a right child with key 0
  exposes the error when searching for 0. No key ordering was assumed.

These are single-run check times. The prover SHA-256 was
`5c103864b30615d37d84a81abfed9a4e1639dba155efb400500e5c24108223ae`.

## Follow-up after extending scan inference

The [follow-up report](scans.md) records **14 of 16** cases fully
resolved at both widths, up from 10. We used these four cases while
changing the prover. Only the [first run](cases.md) measures transfer
to this set before tuning. All source hashes, runtime checks and time
limits stayed the same.

| Original | First run | Follow-up 32-bit | Follow-up 64-bit |
| --- | --- | ---: | ---: |
| LastZero | Budget expired | 485 ms | 477 ms |
| Palindrome | Budget expired | 2,081 ms | 1,621 ms |
| CommonPrefix | Unroll limit | 561 ms | 566 ms |
| AllEven | Unroll limit | 396 ms | 396 ms |

These are single-run check times. All four originals proved, and all four
mutations produced false returns from entry. The [inference](../../../docs/topics/loops.md#read-only-array-searches)
checks the branch predicate over the prefix, suffix or mirrored pairs
already visited. It needs no ordering assumption for these cases.

The prover still skipped the original `ReverseTail` and both builds of
`ContainsTree`. These skips gave that run a nonzero exit status.
The follow-up used prover SHA-256
`e5844b568f8921554797e37d616bcc5d2b2f9a0b9b12a6f94f4e0d8c19de1849`.

## First-run results

[First-run verdicts and witnesses](cases.md) agree at both widths. The
prover fully resolved **10 of 16** cases. It proved 10 originals and
refuted 12 mutations. No mutation proved.

| Group | Cases | Originals proved | Mutations refuted | Both |
| --- | ---: | ---: | ---: | ---: |
| Variants of array searches | 4 | 4 | 4 | 4 |
| Other array loops | 4 | 0 | 1 | 0 |
| Linked structures | 4 | 2 | 3 | 2 |
| Integer arithmetic | 4 | 4 | 4 | 4 |

The four search variants change the adjacent comparison, minimum tie
direction, input sort order and local extremum. They all transferred.
The six unresolved originals point to three different limits.

- `LastZero` and `Palindrome` exhausted the proof budget on both builds.
  Each width spent over 39.5 seconds in solver calls while unrolling.
- `CommonPrefix` and `AllEven` reached the 160-round unrolling limit.
  The raw CLI reports a refutation when an execution can continue past
  that limit. That alone leaves the functional result open. The reporting
  script labels it **unroll limit**. The faulty `AllEven` also had a
  separate false return at each width, which counts as a refutation.
- `ReverseTail` writes links while walking the suffix. The segment checker
  expected a read-only walk first. It still found a two-node failure in
  the mutation. The tree checker skipped both versions of `ContainsTree`,
  which searches both children without a search-tree ordering assumption.

Independent replay passed all 73,270 checks on the original build and found
20,716 failures across all 16 mutations. For example, the faulty common
prefix counts one equal element for `[-1]` and `[0]`. Its proof check
never established that failure.

## Method

We fixed the [inputs](sources.json) before running the checkout prover.
Each method has [one local mutation](mutations.json). Both builds use the
same spec. The proof inputs have no test-size bounds, and the algorithms
have no proof markers. Each task needs a proof of the original and a
counterexample to the mutation at **both** native integer widths. An
inconclusive induction, an expired budget or a missing width leaves the
task open. Runtime failures alone earn no credit.

The first run used the same Release binary as the development cases
(SHA-256 `9b679b8aaeb9a91e5e1b6b4ea903a61502a75d03eb671ee7946f9971431511f3`),
.NET SDK 11.0.100 targeting .NET 10 and Z3 5.5.0 on macOS arm64. Each build
of each case ran in a fresh process, with two cases at a time, two jobs,
a three-second solver query timeout, a 40-second proof budget shared by
both widths and a 45-second process limit.

## Claims and runtime checks

- Arrays are non-null and may be empty. The adjacent repeat is the second
  index of the first equal pair. Minimum ties go to the last index. The
  descending cut counts elements strictly above the key in a nonincreasing
  array. A valley is any weak local minimum. A missing index returns -1.
  The remaining cases check the last zero, symmetry, exact common prefix
  length and whether every value is even. The prefix inputs can alias.
- Chains are acyclic and may be empty. Compare returned node identities
  in order all the way to null. Removing the head specifies only the
  returned chain. Tree membership allows all finite binary trees without
  sharing, including repeated keys and unordered trees. Assume sufficient
  stack and successful allocations.
- Integer inputs range over all signed 32-bit values. Check mean rounded
  toward negative infinity, unsigned absolute distance, intersection of
  half-open intervals (empty when end is at or below start), and clamping
  with unordered endpoints.

[Runtime tests](Replay.cs) enumerate arrays over −1, 0 and 1 through length
seven, pairs through length four including shared arrays, chains through
length 64 and every tree with keys 0 or 1 through six nodes. Arithmetic
uses all combinations of nine values including both integer extremes.
The runtime harness calls implementations directly.

## Reproduce

The [input manifest](sources.json) includes a [documentation-only change
to the shared annotations](../Transfer/README.md#reproduce) since the first run.

From the repository root with Z3 on PATH or its absolute path in `Z3`,
run the following commands. Run the summary even when evaluation exits 1.
The runner returns a nonzero status if any case is unresolved or incorrect.

```sh
dotnet build src/DotNetProve -c Release
python3 examples/algorithms/Validation/evaluate.py --holdout
python3 examples/algorithms/Validation/summary.py --holdout
```

Inspect `Holdout/results/cases.md` for both verdicts and phase timings.
The ignored `results/` directory also contains raw JSON and the run
environment. Keep the first run separate from any later tuning.
