# Two-pointer proofs

Four problems that scan with two positions and never go back. That makes them
fast, and it raises the question each proof has to settle: how do we know that
nothing we skipped was better?

Each walkthrough links the C# and F# solutions, their proofs and the tests. To
run one, [set up the repository](index.md#run-a-proof) once.

- [283. Move Zeroes](move-zeroes.md): track the final position of each nonzero value, including duplicates.
- [392. Is Subsequence](is-subsequence.md): compare the earliest match with a table of all reachable prefixes.
- [11. Container With Most Water](container-with-most-water.md): prove that each discarded pair is already beaten or tied.
- [1679. Max Number of K-Sum Pairs](max-number-of-k-sum-pairs.md): use partner frequencies to prove that every increase in the pair count is optimal.
