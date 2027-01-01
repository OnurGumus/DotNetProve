# 1143. Longest Common Subsequence

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · [Problem](https://leetcode.com/problems/longest-common-subsequence/)

In `"abc"` and `"ac"` the common subsequence `"ac"` has length 2. Matching characters extend a diagonal by one.

<!-- paired source -->

[C# solution](../../examples/algorithms/LongestSubsequence/Solution.cs) · [C# proof](../../examples/algorithms/LongestSubsequence/Proof.cs) · [F# solution](../../examples/algorithms/LongestSubsequence/Solution.fs) · [F# proof](../../examples/algorithms/LongestSubsequence/Proof.fs) · [Runtime tests](../../examples/algorithms/LongestSubsequence/Program.cs)

## What the proof covers

- **Claim** (`LongestSubsequenceTable`): The answer equals the longest common subsequence length for the two complete strings.
- **Inputs**: Two strings of up to 1,000 characters each. Empty strings and arbitrary UTF-16 code units also work.
- **How it checks**: A table over prefix pairs matches equal final characters or takes the better single-prefix deletion.
- **Keep in mind**: A subsequence can have gaps. The proof gives the length without reconstructing a sequence.

## How the proof works

For `abcde` and `ace`, the matching final e extends a common subsequence of the shorter prefixes. With unequal final characters at least one must be dropped. Save the old diagonal before updating the row. On a mismatch the answer must equal one neighbor and be at least as large as both.

For every pair of binary strings through length five, the runtime test enumerates subsequences by choosing positions, intersects the two sets and measures the longest shared string.

`BestSubsequence` checks the choice at a cell. `LongestSubsequenceTable` compares the public method with a table over every pair of prefixes through length 1,000, including empty prefixes. Both edges start at zero. Each cell is bounded by the shorter prefix length, so the reference bound of 1,000 covers every input.

Before each update the overwritten columns agree with the new row, the untouched columns agree with the previous row and the saved diagonal is the previous value one column to the left. The specification requires that the final result is the entry for both complete strings.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example LongestSubsequence
```

## Try a mistake

Add two for a match. A single shared letter then counts twice.

The edit must refute `BestSubsequence` in both languages at 32 and 64 bits.

```sh
dotnet prove example LongestSubsequence --mistake
```

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
