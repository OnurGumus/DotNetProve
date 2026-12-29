# LeetCode proofs

How do you prove a solution works for every allowed input? Pick a problem from
[LeetCode 75](study-plan.md) and choose C# or F#. Each walkthrough links
both implementations and their independent proof files.

**71 of 75 problems have machine-checked proofs of the stated public behavior.**
All 75 have walkthroughs. In the four below, a written argument or an
exhaustive runtime check connects the verified steps to the public result.

| Problem | Evidence | What remains outside the automated proof |
| --- | --- | --- |
| [394. Decode String](proof-steps.md#decode-string) | Composed | The stack handles every valid nesting of blocks. |
| [399. Evaluate Division](proof-steps.md#evaluate-division) | Composed | The search finds a path when one exists and rounds the complete ratio correctly. |
| [17. Letter Combinations](proof-steps.md#letter-combinations-of-a-phone-number) | Exhaustive | The traversal emits every valid spelling exactly once. |
| [216. Combination Sum III](proof-steps.md#combination-sum-iii) | Exhaustive | The search emits every feasible subset exactly once. |

[Read the verdicts](#read-the-results) · [Check the assumptions](#check-the-assumptions) · [Browse the study plan](study-plan.md)

## Check the assumptions

Compare the [F# House Robber solution](../../examples/algorithms/HouseRobber/Solution.fs)
with its [F# proof](../../examples/algorithms/HouseRobber/Proof.fs).
The solution keeps two totals. The proof builds a table so it can check
any legal selection and reconstruct one that earns the reported payout.
The [C# proof](../../examples/algorithms/HouseRobber/Proof.cs) checks the same two claims.

Each walkthrough puts five details next to the proof files.

| Field | What to check |
| --- | --- |
| **Inputs** | Compare the bounds with the linked problem. Look for extra requirements such as [distinct grid rows](proof-steps.md#rotting-oranges). |
| **Checked** | Read the result comparison. Does it check the public call, a helper, or only one step? |
| **Model** | Identify the reference calculation and any library behavior the proof relies on. |
| **Limit** | Look for a change that would invalidate the argument, such as [removing the answer bound](proof-steps.md#unique-paths). |
| **Mutation** | See which deliberate fault the automated suite targets, which exercise you can try, or where the suite has no case. |

For House Robber the caller supplies 1–100 amounts between 0 and 400.
The Boolean selection in `UpperBound` belongs to the proof. It ranges over
**every** legal choice. For `[4, 7, 4]`, choosing the end houses forces
the answer to be at least 8. If an assumption excluded that choice,
the comparison with the selected sum alone would allow 7. The separate
table assertion would still catch the mistake. Check the
[strength of each claim](../topics/spec-strength.md) on its own.

Unless stated otherwise, the examples assume ordinary sequential execution,
non-null arrays and strings, successful allocation and enough stack for
recursion. String positions count UTF-16 code units. A tree has no cycles
or shared children. The checks rely on the prover’s [model of .NET](../support.md).
They make no general claim about running time, memory consumption or invalid inputs.

## Choose a first proof

Start with [Reverse Linked List](reverse-linked-list.md) to check the order and identity of the returned nodes.
For a more involved example, [House Robber](house-robber.md) shows how to prove
that a maximum is both achievable and unbeatable.

For loops, compare [Kids With Candies](kids-with-the-greatest-number-of-candies.md#infer-a-correct-prefix),
where the prover derives the entire prefix property, with
[House Robber](house-robber.md#check-the-loop), where the prover connects
two rolling totals to a reference table built in the proof. In
[Close Strings](determine-if-two-strings-are-close.md#check-both-answers)
the proof uses `AsSpan().Count` first on characters and then on the
resulting integer counts.

## Explore the proofs

The table below introduces 27 examples. [Proving a solution in steps](proof-steps.md)
covers the other 48, including [binary search](proof-steps.md#binary-search),
[dynamic programming](proof-steps.md#one-dimensional-dynamic-programming)
and [monotonic stacks](proof-steps.md#monotonic-stacks). Try the [binary search
tree lookup](proof-steps.md#search-in-a-binary-search-tree) to see how checking
the returned reference catches a bug that a membership test would miss.
The [study plan](study-plan.md) lists the verification method for each problem.

| Problem | What you learn | Result |
| --- | --- | --- |
| [1768. Merge Strings Alternately](merge-strings-alternately.md) | Verify every character in the buffer and the returned string. | Proved |
| [1071. Greatest Common Divisor of Strings](greatest-common-divisor-of-strings.md) | Prove a block works and no longer one does. | Proved |
| [1431. Kids With the Greatest Number of Candies](kids-with-the-greatest-number-of-candies.md) | Check a maximum against every child's count, including ties. | Proved |
| [605. Can Place Flowers](can-place-flowers.md) | Show that no legal planting overtakes a greedy one. | Proved |
| [345. Reverse Vowels of a String](reverse-vowels-of-a-string.md) | Match vowel occurrences by counting from opposite ends. | Proved |
| [151. Reverse Words in a String](reverse-words-in-a-string.md) | Calculate each word's destination by counting characters and word starts. | Proved |
| [238. Product of Array Except Self](product-of-array-except-self.md) | Compare 32-bit multiplication with the exact product. | Proved |
| [334. Increasing Triplet Subsequence](increasing-triplet-subsequence.md) | Keep a witness when a new minimum appears. | Proved |
| [443. String Compression](string-compression.md) | Prove in-place writes preserve the unread suffix. | Proved |
| [283. Move Zeroes](move-zeroes.md) | Track the final position of each nonzero value, including duplicates. | Proved |
| [392. Is Subsequence](is-subsequence.md) | Compare the earliest match with a table of all reachable prefixes. | Proved |
| [11. Container With Most Water](container-with-most-water.md) | Prove that each discarded pair is already beaten or tied. | Proved |
| [1679. Max Number of K-Sum Pairs](max-number-of-k-sum-pairs.md) | Use partner frequencies to prove that every increase in the pair count is optimal. | Proved |
| [643. Maximum Average Subarray I](maximum-average-subarray-i.md) | Compose Windows, Sum and Max to verify the rounded mean. | Proved |
| [1456. Maximum Number of Vowels in a Substring of Given Length](maximum-number-of-vowels-in-a-substring-of-given-length.md) | Track which vowel enters and which leaves, even for tied windows. | Proved |
| [1004. Max Consecutive Ones III](max-consecutive-ones-iii.md) | Preserve a winning interval when the current one exceeds its budget. | Proved |
| [1493. Longest Subarray of 1's After Deleting One Element](longest-subarray-of-1s-after-deleting-one-element.md) | Restore the deleted position and rule out every longer run. | Proved |
| [1732. Find the Highest Altitude](find-the-highest-altitude.md) | Include the empty prefix and identify a point that reaches the peak. | Proved |
| [724. Find Pivot Index](find-pivot-index.md) | Prove that a balanced index is the first one and justify returning −1. | Proved |
| [2215. Find the Difference of Two Arrays](find-the-difference-of-two-arrays.md) | Infer presence tables and prove uniqueness from increasing output values. | Proved |
| [1207. Unique Number of Occurrences](unique-number-of-occurrences.md) | Use a pair of values to explain every frequency collision. | Proved |
| [1657. Determine if Two Strings Are Close](determine-if-two-strings-are-close.md) | Connect the allowed swaps to letter sets and frequency counts. | Proved |
| [2352. Equal Row and Column Pairs](equal-row-and-column-pairs.md) | Prove a nested count by checking one arbitrary pair and the row boundaries. | Proved |
| [206. Reverse Linked List](reverse-linked-list.md) | Save the original nodes before changing any links. | Proved |
| [450. Delete Node in a BST](delete-node-in-a-bst.md) | Describe every acceptable answer when many tree shapes are valid. | Proved |
| [198. House Robber](house-robber.md) | Compare against every legal choice and reconstruct one winner. | Proved |
| [208. Implement Trie](implement-trie.md) | Check a data structure across a sequence of calls. | Proved |

[Browse all 75 problems by topic](study-plan.md) · [How these examples improved the prover](prover-gaps.md)

## Run a proof

From a checkout of [DotNetProve](https://github.com/OnurGumus/DotNetProve), use
Python 3.9+, the .NET 10 SDK or newer and [Z3](../cli.md#run-from-source)
on your PATH or in the `Z3` environment variable.

```sh
python3 examples/algorithms/check.py ReverseList
python3 examples/algorithms/check.py --fsharp ReverseList
```

Look for both lines in each run.

```text
Checked identity, order, payloads and null termination on 518 reversals.
ReverseList proved at 32, 64 bits — ReversesNodes
```

The first line comes from `Program.cs` running concrete examples. The second
comes from DotNetProve checking `Proof.cs` or `Proof.fs` against the corresponding
compiled solution. The widths refer to the native integer size. An `int`
remains 32 bits in both languages.

The full collection commands below are strict. They stop at the first
unresolved check. Use the [study plan](study-plan.md) to select a project
by verdict. For example, append `Tribonacci FindPeak` to either command.

## Run the F# collection

```sh
python3 examples/algorithms/check.py --fsharp
```

The [F# project](../../examples/algorithms/FSharp/LeetCode.fsproj) puts each
solution in its own namespace. The runner compiles the same `Program.cs`
against each language, checks that the proof names match, and requires a
proved verdict for every method at each width. A missing or skipped check fails the run.

## Run the C# collection

Run the same 75 problems with the C# implementations.

```sh
python3 examples/algorithms/check.py --leetcode
```

To run one topic, pass project names to either command. For example, the
[stack examples](proof-steps.md#stacks) use `RemoveStars`, `AsteroidCollision`
and `DecodeString`. A successful run verifies the named checks. Read each
walkthrough for the part of the problem they cover.

## Check a deliberate fault

After running both collections on the originals, run the
[mutation checks](../../examples/algorithms/check-steps.py) from the repository root.

```sh
python3 -B examples/algorithms/check-steps.py
```

The script edits temporary copies of the 30 solutions marked **Automated**
and leaves the specs unchanged. Each listed
check must refute the edit in both languages at both widths. A skip or
timeout fails the run. A walkthrough exercise or separate C# regression
is outside that script. Rejecting one edit establishes sensitivity to that
fault only.

## Read the results

- **Proved** means the checks cover the stated public behavior and passed at
  both widths. Read each page for the exact guarantees and resource assumptions.
- **Composed** combines machine-checked steps with a written argument for
  the whole algorithm. For example, [Decode String](proof-steps.md#decode-string)
  checks the digit update, buffer size and block copies. The written
  argument explains how the stack of frames handles nested repetitions.
  Changes to the surrounding code can invalidate this argument while the
  named checks still pass.
- **Exhaustive** adds a separate oracle over every legal input to the
  machine-checked steps. See [Combination Sum III](proof-steps.md#combination-sum-iii).
  This verifies the public output on the host runtime.
- **Partial** means a smaller claim passed and the full argument is still open.
  See [how a partial proof became complete](prover-gaps.md#string-construction).
- **Open** means a required check is missing, skipped, unsupported or timed out.
  A concrete counterexample instead refutes a claim. Keep the input so you can replay it.

The [study plan](https://leetcode.com/studyplan/leetcode-75/) supplies the problems.
These verdicts describe local DotNetProve checks. They make no claim about online judge submissions.
