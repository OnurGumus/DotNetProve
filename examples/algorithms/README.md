# Proving algorithms in C# and F#

For the [LeetCode 75 walkthroughs](../../docs/leetcode/index.md), see the [study plan](../../docs/leetcode/study-plan.md), [proof review](../../docs/leetcode/proof-independence.md) and [prover improvements](../../docs/leetcode/prover-gaps.md).

These 90 standalone projects use ordinary C# implementations. Each project has a runtime check in `Program.cs` and a separate specification in `Proof.cs`. The same algorithm runs in both configurations. In the LeetCode examples, result specifications and reference data live in the proof files. The prover infers loop facts from compiled code. The solution signatures stay the same in both builds. For example, the House Robber spec builds a separate reference table. Increasing Triplet uses nested searches in the spec and keeps the solution unchanged.

For measurements with faulty implementations, see the [18 development cases](Validation/README.md), the [16 additional cases](Holdout/README.md) and the [50 new cases with two mutations each](Transfer/README.md).

With the .NET 10 SDK and [DotNetProve](../../docs/leetcode/index.md#run-a-proof),
run a bundled lesson from any directory.

```sh
dotnet prove example --list
dotnet prove example MergeAlternately
dotnet prove example MergeAlternately --mistake
```

The tool builds the C# and F# sources bundled with your version.
For a checkout with a newer command, use
`dotnet run -c Release --project src/DotNetProve -- example MergeAlternately`.

## Check your own changes

To inspect a single project manually, run the following with Z3 on PATH.

```sh
dotnet build src/DotNetProve -c Release
dotnet run --project examples/algorithms/TwoSum -c Release
dotnet build examples/algorithms/TwoSum -c Proof
dotnet src/DotNetProve/bin/Release/net10.0/DotNetProve.dll examples/algorithms/TwoSum/bin/Proof/net10.0/TwoSum.dll --widths 32,64
```

The `Proof` configuration links [this checkout's annotations](../../annotations/Prove.cs) and excludes the runtime harness. The `Release` configuration excludes the specs. Proof markers for nodes, grids and tries throw when executed. See the [proof guide](../../docs/topics/loops.md#dictionary-lookups-in-a-loop) for the induction steps and the [support reference](../../docs/reference/linked-structures.md#linked-node-transformations) for limitations.

## LeetCode examples

The [five levels](../../docs/leetcode/learning-path.md) cover stacks, queues,
linked lists, trees, graphs, grids, selection, binary search, backtracking,
dynamic programming, bits, prefixes, intervals and monotonic stacks.
The [verdicts](../../docs/leetcode/index.md#read-the-results) cover the stated
public behavior. Read the input bounds and model on each page. Both
backtracking examples use finite model checking over every legal input. Each runtime harness exercises
the public solution in both languages.

After `dotnet prove example KidsWithCandies`, try
`dotnet prove example KidsWithCandies --mistake`. Only temporary copies change. For 56 edits, the named checks must refute the
fault in C# and F# at both widths. A skip, timeout or missing width fails
the run. For the other 19, a runtime test requires the exact original
and faulty answers in both languages. The runner never falls back to
runtime tests when a proof fails.

## Repository maintenance

The optional batch scripts use Python 3.9+, the .NET 10 SDK and Z3 on PATH or in `Z3`.
From the repository root, run `python3 examples/algorithms/check.py --leetcode`
for all C# lessons or omit `--leetcode` for all C# projects. The scripts
build the checkout and stop at the first unresolved check.
Run `python3 -B examples/algorithms/check-steps.py` for all 75 edits.
The CLI and scripts share [the exercise definitions](lessons.json).

Run `python3 -B examples/algorithms/check-steps.py --traversals` separately to
check two faulty enumerations and five changes that prevent induction.
The latter save the wrong frame, reverse a ratio incorrectly or break
one of three stages of binary64 arithmetic. For each arithmetic fault the
runner first requires a specific wrong result from the public method.
It then checks the diagnostic from `AllRatios` at both widths. Unsupported
proofs leave the claim open and do not count as refutations.

## F# LeetCode examples

All 75 LeetCode examples include a standalone implementation in `Solution.fs` and
a specification in `Proof.fs`. The [F# project](FSharp/LeetCode.fsproj) includes
only implementations in Release. In Proof it also compiles the
[F# annotations](../../annotations/Prove.fs) and the specifications.

For a bundled example, run `dotnet prove example HouseRobber`.
The optional batch command for just the F# projects in a checkout is
`python3 examples/algorithms/check.py --fsharp`.

The [runtime project](FSharp/Runtime/Runtime.csproj) runs the original
`Program.cs` against the F# type under `LeetCode.<project>`. The verifier
checks the F# assembly independently for each named claim at both widths.
The runner compares the method list with `Proof.cs` so a missing F# claim fails.

## Zero C#

Use the .NET 11 SDK and the Zero SDK with its native compiler package. The runner builds temporary projects with ZeroCSharp.Sdk 0.25.0 by default. Select 0.27.0 for the array reversal in Child Collections.

```sh
python3 examples/algorithms/check.py --zero
python3 examples/algorithms/check.py --zero-proof ReverseList MergeLinks RecursiveLinks
ZERO_SDK_VERSION=0.27.0 python3 examples/algorithms/check.py --zero-proof InvertTree ChildCollections NumberOfIslands
```

`--zero` runs the native tests on the host and checks the compiled `zero03` specs with the SDK's default 64-bit core and 32-bit WebAssembly core. WebAssembly gets a proof check only. Both Zero modes default to Two Sum, Merge Sorted Array, Remove Duplicates, Number of Islands and Trie.

`--zero-proof` excludes the runtime test program, so it also works for specs whose test harness uses .NET-only APIs. Two projects need APIs missing in 0.25.0. `SharedChains` uses `ReferenceEqualityComparer.Instance` in its spec and `ChildCollections` calls `Array.Reverse` in the array implementation.

## [Merge Strings Alternately](https://leetcode.com/problems/merge-strings-alternately/)

[Implementation](MergeAlternately/Solution.cs) · [Spec](MergeAlternately/Proof.cs) · [Runtime checks](MergeAlternately/Program.cs) · [Walkthrough](../../docs/leetcode/merge-strings-alternately.md)

For two strings of 1 through 100 UTF-16 code units, `Buffer` checks the combined length and the character at an arbitrary output position. `MergedString` checks the same rule after `new string(buffer)`. The prover infers the completed prefix from the branches inside the loop. The public check also catches a caller passing the words in reverse order.

## [Greatest Common Divisor of Strings](https://leetcode.com/problems/greatest-common-divisor-of-strings/)

[Implementation](GcdOfStrings/Solution.cs) · [Spec](GcdOfStrings/Proof.cs) · [Runtime checks](GcdOfStrings/Program.cs) · [Walkthrough](../../docs/leetcode/greatest-common-divisor-of-strings.md)

For words of length 1 through 1,000, `DividesBoth` checks that a nonempty answer repeats to form each word. `Longest` compares the answer with every possible valid block. The competing length stays in the spec. DotNetProve infers the completed character comparisons and the lower bound on the descending search. Together the claims also cover words with no common block.

## [Kids With the Greatest Number of Candies](https://leetcode.com/problems/kids-with-the-greatest-number-of-candies/)

[Implementation](KidsWithCandies/Solution.cs) · [Spec](KidsWithCandies/Proof.cs) · [Runtime checks](KidsWithCandies/Program.cs) · [Walkthrough](../../docs/leetcode/kids-with-the-greatest-number-of-candies.md)

`EveryChild` checks the length and every flag through the returned `IList<bool>`. It compares each child's new count with every original count. The proof covers 2 to 100 children with 1 to 100 candies and a bonus of 1 to 50.

## [Can Place Flowers](https://leetcode.com/problems/can-place-flowers/)

[Implementation](CanPlaceFlowers/Solution.cs) · [Spec](CanPlaceFlowers/Proof.cs) · [Runtime checks](CanPlaceFlowers/Program.cs) · [Walkthrough](../../docs/leetcode/can-place-flowers.md)

`FitsExactly` compares the greedy answer with an independent capacity table and checks that its rises give a legal planting. `Unbeatable` proves no legal competitor can exceed that capacity. Together they cover every allowed request for rows of 1 through 20,000 plots.

## [Reverse Vowels of a String](https://leetcode.com/problems/reverse-vowels-of-a-string/)

[Implementation](ReverseVowels/Solution.cs) · [Spec](ReverseVowels/Proof.cs) · [Runtime checks](ReverseVowels/Program.cs) · [Walkthrough](../../docs/leetcode/reverse-vowels-of-a-string.md)

`ReversesOnlyVowels` checks lengths 1 through 300,000. Each non-vowel stays in place. For a vowel at output position `i`, count the vowels before `i`. The source vowel has exactly that many vowels after it. This identifies one occurrence even if letters repeat.

## [Reverse Words in a String](https://leetcode.com/problems/reverse-words-in-a-string/)

[Implementation](ReverseWords/Solution.cs) · [Spec](ReverseWords/Proof.cs) · [Runtime checks](ReverseWords/Program.cs) · [Walkthrough](../../docs/leetcode/reverse-words-in-a-string.md)

`WordPositions` follows any non-space character through the reversal. `LastIndexOf` and `IndexOf` locate its word. An ordinary forward loop counts letters and word starts to its right, which gives the word’s output offset. The prover checks that loop and the solution’s backward scan.

## [Product of Array Except Self](https://leetcode.com/problems/product-of-array-except-self/)

[Implementation](ProductExceptSelf/Solution.cs) · [Spec](ProductExceptSelf/Proof.cs) · [Runtime checks](ProductExceptSelf/Program.cs) · [Walkthrough](../../docs/leetcode/product-of-array-except-self.md)

`EveryProduct` compares any output slot with two independent scans that skip exactly that index. The proof protects the input and covers lengths 2 through 100,000. `ExactWhenRepresentable` connects each 32-bit multiplication to its mathematical result under the problem's bounds.

## [Increasing Triplet Subsequence](https://leetcode.com/problems/increasing-triplet-subsequence/)

[Implementation](IncreasingTriplet/Solution.cs) · [Spec](IncreasingTriplet/Proof.cs) · [Runtime checks](IncreasingTriplet/Program.cs) · [Walkthrough](../../docs/leetcode/increasing-triplet-subsequence.md)

`ExactlyWhenPresent` asks whether some middle position has a smaller value before it and a larger one after it. All signed 32-bit values are allowed in arrays of length 1 through 500,000.

## [String Compression](https://leetcode.com/problems/string-compression/)

[Implementation](StringCompression/Solution.cs) · [Spec](StringCompression/Proof.cs) · [Runtime checks](StringCompression/Program.cs) · [Walkthrough](../../docs/leetcode/string-compression.md)

`EveryRun` checks every maximal run, each digit and the returned prefix length for arrays of 1 through 2,000 characters. A separate read-only scan computes each expected offset. The writer preserves the unread suffix.

## [Move Zeroes](https://leetcode.com/problems/move-zeroes/)

[Implementation](MoveZeroes/Solution.cs) · [Spec](MoveZeroes/Proof.cs) · [Runtime checks](MoveZeroes/Program.cs) · [Walkthrough](../../docs/leetcode/move-zeroes.md)

`StableOrder` subtracts earlier zeroes from each input index with `nums.AsSpan(0, k).Count(0)`. It checks every nonzero entry at its destination and every trailing zero. The one-argument solution needs no annotations. The input can contain any signed 32-bit values and has 1 through 10,000 entries.

## [Is Subsequence](https://leetcode.com/problems/is-subsequence/)

[Implementation](IsSubsequence/Solution.cs) · [Spec](IsSubsequence/Proof.cs) · [Runtime checks](IsSubsequence/Program.cs) · [Walkthrough](../../docs/leetcode/is-subsequence.md)

`ExactlyWhenEmbedded` checks both answers for patterns up to 100 characters and texts up to 10,000. A C# dynamic program tracks every prefix reachable by deleting text characters. It updates the table backwards so a position can be used only once. The greedy solution needs only two strings.

## [Container With Most Water](https://leetcode.com/problems/container-with-most-water/)

[Implementation](MaxArea/Solution.cs) · [Spec](MaxArea/Proof.cs) · [Runtime checks](MaxArea/Program.cs) · [Walkthrough](../../docs/leetcode/container-with-most-water.md)

`BestContainer` compares the two-pointer scan with an ordinary nested loop over all distinct pairs of walls. The prover checks the reference loops and the linear scan by induction. Arrays have 2 through 100,000 heights ranging from zero through 10,000.

## [Max Number of K-Sum Pairs](https://leetcode.com/problems/max-number-of-k-sum-pairs/)

[Implementation](KSumPairs/Solution.cs) · [Spec](KSumPairs/Proof.cs) · [Runtime checks](KSumPairs/Program.cs) · [Walkthrough](../../docs/leetcode/max-number-of-k-sum-pairs.md)

`MaximumPairs` checks the dictionary scan against a separate table of prefix optima computed from occurrence counts. It covers up to 100,000 entries and targets and values from one to one billion, including equal partners.

## [Maximum Average Subarray I](https://leetcode.com/problems/maximum-average-subarray-i/)

[Implementation](MaxAverage/Solution.cs) · [Spec](MaxAverage/Proof.cs) · [Runtime checks](MaxAverage/Program.cs) · [Walkthrough](../../docs/leetcode/maximum-average-subarray-i.md)

`BestMean` composes `Windows`, `Sum` and `Max` in the proof, then compares the public result with the winning sum divided by the width as a `double`. The prover checks the rolling sum and the best full window for every legal width through 100,000.

## [Maximum Number of Vowels in a Substring of Given Length](https://leetcode.com/problems/maximum-number-of-vowels-in-a-substring-of-given-length/)

[Implementation](MaxVowels/Solution.cs) · [Spec](MaxVowels/Proof.cs) · [Runtime checks](MaxVowels/Program.cs) · [Walkthrough](../../docs/leetcode/maximum-number-of-vowels-in-a-substring-of-given-length.md)

`MostVowels` compares the result with `Prove.Max(Prove.Count(Prove.Windows(s, k), "aeiou"))`. The prover infers how the two counters change, including the first departure and ties. Any UTF-16 input of length 1 through 100,000 is allowed. Only lowercase English vowels count.

## [Max Consecutive Ones III](https://leetcode.com/problems/max-consecutive-ones-iii/)

[Implementation](LongestOnes/Solution.cs) · [Spec](LongestOnes/Proof.cs) · [Runtime checks](LongestOnes/Program.cs) · [Walkthrough](../../docs/leetcode/max-consecutive-ones-iii.md)

`LongestAffordable` counts zeroes in an arbitrary competing slice and requires some affordable slice of the reported length. It covers binary arrays of length 1 through 100,000 and every flip budget from zero through the length.

## [Longest Subarray of 1's After Deleting One Element](https://leetcode.com/problems/longest-subarray-of-1s-after-deleting-one-element/)

[Implementation](DeleteOne/Solution.cs) · [Spec](DeleteOne/Proof.cs) · [Runtime checks](DeleteOne/Program.cs) · [Walkthrough](../../docs/leetcode/longest-subarray-of-1s-after-deleting-one-element.md)

`ExactlyOneDeletion` adds one to the reported run length and checks that this is the longest interval with at most one zero. It covers every binary array of length 1 through 100,000, including all ones.

## [Find the Highest Altitude](https://leetcode.com/problems/find-the-highest-altitude/)

[Implementation](LargestAltitude/Solution.cs) · [Spec](LargestAltitude/Proof.cs) · [Runtime checks](LargestAltitude/Program.cs) · [Walkthrough](../../docs/leetcode/find-the-highest-altitude.md)

The spec checks that every prefix sum is at most the answer and one equals it. Its first slot includes the starting altitude of zero, which wins on a downhill ride.

## [Find Pivot Index](https://leetcode.com/problems/find-pivot-index/)

[Implementation](PivotIndex/Solution.cs) · [Spec](PivotIndex/Proof.cs) · [Runtime checks](PivotIndex/Program.cs) · [Walkthrough](../../docs/leetcode/find-pivot-index.md)

A prefix table records the total before each index. The second pass checks balance with the current element excluded. The spec rules out every earlier tie and checks all positions when the result is −1.

## [Find the Difference of Two Arrays](https://leetcode.com/problems/find-the-difference-of-two-arrays/)

[Implementation](FindDifference/Solution.cs) · [Spec](FindDifference/Proof.cs) · [Runtime checks](FindDifference/Program.cs) · [Walkthrough](../../docs/leetcode/find-the-difference-of-two-arrays.md)

The proof compares membership in each returned row with positive input counts. Strictly increasing neighbors exclude duplicates. The prover infers the loops that set the flags and scan them in order.

## [Unique Number of Occurrences](https://leetcode.com/problems/unique-number-of-occurrences/)

[Implementation](UniqueOccurrences/Solution.cs) · [Spec](UniqueOccurrences/Proof.cs) · [Runtime checks](UniqueOccurrences/Program.cs) · [Walkthrough](../../docs/leetcode/unique-number-of-occurrences.md)

The spec counts each possible value with `input.AsSpan().Count(-1000 + i)` and compares every nonzero count with all earlier counts. The implementation assigns each positive frequency to its first owner. The inferred loop facts explain why a second claim identifies a real duplicate.

## [Determine if Two Strings Are Close](https://leetcode.com/problems/determine-if-two-strings-are-close/)

[Implementation](CloseStrings/Solution.cs) · [Spec](CloseStrings/Proof.cs) · [Runtime checks](CloseStrings/Program.cs) · [Walkthrough](../../docs/leetcode/determine-if-two-strings-are-close.md)

The spec uses `AsSpan().Count` on the words to count letters, then on the resulting tables to count letters at each frequency. The prover checks all four loops without annotations in the solution. The walkthrough explains why these tests characterize the two swaps. Runtime checks explore swaps on short words directly.

## [Equal Row and Column Pairs](https://leetcode.com/problems/equal-row-and-column-pairs/)

[Implementation](EqualPairs/Solution.cs) · [Spec](EqualPairs/Proof.cs) · [Runtime checks](EqualPairs/Program.cs) · [Walkthrough](../../docs/leetcode/equal-row-and-column-pairs.md)

The input is a nonempty square of side at most 200. Each cell can hold any integer. The spec uses `Contract.ForAll` to state the shape and to define equality, then sums one contribution per pair in C#. DotNetProve infers the running count and checks the early exit in the comparison helper. Both builds use the same unannotated solution with constant extra space. Its tests include every square of side one through three over two values and a maximum-size square with shared rows.

## [Two Sum](https://leetcode.com/problems/two-sum/)

[Implementation](TwoSum/Solution.cs) · [Spec](TwoSum/Proof.cs) · [Runtime checks](TwoSum/Program.cs)

`FindsPair` checks arrays of length 2 through 10,000 with at least one pair. Array values and the target range from -1,000,000,000 to 1,000,000,000. Any number of valid answers is allowed. The proof uses a pair of indices p and q to establish that the solution exists. The output can be any two distinct in-range indices whose values sum to the target in 64-bit arithmetic.

The standard one-pass search stores an earlier index for each value in a dictionary. The lookup comes before the insertion to prevent pairing an element with itself. The checkout infers and checks loop invariants from the optimized C# code. The input constraints and required result are in `TwoSum/Proof.cs`. The solution never receives p and q.

## [House Robber](https://leetcode.com/problems/house-robber/)

[Implementation](HouseRobber/Solution.cs) · [Spec](HouseRobber/Proof.cs) · [Runtime checks](HouseRobber/Program.cs)

For 1 through 100 houses worth 0 through 400 each, `Rob` takes one pass and uses constant extra space. Before house `i`, `best` is the optimum for the first `i` houses. Skipping the house keeps that amount. Taking it adds its value to `previous`, the optimum before its neighbor. Both start at zero.

Both builds call the same one-argument method. The [proof walkthrough](../../docs/leetcode/house-robber.md#check-the-loop) shows how a separate helper constructs a table of prefix totals. Its invariant checks that each total equals one of the choices and is at least as large as both. DotNetProve infers the relationship between the two rolling variables and consecutive table entries. Two checks connect those totals to the original problem.

- `UpperBound` sums an arbitrary selection with no adjacent houses and proves that its sum never exceeds the returned amount.
- `Attainable` walks backwards through the totals and proves that the selected houses are nonadjacent and yield exactly the returned amount.

The release tests include both published examples, the maximum payout of 20,000 and a comparison against every subset for every array of length 1 through 8 with values in {0, 1, 2}.

## [Merge Sorted Array](https://leetcode.com/problems/merge-sorted-array/)

[Implementation](MergeSortedArray/Solution.cs) · [Spec](MergeSortedArray/Proof.cs) · [Runtime checks](MergeSortedArray/Program.cs)

Both checks use the same in-place backward merge, with a total length of 1 through 200. Either input can be empty. The proof allows all signed 32-bit values and arbitrary padding. If the inputs are the same array, the length requirements imply m is zero. The prover checks that the contents stay unchanged in that case.

- `Sorted` checks that the destination is nondecreasing and the second input stays unchanged.
- `PreservesRanks` takes any integer cutoff x. For sorted inputs there is always a cut at the number of elements at or below x in each input. Call these counts a and b. The check proves for every output index k that its value is at or below x exactly when k is below a + b. Differences between counts at consecutive cutoffs give the multiplicity of each value. At the minimum integer the count directly gives its multiplicity.

Both merge specifications also check termination, integer overflow and modeled exceptions. The proof assumes inputs fit in memory.

## [Remove Duplicates from Sorted Array](https://leetcode.com/problems/remove-duplicates-from-sorted-array/)

[Implementation](RemoveDuplicates/Solution.cs) · [Spec](RemoveDuplicates/Proof.cs) · [Runtime checks](RemoveDuplicates/Program.cs)

`DistinctPrefix` checks sorted arrays of length 1 through 30,000 with any signed 32-bit values. It checks that the returned length is in range and the retained prefix is strictly increasing. For an arbitrary integer, membership in that prefix must match membership in the original array. Those properties determine the exact number of distinct values. The unused tail may contain anything.

## [Number of Islands](https://leetcode.com/problems/number-of-islands/)

[Implementation](NumberOfIslands/Solution.cs) · [Spec](NumberOfIslands/Proof.cs) · [Runtime checks](NumberOfIslands/Program.cs)

`CountsComponents` compares an iterative breadth-first search against the number of four-connected components of land in a rectangular binary grid. Each dimension ranges from 1 through 300. The implementation uses a separate flat visited array with index `r * cols + c` and leaves the input unchanged, even if several rows share the same array.

The checkout recognizes the compiled traversal, checks its guards and proves the queue and counting invariants. The independent runtime oracle uses union-find. It covers every rectangular binary grid with both dimensions at most four, plus the published examples, shared rows, large grids and seeded random cases.

## [Implement Trie](https://leetcode.com/problems/implement-trie-prefix-tree/)

[Implementation](Trie/Trie.cs) · [Spec](Trie/Proof.cs) · [Runtime checks](Trie/Program.cs)

`PrefixTree` checks every finite sequential history of insertion, exact search and prefix search on a fresh trie. The arguments are lowercase English strings of length 1 through 2,000. Repeated inserts preserve membership, and inserting a prefix preserves previously inserted longer words. The proof assumes allocations succeed.

`Trie.cs` uses a child array per node. The proof in `Proof.cs` names the three operations and the input domain. The release build compares 30,000 calls against an independent set of strings using ordinal equality and prefix matching.

## [Reverse Linked List](https://leetcode.com/problems/reverse-linked-list/)

[Implementation](ReverseList/Solution.cs) · [Spec](ReverseList/Proof.cs) · [Runtime checks](ReverseList/Program.cs)

`ReversesNodes` assumes that following `next` from the input eventually reaches null. The head can be null and node values are unrestricted. `Prove.Nodes` snapshots the identities in input order. The proof checks that the result visits exactly those nodes in reverse order and terminates in null. The method may only write the link field. The prover checks progress and the changes to an arbitrary original node without a list unrolling limit.

The release build reverses each list twice, checking reference identities, values and termination after each pass. It includes duplicate values, integer extremes, empty and singleton inputs and a 100,000-node list.

## [Invert Binary Tree](https://leetcode.com/problems/invert-binary-tree/)

[Implementation](InvertTree/Solution.cs) · [Spec](InvertTree/Proof.cs) · [Runtime checks](InvertTree/Program.cs)

`MirrorsEveryNode` assumes a finite binary tree, including the empty tree. Each reachable node has a unique path from the root. The proof checks root identity and both child links at every node by structural induction. Recursive calls operate on strictly smaller, disjoint subtrees. This assumes enough call stack.

The release build enumerates every binary tree shape with up to nine nodes. For each shape it checks every node by identity and value, then checks that a second inversion restores every original link.

## [Intersection of Two Linked Lists](https://leetcode.com/problems/intersection-of-two-linked-lists/)

[Implementation](SharedChains/Solution.cs) · [Spec](SharedChains/Proof.cs) · [Runtime checks](SharedChains/Program.cs)

`FirstSharedNode` assumes each head leads to a finite acyclic chain. The heads can be null or identical. The lists may be disjoint, one may be a suffix of the other, or they may join at any later node. Payloads are unrestricted. The expected answer uses LINQ with reference equality to select the first common node, or null. The prover checks the original two-pointer loop for termination and exact identity. The supported read-only operations leave both inputs unchanged.

The release build checks 9,264 shapes including long unequal lengths, with all values equal. It compares the returned node by identity and checks every original link and value.

## [Linked List Cycle](https://leetcode.com/problems/linked-list-cycle/)

[Implementation](LinkCycle/Solution.cs) · [Spec](LinkCycle/Proof.cs) · [Runtime checks](LinkCycle/Program.cs)

`DetectsCycles` compares an ordinary slow and fast pointer loop with the negation of `Prove.Acyclic`. The predicate supplies the expected answer. Both null-terminated and cyclic inputs remain in the proof. This includes an empty input, a self-loop, a cycle starting at the head and every finite prefix leading to a cycle.

The prover checks the compiled pointer steps, null guards, Boolean answers and termination. The implementation only reads the selected link. The release build compares it with a reference-identity set and checks that every link and payload is unchanged across 8,390 cases, including five inputs with 100,000 nodes.

## [Merge Two Sorted Lists](https://leetcode.com/problems/merge-two-sorted-lists/)

[Implementation](MergeLinks/Solution.cs) · [Spec](MergeLinks/Proof.cs) · [Runtime checks](MergeLinks/Program.cs)

`SortedUnion` assumes two finite, acyclic, sorted lists that share no nodes. Either may be empty. It checks that the result ends in null, is sorted and contains every input node exactly once. Each node keeps its original signed integer value. Equal keys can occur in either order.

The proof covers arbitrary finite lengths and assumes the dummy allocation succeeds. The release build checks 7,059 disjoint pairs, including a 100,000-node result. It also demonstrates why disjointness matters. Passing the same singleton twice produces a self-loop.

## [Merge Two Sorted Lists recursively](https://leetcode.com/problems/merge-two-sorted-lists/)

[Implementation](RecursiveLinks/Solution.cs) · [Spec](RecursiveLinks/Proof.cs) · [Runtime checks](RecursiveLinks/Program.cs)

`RecursiveLinks` uses the same `SortedUnion` spec as `MergeLinks`. The recursive implementation takes one head and attaches the result of merging the remaining nodes. The checkout checks the smaller inputs, verifies which links the child can change and proves sortedness and preservation of every input node.

The proof covers arbitrary finite lengths assuming sufficient call stack. The release build checks 7,059 disjoint pairs, including a 2,000-node alternating result. A separate shared-singleton case demonstrates the self-loop outside the contract.

## [Validate Binary Search Tree](https://leetcode.com/problems/validate-binary-search-tree/)

[Implementation](TreeBounds/Solution.cs) · [Spec](TreeBounds/Proof.cs) · [Runtime checks](TreeBounds/Program.cs)

`MatchesInOrder` checks the recursive validator against strict in-order traversal for every finite binary tree of signed integer keys, including the empty tree. A duplicate or any violation of an ancestor bound must be rejected. The proof assumes sufficient call stack and excludes cycles and shared descendants.

The release build checks 107,732 trees by an independent traversal and verifies that every key and link stays unchanged. It covers every shape through six nodes with keys drawn from −1, 0 and 1, plus integer extremes, ancestor violations and deep chains.

## [Delete Node in a BST](https://leetcode.com/problems/delete-node-in-a-bst/)

[Implementation](TreeRemove/Solution.cs) · [Spec](TreeRemove/Proof.cs) · [Runtime checks](TreeRemove/Program.cs)

`PreservesOtherKeys` checks every finite binary search tree with distinct signed integer keys and every requested key. The result must be a tree with strictly increasing in-order keys and exactly the original set minus that key. A missing key leaves the set unchanged. The method can copy the successor's key and remove the successor from the right subtree, so the spec leaves the choice of node identity and resulting shape open. The proof assumes enough stack space.

The release build checks 125,484 deletions. It enumerates every shape through nine nodes, tries both present and absent keys, and checks integer extremes and long chains. It compares in-order traversal with an independent sorted set and rejects new or repeated nodes.

## [Sort List](https://leetcode.com/problems/sort-list/)

[Implementation](SortLinks/Solution.cs) · [Spec](SortLinks/Proof.cs) · [Runtime checks](SortLinks/Program.cs)

`SortedPermutation` checks top-down merge sort for all finite acyclic lists of signed integers. The returned chain must be sorted, contain every original node exactly once and reach null. Each node keeps its original key. The spec allows any order among equal keys.

The proof checks the slow and fast cursor loop, both recursive calls on disjoint shorter lists and the actual merge helper. It assumes enough stack space and successful dummy-node allocation. The release build checks 29,530 lists, including every list of up to nine keys drawn from −1, 0 and 1, integer extremes and three lists of 50,000 nodes.

## Rotating a quadtree

[Implementation](RotateTree/Solution.cs) · [Spec](RotateTree/Proof.cs) · [Runtime checks](RotateTree/Program.cs)

`EveryQuadrant` checks a clockwise quarter turn of any finite tree with four named child fields and a unique path to every node. The spec lists the original source for each output slot in clockwise order. Each node keeps its identity. The recursive implementation assumes enough call stack.

The release build checks every link by reference after each of four turns on 65,538 inputs, including empty and sparse trees and a chain of 1,025 nodes.

## Trees with array and list children

[Implementation](ChildCollections/Solution.cs) · [Spec](ChildCollections/Proof.cs) · [Runtime checks](ChildCollections/Program.cs)

`ArrayMirror` and `ListMirror` check that each node keeps its identity and its children appear in reverse order at every level. The two implementations use ordinary `foreach` loops. One reverses before recursion and the other reverses afterwards.

The input can be empty. Each node has a non-null array or list, possibly empty and possibly containing null slots. Each non-null node has a single path from the root. Nodes cannot share nonempty child collections. The proof uses induction on the tree and the traversal index, assumes sufficient call stack and does not impose a small child count limit.

The release build checks reference identities after one and two mirrors on 6,008 inputs, including sparse trees, a 1,001-node chain and a root with 100,000 slots for each collection type.

## Editing trees with list children

[Implementation](TreeEdits/Solution.cs) · [Spec](TreeEdits/Proof.cs) · [Runtime checks](TreeEdits/Program.cs)

`Insertion`, `Removal` and `Replacement` check a single root edit at any signed 32-bit index. Insertion accepts the end position. The other two operations require an existing slot to make a change. A null parent or an invalid position leaves the tree unchanged. A null child occupies a slot like any other value.

`RecursiveRemoval` checks removal at the same index throughout the retained tree. Traversal continues even when the current node has too few children. All checks compare reference identities and slot order. Each node owns its nonempty child list. Incoming trees are separate, including their mutable lists. The proofs assume sufficient stack space and successful list growth.

The release build checks 10,008 edits against independent snapshots, including empty and sparse trees, extreme indices, roots with 100,000 children and deep branches.

## Moving a subtree

[Implementation](MoveTree/Solution.cs) · [Spec](MoveTree/Proof.cs) · [Runtime checks](MoveTree/Program.cs)

`MovePreservesForest` checks an in-place move between two nullable nodes of a finite forest. Each node owns its list of children. A slot may be null. The destination index is measured after removal, so moving within one parent can reorder its children. Invalid indices, missing parents and moves under the selected subtree leave the forest unchanged.

The prover checks the recursive search and the order and identity of every slot in both lists. It assumes enough stack space and successful list growth. The release build independently checks 5,188 moves by walking parent links upward, including a chain of 1,025 nodes and a list with 100,000 slots.

## Verifier validation

The [validation project](Validation/README.md) checks 14 additional algorithms and four controls, each with a faulty version. Its [case report](Validation/cases.md) separates proofs, refutations, skips and timeouts.
