# Proving a solution in steps

Start with the [study plan](study-plan.md) or choose a topic below. Each example has the same public behavior and runtime tests in C# and F#. Run a pair from the repository root with the [prerequisites](index.md#run-a-proof) installed.

```sh
python3 examples/algorithms/check.py SearchBST FindPeak
python3 examples/algorithms/check.py --fsharp SearchBST FindPeak
```

Each [verification summary](index.md#check-the-assumptions) separates the
input bounds, checked result, model, limitations and mutation evidence.
[Automated mutations](index.md#check-a-deliberate-fault) use temporary copies.
Each named DotNetProve check targets 32 and 64 bits in both languages.
**Proved** covers the stated behavior under the documented assumptions.
Runtime tests run separately on the host. [Read the results](index.md#read-the-results).

[Stacks](#stacks) · [Queues](#queues) · [Linked lists](#linked-lists) · [Binary trees](#binary-trees) · [Graphs](#graphs) · [Grid searches](#grid-searches) · [Selection and priority queues](#selection-and-priority-queues)

[Binary search](#binary-search) · [Backtracking](#backtracking) · [One-dimensional dynamic programming](#one-dimensional-dynamic-programming) · [Multidimensional dynamic programming](#multidimensional-dynamic-programming) · [Bit manipulation](#bit-manipulation) · [Prefix search](#prefix-search) · [Intervals](#intervals) · [Monotonic stacks](#monotonic-stacks)

## Try breaking a proof

A useful check should reject a small mistake. Each of these edits to a local
copy of the C# solution failed at both widths. Make one change at a time
and leave the specification alone.

| Problem | Change in the solution | What the proof catches |
| --- | --- | --- |
| [Delete the Middle Node](delete-the-middle-node-of-a-linked-list.md) | Set `slow.next` to null. | With A, B, C, removing B also loses C. |
| [Odd Even Linked List](odd-even-linked-list.md) | Set the last odd link to null. | A two-node list loses its second node. |
| [Decode String](decode-string.md) | Return the old offset after copying a block. | A nonempty copy must advance by the block length. |
| [Lowest Common Ancestor](lowest-common-ancestor-of-a-binary-tree.md) | Give both targets the same bit. | When the root is one target and its child the other, the search exhausts the stack. |
| [Reorder Routes](reorder-routes-to-make-all-paths-lead-to-the-city-zero.md) | Charge one on the way back to the parent. | On the single road from 0 to 1 the method counts two reversals instead of one. |
| [Path Sum III](path-sum-iii.md) | Increment the departing prefix instead of decrementing it. | With a root and two children all holding zero, target zero gives seven paths instead of five. |
| [Combination Sum III](combination-sum-iii.md) | Return the working buffer instead of copying it. | A later write changes a saved row. |
| [Search Suggestions](search-suggestions-system.md) | Cap the slice at two. | The third matching product goes missing. |
| [Successful Pairs](successful-pairs-of-spells-and-potions.md) | Multiply before widening to `long`. | The product can overflow a signed 32-bit integer. |
| [Koko Eating Bananas](koko-eating-bananas.md) | Change `<=` to `<` in `MeetsDeadline`. | `DeadlineBoundary` rejects a run finishing in the last available hour. |

## Stacks

- [2390. Removing Stars From a String](removing-stars-from-a-string.md) — `SurvivingPrefix`
- [735. Asteroid Collision](asteroid-collision.md) — `Survivors`
- [394. Decode String](decode-string.md) — `EveryEncoding`

## Queues

- [933. Number of Recent Calls](number-of-recent-calls.md) — `EmptyHistory`
- [649. Dota2 Senate](dota2-senate.md) — `WinningStrategy`

## Linked lists

- [2095. Delete the Middle Node of a Linked List](delete-the-middle-node-of-a-linked-list.md) — `RemovesExactlyMiddle`
- [328. Odd Even Linked List](odd-even-linked-list.md) — `StablePositions`
- [2130. Maximum Twin Sum of a Linked List](maximum-twin-sum-of-a-linked-list.md) — `TwinMaximum`

## Binary trees

- [104. Maximum Depth of Binary Tree](maximum-depth-of-binary-tree.md) — `DepthMatchesLongestPath`
- [872. Leaf-Similar Trees](leaf-similar-trees.md) — `CompareTraversals`
- [1448. Count Good Nodes in Binary Tree](count-good-nodes-in-binary-tree.md) — `CountMatchesPaths`
- [437. Path Sum III](path-sum-iii.md) — `CountPaths`
- [1372. Longest ZigZag Path in a Binary Tree](longest-zigzag-path-in-a-binary-tree.md) — `LongestAlternatingPath`
- [236. Lowest Common Ancestor of a Binary Tree](lowest-common-ancestor-of-a-binary-tree.md) — `FirstContainingSubtree`
- [199. Binary Tree Right Side View](binary-tree-right-side-view.md) — `LastAtEachDepth`
- [1161. Maximum Level Sum of a Binary Tree](maximum-level-sum-of-a-binary-tree.md) — `FirstHighestTotal`
- [700. Search in a Binary Search Tree](search-in-a-binary-search-tree.md) — `FindsOriginalNode`

## Graphs

- [841. Keys and Rooms](keys-and-rooms.md) — `ReachAll`
- [547. Number of Provinces](number-of-provinces.md) — `CountComponents`
- [1466. Reorder Routes to Make All Paths Lead to the City Zero](reorder-routes-to-make-all-paths-lead-to-the-city-zero.md) — `CountOutwardEdges`
- [399. Evaluate Division](evaluate-division.md) — `AllRatios`

## Grid searches

- [1926. Nearest Exit from Entrance in Maze](nearest-exit-from-entrance-in-maze.md) — `MinimumDistance`
- [994. Rotting Oranges](rotting-oranges.md) — `MaximumDistance`

## Selection and priority queues

- [215. Kth Largest Element in an Array](kth-largest-element-in-an-array.md) — `ThresholdRank`
- [2336. Smallest Number in Infinite Set](smallest-number-in-infinite-set.md) — `InitiallyPresent`
- [2542. Maximum Subsequence Score](maximum-subsequence-score.md) — `BestSelection`
- [2462. Total Cost to Hire K Workers](total-cost-to-hire-k-workers.md) — `HiringCost`

## Binary search

- [374. Guess Number Higher or Lower](guess-number-higher-or-lower.md) — `FindsHiddenNumber`
- [2300. Successful Pairs of Spells and Potions](successful-pairs-of-spells-and-potions.md) — `EveryPair`
- [162. Find Peak Element](find-peak-element.md) — `StrictPeak`
- [875. Koko Eating Bananas](koko-eating-bananas.md) — `FirstFeasibleRate`

## Backtracking

- [17. Letter Combinations of a Phone Number](letter-combinations-of-a-phone-number.md) — `EverySpelling`
- [216. Combination Sum III](combination-sum-iii.md) — `EverySubset`

## One-dimensional dynamic programming

### Reading a reference table

In the following three examples the specification supplies a reference table. The implementation receives only its ordinary inputs.
The spec describes its starting values and how each later value follows from earlier ones.
The verifier compares the compiled loop with the table. For example, changing
`a + b + c` to `a + b` in Tribonacci breaks the correspondence between the registers
and the table.

Why is it safe to assume the table follows the recurrence? For a fixed input, the starting
values and the rule determine every entry. The bounds also have to admit that sequence.
For Tribonacci, the runtime test constructs all 38 entries in wider arithmetic. For the
staircase, even paying for every stair fits the bound. For tilings, taking the remainder
keeps each entry below the modulus.

- [1137. N-th Tribonacci Number](n-th-tribonacci-number.md) — `ThreeTerms`
- [746. Min Cost Climbing Stairs](min-cost-climbing-stairs.md) — `LastJump`
- [790. Domino and Tromino Tiling](domino-and-tromino-tiling.md) — `BoardRecurrence`

## Multidimensional dynamic programming

- [62. Unique Paths](unique-paths.md) — `GridPaths`
- [1143. Longest Common Subsequence](longest-common-subsequence.md) — `LongestSubsequenceTable`
- [714. Best Time to Buy and Sell Stock with Transaction Fee](best-time-to-buy-and-sell-stock-with-transaction-fee.md) — `TradingHistory`
- [72. Edit Distance](edit-distance.md) — `EditDistanceTable`

## Bit manipulation

- [338. Counting Bits](counting-bits.md) — `EveryBitCount`
- [136. Single Number](single-number.md) — `OddMultiplicityBit`
- [1318. Minimum Flips to Make a OR b Equal to c](minimum-flips-to-make-a-or-b-equal-to-c.md) — `AllColumns`

## Prefix search

- [1268. Search Suggestions System](search-suggestions-system.md) — `PrefixResults`

## Intervals

Both specs use one array of endpoint pairs. The public methods sort
the rows and copy each column into its own array. A single scan then
counts selected intervals and covering points together. The two
problems differ in what happens when endpoints touch.

- [435. Non-overlapping Intervals](non-overlapping-intervals.md) — `FewestRemovals`
- [452. Minimum Number of Arrows to Burst Balloons](minimum-number-of-arrows-to-burst-balloons.md) — `MinimumShots`

## Monotonic stacks

- [739. Daily Temperatures](daily-temperatures.md) — `FirstWarmer`
- [901. Online Stock Span](online-stock-span.md) — `EmptySpans`
