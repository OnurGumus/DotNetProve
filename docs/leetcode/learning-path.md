# Learn to prove a solution

Choose a problem by the reasoning it needs. These levels describe the proof,
independently of the coding difficulty. The [study plan](study-plan.md)
keeps the original topic order and shows the input scope of each result.

On a first visit, predict the output, open the solution and read the named
claim. Run the [original and the deliberate fault](index.md#check-a-deliberate-fault).
Explain the first input where they differ before opening the supporting proof.

## Level 1

**One result.** Start with a single comparison. Pick the smallest input that distinguishes the right answer from a plausible mistake.

Start with [1431. Kids With the Greatest Number of Candies](kids-with-the-greatest-number-of-candies.md). Can a child tie the maximum? Try changing `>=` to `>`.

| Next exercise | Read first |
| --- | --- |
| [1732. Find the Highest Altitude](find-the-highest-altitude.md) | `HighestPoint` |
| [374. Guess Number Higher or Lower](guess-number-higher-or-lower.md) | `FindsHiddenNumber` |
| [162. Find Peak Element](find-peak-element.md) | `StrictPeak` |
| [1137. N-th Tribonacci Number](n-th-tribonacci-number.md) | `ThreeTerms` |
| [746. Min Cost Climbing Stairs](min-cost-climbing-stairs.md) | `LastJump` |
| [338. Counting Bits](counting-bits.md) | `EveryBitCount` |
| [136. Single Number](single-number.md) | `OddMultiplicityBit` |

## Level 2

**Every position.** Choose one output position, then let the checker vary it. For a window, first write down which element enters and which leaves.

Start with [283. Move Zeroes](move-zeroes.md). How can you tell whether the nonzero elements stayed in their original order?

| Next exercise | Read first |
| --- | --- |
| [1768. Merge Strings Alternately](merge-strings-alternately.md) | `MergedString` |
| [345. Reverse Vowels of a String](reverse-vowels-of-a-string.md) | `ReversesOnlyVowels` |
| [151. Reverse Words in a String](reverse-words-in-a-string.md) | `WordPositions` |
| [238. Product of Array Except Self](product-of-array-except-self.md) | `EveryProduct`, `ExactWhenRepresentable` |
| [443. String Compression](string-compression.md) | `EveryRun` |
| [392. Is Subsequence](is-subsequence.md) | `ExactlyWhenEmbedded` |
| [643. Maximum Average Subarray I](maximum-average-subarray-i.md) | `BestMean` |
| [1456. Maximum Number of Vowels in a Substring of Given Length](maximum-number-of-vowels-in-a-substring-of-given-length.md) | `MostVowels` |
| [1004. Max Consecutive Ones III](max-consecutive-ones-iii.md) | `LongestAffordable` |
| [1493. Longest Subarray of 1's After Deleting One Element](longest-subarray-of-1s-after-deleting-one-element.md) | `ExactlyOneDeletion` |
| [724. Find Pivot Index](find-pivot-index.md) | `FirstPivot` |
| [2215. Find the Difference of Two Arrays](find-the-difference-of-two-arrays.md) | `BothDifferences` |
| [1207. Unique Number of Occurrences](unique-number-of-occurrences.md) | `DistinctFrequencies` |
| [2352. Equal Row and Column Pairs](equal-row-and-column-pairs.md) | `CountsExactlyEqualPairs` |
| [2390. Removing Stars From a String](removing-stars-from-a-string.md) | `SurvivingPrefix` |
| [933. Number of Recent Calls](number-of-recent-calls.md) | `EmptyHistory`, `InclusiveWindow` |
| [17. Letter Combinations of a Phone Number](letter-combinations-of-a-phone-number.md) | `EverySpelling` |
| [62. Unique Paths](unique-paths.md) | `GridPaths` |
| [1318. Minimum Flips to Make a OR b Equal to c](minimum-flips-to-make-a-or-b-equal-to-c.md) | `AllColumns` |
| [739. Daily Temperatures](daily-temperatures.md) | `FirstWarmer` |

## Level 3

**Optimality and choices.** A maximum needs two arguments. Give a choice that achieves the answer and rule out every better choice. For search problems, identify which candidates each decision rules out.

Start with [198. House Robber](house-robber.md). Can you explain why an impossibly large payout would pass an upper-bound check alone?

| Next exercise | Read first |
| --- | --- |
| [1071. Greatest Common Divisor of Strings](greatest-common-divisor-of-strings.md) | `DividesBoth`, `Longest` |
| [605. Can Place Flowers](can-place-flowers.md) | `FitsExactly`, `Unbeatable` |
| [334. Increasing Triplet Subsequence](increasing-triplet-subsequence.md) | `ExactlyWhenPresent` |
| [11. Container With Most Water](container-with-most-water.md) | `BestContainer` |
| [1679. Max Number of K-Sum Pairs](max-number-of-k-sum-pairs.md) | `MaximumPairs` |
| [1657. Determine if Two Strings Are Close](determine-if-two-strings-are-close.md) | `SameLettersAndFrequencies` |
| [215. Kth Largest Element in an Array](kth-largest-element-in-an-array.md) | `ThresholdRank` |
| [2300. Successful Pairs of Spells and Potions](successful-pairs-of-spells-and-potions.md) | `EveryPair` |
| [875. Koko Eating Bananas](koko-eating-bananas.md) | `FirstFeasibleRate` |
| [216. Combination Sum III](combination-sum-iii.md) | `EverySubset` |
| [1143. Longest Common Subsequence](longest-common-subsequence.md) | `LongestSubsequenceTable` |
| [714. Best Time to Buy and Sell Stock with Transaction Fee](best-time-to-buy-and-sell-stock-with-transaction-fee.md) | `TradingHistory` |
| [72. Edit Distance](edit-distance.md) | `EditDistanceTable` |
| [435. Non-overlapping Intervals](non-overlapping-intervals.md) | `FewestRemovals` |
| [452. Minimum Number of Arrows to Burst Balloons](minimum-number-of-arrows-to-burst-balloons.md) | `MinimumShots` |

## Level 4

**Structures and histories.** Start with a snapshot or a model of the previous state. Follow one link, one edge or one operation and specify what must survive it.

Start with [206. Reverse Linked List](reverse-linked-list.md). Can equal values hide a missing node? Compare the identities before and after reversal.

| Next exercise | Read first |
| --- | --- |
| [735. Asteroid Collision](asteroid-collision.md) | `Survivors` |
| [2095. Delete the Middle Node of a Linked List](delete-the-middle-node-of-a-linked-list.md) | `RemovesExactlyMiddle` |
| [328. Odd Even Linked List](odd-even-linked-list.md) | `StablePositions` |
| [2130. Maximum Twin Sum of a Linked List](maximum-twin-sum-of-a-linked-list.md) | `TwinMaximum` |
| [104. Maximum Depth of Binary Tree](maximum-depth-of-binary-tree.md) | `DepthMatchesLongestPath` |
| [872. Leaf-Similar Trees](leaf-similar-trees.md) | `CompareTraversals` |
| [1448. Count Good Nodes in Binary Tree](count-good-nodes-in-binary-tree.md) | `CountMatchesPaths` |
| [437. Path Sum III](path-sum-iii.md) | `CountPaths` |
| [1372. Longest ZigZag Path in a Binary Tree](longest-zigzag-path-in-a-binary-tree.md) | `LongestAlternatingPath` |
| [236. Lowest Common Ancestor of a Binary Tree](lowest-common-ancestor-of-a-binary-tree.md) | `FirstContainingSubtree` |
| [199. Binary Tree Right Side View](binary-tree-right-side-view.md) | `LastAtEachDepth` |
| [1161. Maximum Level Sum of a Binary Tree](maximum-level-sum-of-a-binary-tree.md) | `FirstHighestTotal` |
| [700. Search in a Binary Search Tree](search-in-a-binary-search-tree.md) | `FindsOriginalNode` |
| [450. Delete Node in a BST](delete-node-in-a-bst.md) | `PreservesOtherKeys` |
| [841. Keys and Rooms](keys-and-rooms.md) | `ReachAll` |
| [547. Number of Provinces](number-of-provinces.md) | `CountComponents` |
| [1466. Reorder Routes to Make All Paths Lead to the City Zero](reorder-routes-to-make-all-paths-lead-to-the-city-zero.md) | `CountOutwardEdges` |
| [1926. Nearest Exit from Entrance in Maze](nearest-exit-from-entrance-in-maze.md) | `MinimumDistance` |
| [994. Rotting Oranges](rotting-oranges.md) | `MaximumDistance` |
| [2336. Smallest Number in Infinite Set](smallest-number-in-infinite-set.md) | `InitiallyPresent`, `FirstPresent`, `RestoreOne` |
| [208. Implement Trie](implement-trie.md) | `PrefixTree` |
| [1268. Search Suggestions System](search-suggestions-system.md) | `PrefixResults` |
| [901. Online Stock Span](online-stock-span.md) | `EmptySpans`, `LongestSuffix` |

## Level 5

**Induction and strategy.** Separate the local step from the argument that covers the entire computation. Identify the starting state, what a step preserves and why the process finishes.

Start with [394. Decode String](decode-string.md). What must a closing bracket restore, and why is there always a saved frame on valid input?

| Next exercise | Read first |
| --- | --- |
| [649. Dota2 Senate](dota2-senate.md) | `WinningStrategy` |
| [399. Evaluate Division](evaluate-division.md) | `AllRatios` |
| [2542. Maximum Subsequence Score](maximum-subsequence-score.md) | `BestSelection` |
| [2462. Total Cost to Hire K Workers](total-cost-to-hire-k-workers.md) | `HiringCost` |
| [790. Domino and Tromino Tiling](domino-and-tromino-tiling.md) | `BoardRecurrence`, `TilingFrontier` |
