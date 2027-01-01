# LeetCode 75 study plan

**75 proved · 75 paired solutions**

The [learning path](learning-path.md) groups these problems by proof difficulty. Level 1 starts with a direct comparison. Level 5 combines several arguments.

Follow the [official study plan](https://leetcode.com/studyplan/leetcode-75/) in order.
Open a number for the problem on LeetCode or a name for its C# and F# proofs.
The **Input scope** column compares the public claim with the problem.
“As stated” uses the problem’s bounds. Other entries flag a broader input
range or a condition worth checking. Each walkthrough gives the full bounds,
the limits of the proof and a mistake to try.
[How to check the assumptions](index.md#check-the-assumptions) · [How to read a verdict](index.md#read-the-results)

Each verdict counts one problem. The two backtracking examples check
every input by interpreting the compiled code. The graph and stack
walkthroughs explain the induction rules and their assumptions.

Each solution builds without proof annotations. A time limit, missing inference or an inconclusive solver
result leaves the corresponding claim open even if the runtime tests pass.

## Array / String

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [1768](https://leetcode.com/problems/merge-strings-alternately/) [Merge Strings Alternately](merge-strings-alternately.md) | Alternate letters, then keep the remaining suffix | 2 | [Proved](merge-strings-alternately.md) | Any alphabet |
| [1071](https://leetcode.com/problems/greatest-common-divisor-of-strings/) [Greatest Common Divisor of Strings](greatest-common-divisor-of-strings.md) | Find the longest block that repeats to form both strings | 3 | [Proved](greatest-common-divisor-of-strings.md) | Any alphabet |
| [1431](https://leetcode.com/problems/kids-with-the-greatest-number-of-candies/) [Kids With the Greatest Number of Candies](kids-with-the-greatest-number-of-candies.md) | Mark every child who could tie or beat the current maximum | 1 | [Proved](kids-with-the-greatest-number-of-candies.md) | As stated |
| [605](https://leetcode.com/problems/can-place-flowers/) [Can Place Flowers](can-place-flowers.md) | Fit the requested planting without adjacent flowers | 3 | [Proved](can-place-flowers.md) | As stated |
| [345](https://leetcode.com/problems/reverse-vowels-of-a-string/) [Reverse Vowels of a String](reverse-vowels-of-a-string.md) | Keep every non-vowel fixed while reversing the vowels | 2 | [Proved](reverse-vowels-of-a-string.md) | Includes non-ASCII text |
| [151](https://leetcode.com/problems/reverse-words-in-a-string/) [Reverse Words in a String](reverse-words-in-a-string.md) | Reverse word order and normalize spaces | 2 | [Proved](reverse-words-in-a-string.md) | At least one word |
| [238](https://leetcode.com/problems/product-of-array-except-self/) [Product of Array Except Self](product-of-array-except-self.md) | Multiply all entries except the current one | 2 | [Proved](product-of-array-except-self.md) | Exact when products fit |
| [334](https://leetcode.com/problems/increasing-triplet-subsequence/) [Increasing Triplet Subsequence](increasing-triplet-subsequence.md) | Detect three increasing values at increasing indices | 3 | [Proved](increasing-triplet-subsequence.md) | As stated |
| [443](https://leetcode.com/problems/string-compression/) [String Compression](string-compression.md) | Encode runs in place and return the used length | 2 | [Proved](string-compression.md) | Any UTF-16 code units |

## Two Pointers

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [283](https://leetcode.com/problems/move-zeroes/) [Move Zeroes](move-zeroes.md) | Keep the order of nonzero values and move all zeros to the end | 2 | [Proved](move-zeroes.md) | As stated |
| [392](https://leetcode.com/problems/is-subsequence/) [Is Subsequence](is-subsequence.md) | Match characters in order with gaps allowed | 2 | [Proved](is-subsequence.md) | Any alphabet |
| [11](https://leetcode.com/problems/container-with-most-water/) [Container With Most Water](container-with-most-water.md) | Maximize the area between two vertical lines | 3 | [Proved](container-with-most-water.md) | As stated |
| [1679](https://leetcode.com/problems/max-number-of-k-sum-pairs/) [Max Number of K-Sum Pairs](max-number-of-k-sum-pairs.md) | Maximize disjoint pairs with the target sum | 3 | [Proved](max-number-of-k-sum-pairs.md) | As stated |

## Sliding Window

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [643](https://leetcode.com/problems/maximum-average-subarray-i/) [Maximum Average Subarray I](maximum-average-subarray-i.md) | Find the largest mean over windows of length k | 2 | [Proved](maximum-average-subarray-i.md) | As stated |
| [1456](https://leetcode.com/problems/maximum-number-of-vowels-in-a-substring-of-given-length/) [Maximum Number of Vowels in a Substring of Given Length](maximum-number-of-vowels-in-a-substring-of-given-length.md) | Count the most vowels in any full window | 2 | [Proved](maximum-number-of-vowels-in-a-substring-of-given-length.md) | Any text, lowercase vowels only |
| [1004](https://leetcode.com/problems/max-consecutive-ones-iii/) [Max Consecutive Ones III](max-consecutive-ones-iii.md) | Find the longest run after at most k zero flips | 2 | [Proved](max-consecutive-ones-iii.md) | As stated |
| [1493](https://leetcode.com/problems/longest-subarray-of-1s-after-deleting-one-element/) [Longest Subarray of 1's After Deleting One Element](longest-subarray-of-1s-after-deleting-one-element.md) | Maximize the run of ones after exactly one deletion | 2 | [Proved](longest-subarray-of-1s-after-deleting-one-element.md) | As stated |

## Prefix Sum

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [1732](https://leetcode.com/problems/find-the-highest-altitude/) [Find the Highest Altitude](find-the-highest-altitude.md) | Include the starting elevation when finding the peak | 1 | [Proved](find-the-highest-altitude.md) | As stated |
| [724](https://leetcode.com/problems/find-pivot-index/) [Find Pivot Index](find-pivot-index.md) | Find the first position with equal sums on either side | 2 | [Proved](find-pivot-index.md) | As stated |

## Hash Map / Set

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [2215](https://leetcode.com/problems/find-the-difference-of-two-arrays/) [Find the Difference of Two Arrays](find-the-difference-of-two-arrays.md) | Keep distinct values unique to each input | 2 | [Proved](find-the-difference-of-two-arrays.md) | As stated |
| [1207](https://leetcode.com/problems/unique-number-of-occurrences/) [Unique Number of Occurrences](unique-number-of-occurrences.md) | Check that no two values have the same frequency | 2 | [Proved](unique-number-of-occurrences.md) | As stated |
| [1657](https://leetcode.com/problems/determine-if-two-strings-are-close/) [Determine if Two Strings Are Close](determine-if-two-strings-are-close.md) | Compare letter sets and frequency multisets | 3 | [Proved](determine-if-two-strings-are-close.md) | As stated |
| [2352](https://leetcode.com/problems/equal-row-and-column-pairs/) [Equal Row and Column Pairs](equal-row-and-column-pairs.md) | Count matching row and column sequences | 2 | [Proved](equal-row-and-column-pairs.md) | Any signed integers |

## Stack

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [2390](https://leetcode.com/problems/removing-stars-from-a-string/) [Removing Stars From a String](removing-stars-from-a-string.md) | Remove the nearest surviving character before each star | 2 | [Proved](removing-stars-from-a-string.md) | Every pop must be legal |
| [735](https://leetcode.com/problems/asteroid-collision/) [Asteroid Collision](asteroid-collision.md) | Resolve collisions until no pair can collide | 4 | [Proved](asteroid-collision.md) | Includes 0 or 1 asteroid |
| [394](https://leetcode.com/problems/decode-string/) [Decode String](decode-string.md) | Expand nested repetitions in order | 5 | [Proved](decode-string.md) | Valid encodings, output ≤ 100,000 |

## Queue

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [933](https://leetcode.com/problems/number-of-recent-calls/) [Number of Recent Calls](number-of-recent-calls.md) | Count calls inside the inclusive time window | 2 | [Proved](number-of-recent-calls.md) | Strictly increasing times |
| [649](https://leetcode.com/problems/dota2-senate/) [Dota2 Senate](dota2-senate.md) | Decide which party survives successive bans | 5 | [Proved](dota2-senate.md) | As stated |

## Linked List

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [2095](https://leetcode.com/problems/delete-the-middle-node-of-a-linked-list/) [Delete the Middle Node of a Linked List](delete-the-middle-node-of-a-linked-list.md) | Remove the node at index floor(n/2) | 4 | [Proved](delete-the-middle-node-of-a-linked-list.md) | Any finite acyclic list |
| [328](https://leetcode.com/problems/odd-even-linked-list/) [Odd Even Linked List](odd-even-linked-list.md) | Group odd positions before even ones, preserving order | 4 | [Proved](odd-even-linked-list.md) | Any finite acyclic list |
| [206](https://leetcode.com/problems/reverse-linked-list/) [Reverse Linked List](reverse-linked-list.md) | Reverse the chain using exactly the original nodes | 4 | [Proved](reverse-linked-list.md) | Any finite acyclic list |
| [2130](https://leetcode.com/problems/maximum-twin-sum-of-a-linked-list/) [Maximum Twin Sum of a Linked List](maximum-twin-sum-of-a-linked-list.md) | Maximize the sum of opposite nodes | 4 | [Proved](maximum-twin-sum-of-a-linked-list.md) | Includes odd lengths |

## Binary Tree - DFS

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [104](https://leetcode.com/problems/maximum-depth-of-binary-tree/) [Maximum Depth of Binary Tree](maximum-depth-of-binary-tree.md) | Count nodes on the longest root-to-leaf path | 4 | [Proved](maximum-depth-of-binary-tree.md) | Depth bounded by 10,000 |
| [872](https://leetcode.com/problems/leaf-similar-trees/) [Leaf-Similar Trees](leaf-similar-trees.md) | Compare the two leaf sequences in order | 4 | [Proved](leaf-similar-trees.md) | Any signed leaf values |
| [1448](https://leetcode.com/problems/count-good-nodes-in-binary-tree/) [Count Good Nodes in Binary Tree](count-good-nodes-in-binary-tree.md) | Count nodes that match or exceed every ancestor | 4 | [Proved](count-good-nodes-in-binary-tree.md) | Unrestricted node values |
| [437](https://leetcode.com/problems/path-sum-iii/) [Path Sum III](path-sum-iii.md) | Count downward paths with a target sum | 4 | [Proved](path-sum-iii.md) | Unrestricted targets |
| [1372](https://leetcode.com/problems/longest-zigzag-path-in-a-binary-tree/) [Longest ZigZag Path in a Binary Tree](longest-zigzag-path-in-a-binary-tree.md) | Maximize edges along an alternating path | 4 | [Proved](longest-zigzag-path-in-a-binary-tree.md) | Values unrestricted |
| [236](https://leetcode.com/problems/lowest-common-ancestor-of-a-binary-tree/) [Lowest Common Ancestor of a Binary Tree](lowest-common-ancestor-of-a-binary-tree.md) | Find the deepest shared ancestor | 4 | [Proved](lowest-common-ancestor-of-a-binary-tree.md) | Distinct objects of the concrete node type |

## Binary Tree - BFS

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [199](https://leetcode.com/problems/binary-tree-right-side-view/) [Binary Tree Right Side View](binary-tree-right-side-view.md) | Select the rightmost visible node on each level | 4 | [Proved](binary-tree-right-side-view.md) | Unrestricted node values |
| [1161](https://leetcode.com/problems/maximum-level-sum-of-a-binary-tree/) [Maximum Level Sum of a Binary Tree](maximum-level-sum-of-a-binary-tree.md) | Find the earliest level with the largest sum | 4 | [Proved](maximum-level-sum-of-a-binary-tree.md) | As stated |

## Binary Search Tree

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [700](https://leetcode.com/problems/search-in-a-binary-search-tree/) [Search in a Binary Search Tree](search-in-a-binary-search-tree.md) | Return the subtree rooted at the requested key | 4 | [Proved](search-in-a-binary-search-tree.md) | Any finite strict BST |
| [450](https://leetcode.com/problems/delete-node-in-a-bst/) [Delete Node in a BST](delete-node-in-a-bst.md) | Delete one key and keep the remaining keys in search order | 4 | [Proved](delete-node-in-a-bst.md) | Any finite strict BST |

## Graphs - DFS

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [841](https://leetcode.com/problems/keys-and-rooms/) [Keys and Rooms](keys-and-rooms.md) | Check whether the available keys unlock every room | 4 | [Proved](keys-and-rooms.md) | Allows repeated keys |
| [547](https://leetcode.com/problems/number-of-provinces/) [Number of Provinces](number-of-provinces.md) | Count groups of connected cities | 4 | [Proved](number-of-provinces.md) | Allows zero diagonal entries |
| [1466](https://leetcode.com/problems/reorder-routes-to-make-all-paths-lead-to-the-city-zero/) [Reorder Routes to Make All Paths Lead to the City Zero](reorder-routes-to-make-all-paths-lead-to-the-city-zero.md) | Minimize edge reversals needed to reach the capital | 4 | [Proved](reorder-routes-to-make-all-paths-lead-to-the-city-zero.md) | Underlying graph must be a tree |
| [399](https://leetcode.com/problems/evaluate-division/) [Evaluate Division](evaluate-division.md) | Infer ratios along paths and detect missing answers | 5 | [Proved](evaluate-division.md) | Consistent stored binary64 ratios |

## Graphs - BFS

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [1926](https://leetcode.com/problems/nearest-exit-from-entrance-in-maze/) [Nearest Exit from Entrance in Maze](nearest-exit-from-entrance-in-maze.md) | Minimize steps to a boundary other than the entrance | 4 | [Proved](nearest-exit-from-entrance-in-maze.md) | Open entrance required |
| [994](https://leetcode.com/problems/rotting-oranges/) [Rotting Oranges](rotting-oranges.md) | Determine when the last fresh orange rots | 4 | [Proved](rotting-oranges.md) | Distinct row arrays required |

## Heap / Priority Queue

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [215](https://leetcode.com/problems/kth-largest-element-in-an-array/) [Kth Largest Element in an Array](kth-largest-element-in-an-array.md) | Select the kth largest value including duplicates | 3 | [Proved](kth-largest-element-in-an-array.md) | As stated |
| [2336](https://leetcode.com/problems/smallest-number-in-infinite-set/) [Smallest Number in Infinite Set](smallest-number-in-infinite-set.md) | Track the smallest available positive integer after removals and returns | 4 | [Proved](smallest-number-in-infinite-set.md) | At most 1,000 calls |
| [2542](https://leetcode.com/problems/maximum-subsequence-score/) [Maximum Subsequence Score](maximum-subsequence-score.md) | Maximize a subsequence sum times its paired minimum | 5 | [Proved](maximum-subsequence-score.md) | Arrays may coincide |
| [2462](https://leetcode.com/problems/total-cost-to-hire-k-workers/) [Total Cost to Hire K Workers](total-cost-to-hire-k-workers.md) | Apply the hiring rule with the correct tie break | 5 | [Proved](total-cost-to-hire-k-workers.md) | As stated |

## Binary Search

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [374](https://leetcode.com/problems/guess-number-higher-or-lower/) [Guess Number Higher or Lower](guess-number-higher-or-lower.md) | Locate a hidden number using directional feedback | 1 | [Proved](guess-number-higher-or-lower.md) | Fixed hidden number |
| [2300](https://leetcode.com/problems/successful-pairs-of-spells-and-potions/) [Successful Pairs of Spells and Potions](successful-pairs-of-spells-and-potions.md) | Count products meeting a threshold for each spell | 3 | [Proved](successful-pairs-of-spells-and-potions.md) | Includes negative potions |
| [162](https://leetcode.com/problems/find-peak-element/) [Find Peak Element](find-peak-element.md) | Find an index strictly above its neighbors | 1 | [Proved](find-peak-element.md) | Adjacent values differ |
| [875](https://leetcode.com/problems/koko-eating-bananas/) [Koko Eating Bananas](koko-eating-bananas.md) | Minimize the eating rate that meets the deadline | 3 | [Proved](koko-eating-bananas.md) | At least one hour per pile |

## Backtracking

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [17](https://leetcode.com/problems/letter-combinations-of-a-phone-number/) [Letter Combinations of a Phone Number](letter-combinations-of-a-phone-number.md) | Enumerate all keypad spellings | 2 | [Proved](letter-combinations-of-a-phone-number.md) | Also covers empty input |
| [216](https://leetcode.com/problems/combination-sum-iii/) [Combination Sum III](combination-sum-iii.md) | Enumerate distinct digit sets of the required size and sum | 3 | [Proved](combination-sum-iii.md) | All 480 inputs |

## One-dimensional dynamic programming

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [1137](https://leetcode.com/problems/n-th-tribonacci-number/) [N-th Tribonacci Number](n-th-tribonacci-number.md) | Sum three preceding terms with the correct base cases | 1 | [Proved](n-th-tribonacci-number.md) | As stated |
| [746](https://leetcode.com/problems/min-cost-climbing-stairs/) [Min Cost Climbing Stairs](min-cost-climbing-stairs.md) | Minimize the cost of reaching the top step | 1 | [Proved](min-cost-climbing-stairs.md) | As stated |
| [198](https://leetcode.com/problems/house-robber/) [House Robber](house-robber.md) | Maximize the sum over nonadjacent houses | 3 | [Proved](house-robber.md) | As stated |
| [790](https://leetcode.com/problems/domino-and-tromino-tiling/) [Domino and Tromino Tiling](domino-and-tromino-tiling.md) | Count tilings of a two-row board | 5 | [Proved](domino-and-tromino-tiling.md) | As stated |

## Multidimensional dynamic programming

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [62](https://leetcode.com/problems/unique-paths/) [Unique Paths](unique-paths.md) | Count paths using only down and right moves | 2 | [Proved](unique-paths.md) | At most 2 billion paths guaranteed |
| [1143](https://leetcode.com/problems/longest-common-subsequence/) [Longest Common Subsequence](longest-common-subsequence.md) | Maximize the length of a shared subsequence | 3 | [Proved](longest-common-subsequence.md) | Includes empty strings |
| [714](https://leetcode.com/problems/best-time-to-buy-and-sell-stock-with-transaction-fee/) [Best Time to Buy and Sell Stock with Transaction Fee](best-time-to-buy-and-sell-stock-with-transaction-fee.md) | Maximize trading profit after fees | 3 | [Proved](best-time-to-buy-and-sell-stock-with-transaction-fee.md) | As stated |
| [72](https://leetcode.com/problems/edit-distance/) [Edit Distance](edit-distance.md) | Minimize insertions, deletions and substitutions | 3 | [Proved](edit-distance.md) | Any alphabet |

## Bit Manipulation

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [338](https://leetcode.com/problems/counting-bits/) [Counting Bits](counting-bits.md) | Count set bits for every integer through n | 1 | [Proved](counting-bits.md) | As stated |
| [136](https://leetcode.com/problems/single-number/) [Single Number](single-number.md) | Recover the sole unpaired value | 1 | [Proved](single-number.md) | Pairs plus one singleton |
| [1318](https://leetcode.com/problems/minimum-flips-to-make-a-or-b-equal-to-c/) [Minimum Flips to Make a OR b Equal to c](minimum-flips-to-make-a-or-b-equal-to-c.md) | Minimize bit changes needed for the target OR | 2 | [Proved](minimum-flips-to-make-a-or-b-equal-to-c.md) | As stated |

## Trie

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [208](https://leetcode.com/problems/implement-trie-prefix-tree/) [Implement Trie](implement-trie.md) | Distinguish complete words from their prefixes | 4 | [Proved](implement-trie.md) | Any finite call count |
| [1268](https://leetcode.com/problems/search-suggestions-system/) [Search Suggestions System](search-suggestions-system.md) | Return the first three matching products per prefix | 4 | [Proved](search-suggestions-system.md) | Allows duplicate or empty products |

## Intervals

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [435](https://leetcode.com/problems/non-overlapping-intervals/) [Non-overlapping Intervals](non-overlapping-intervals.md) | Remove the fewest intervals to eliminate overlaps | 3 | [Proved](non-overlapping-intervals.md) | Full signed integer range |
| [452](https://leetcode.com/problems/minimum-number-of-arrows-to-burst-balloons/) [Minimum Number of Arrows to Burst Balloons](minimum-number-of-arrows-to-burst-balloons.md) | Hit all closed intervals with the fewest points | 3 | [Proved](minimum-number-of-arrows-to-burst-balloons.md) | As stated |

## Monotonic Stack

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [739](https://leetcode.com/problems/daily-temperatures/) [Daily Temperatures](daily-temperatures.md) | Count days until the next warmer temperature | 2 | [Proved](daily-temperatures.md) | Any signed temperatures |
| [901](https://leetcode.com/problems/online-stock-span/) [Online Stock Span](online-stock-span.md) | Measure the trailing span ending at each price | 4 | [Proved](online-stock-span.md) | Includes nonpositive prices |
