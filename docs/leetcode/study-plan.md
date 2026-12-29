# LeetCode 75 study plan

**75 proved · 75 paired solutions**

The [learning path](learning-path.md) groups these problems by proof difficulty. Level 1 starts with a direct comparison. Level 5 combines several arguments.

Follow the [official study plan](https://leetcode.com/studyplan/leetcode-75/) in order.
Open a problem number for its constraints or a verdict for the C# and F# proofs.
The **Input scope** column compares the public claim with the problem.
“As stated” uses the problem’s bounds. Other entries flag a broader input
range or a condition worth checking. Each walkthrough gives the full bounds,
model, limitations and mutation evidence.
[How to check the assumptions](index.md#check-the-assumptions) · [How to read a verdict](index.md#read-the-results)

Each verdict counts one problem. The two backtracking examples check
every input by interpreting the compiled code. The graph and stack
walkthroughs explain the induction rules and their assumptions.

Each solution builds without proof annotations. A time limit, missing inference or an inconclusive solver
result leaves the corresponding claim open even if the runtime tests pass.

## Array / String

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [1768](https://leetcode.com/problems/merge-strings-alternately/) | [Alternate letters, then keep the remaining suffix](merge-strings-alternately.md) | 2 | [Proved](merge-strings-alternately.md) | Any alphabet |
| [1071](https://leetcode.com/problems/greatest-common-divisor-of-strings/) | [Find the longest block that repeats to form both strings](greatest-common-divisor-of-strings.md) | 3 | [Proved](greatest-common-divisor-of-strings.md) | Any alphabet |
| [1431](https://leetcode.com/problems/kids-with-the-greatest-number-of-candies/) | [Mark every child who could tie or beat the current maximum](kids-with-the-greatest-number-of-candies.md) | 1 | [Proved](kids-with-the-greatest-number-of-candies.md) | As stated |
| [605](https://leetcode.com/problems/can-place-flowers/) | [Fit the requested planting without adjacent flowers](can-place-flowers.md) | 3 | [Proved](can-place-flowers.md) | As stated |
| [345](https://leetcode.com/problems/reverse-vowels-of-a-string/) | [Keep every non-vowel fixed while reversing the vowels](reverse-vowels-of-a-string.md) | 2 | [Proved](reverse-vowels-of-a-string.md) | Includes non-ASCII text |
| [151](https://leetcode.com/problems/reverse-words-in-a-string/) | [Reverse word order and normalize spaces](reverse-words-in-a-string.md) | 2 | [Proved](reverse-words-in-a-string.md) | At least one word |
| [238](https://leetcode.com/problems/product-of-array-except-self/) | [Multiply all entries except the current one](product-of-array-except-self.md) | 2 | [Proved](product-of-array-except-self.md) | Exact when products fit |
| [334](https://leetcode.com/problems/increasing-triplet-subsequence/) | [Detect three increasing values at increasing indices](increasing-triplet-subsequence.md) | 3 | [Proved](increasing-triplet-subsequence.md) | As stated |
| [443](https://leetcode.com/problems/string-compression/) | [Encode runs in place and return the used length](string-compression.md) | 2 | [Proved](string-compression.md) | Any UTF-16 code units |

## Two Pointers

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [283](https://leetcode.com/problems/move-zeroes/) | [Keep the order of nonzero values and move all zeros to the end](move-zeroes.md) | 2 | [Proved](move-zeroes.md) | As stated |
| [392](https://leetcode.com/problems/is-subsequence/) | [Match characters in order with gaps allowed](is-subsequence.md) | 2 | [Proved](is-subsequence.md) | Any alphabet |
| [11](https://leetcode.com/problems/container-with-most-water/) | [Maximize the area between two vertical lines](container-with-most-water.md) | 3 | [Proved](container-with-most-water.md) | As stated |
| [1679](https://leetcode.com/problems/max-number-of-k-sum-pairs/) | [Maximize disjoint pairs with the target sum](max-number-of-k-sum-pairs.md) | 3 | [Proved](max-number-of-k-sum-pairs.md) | As stated |

## Sliding Window

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [643](https://leetcode.com/problems/maximum-average-subarray-i/) | [Find the largest mean over windows of length k](maximum-average-subarray-i.md) | 2 | [Proved](maximum-average-subarray-i.md) | As stated |
| [1456](https://leetcode.com/problems/maximum-number-of-vowels-in-a-substring-of-given-length/) | [Count the most vowels in any full window](maximum-number-of-vowels-in-a-substring-of-given-length.md) | 2 | [Proved](maximum-number-of-vowels-in-a-substring-of-given-length.md) | Any text, lowercase vowels only |
| [1004](https://leetcode.com/problems/max-consecutive-ones-iii/) | [Find the longest run after at most k zero flips](max-consecutive-ones-iii.md) | 2 | [Proved](max-consecutive-ones-iii.md) | As stated |
| [1493](https://leetcode.com/problems/longest-subarray-of-1s-after-deleting-one-element/) | [Maximize the run of ones after exactly one deletion](longest-subarray-of-1s-after-deleting-one-element.md) | 2 | [Proved](longest-subarray-of-1s-after-deleting-one-element.md) | As stated |

## Prefix Sum

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [1732](https://leetcode.com/problems/find-the-highest-altitude/) | [Include the starting elevation when finding the peak](find-the-highest-altitude.md) | 1 | [Proved](find-the-highest-altitude.md) | As stated |
| [724](https://leetcode.com/problems/find-pivot-index/) | [Find the first position with equal sums on either side](find-pivot-index.md) | 2 | [Proved](find-pivot-index.md) | As stated |

## Hash Map / Set

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [2215](https://leetcode.com/problems/find-the-difference-of-two-arrays/) | [Keep distinct values unique to each input](find-the-difference-of-two-arrays.md) | 2 | [Proved](find-the-difference-of-two-arrays.md) | As stated |
| [1207](https://leetcode.com/problems/unique-number-of-occurrences/) | [Check that no two values have the same frequency](unique-number-of-occurrences.md) | 2 | [Proved](unique-number-of-occurrences.md) | As stated |
| [1657](https://leetcode.com/problems/determine-if-two-strings-are-close/) | [Compare letter sets and frequency multisets](determine-if-two-strings-are-close.md) | 3 | [Proved](determine-if-two-strings-are-close.md) | As stated |
| [2352](https://leetcode.com/problems/equal-row-and-column-pairs/) | [Count matching row and column sequences](equal-row-and-column-pairs.md) | 2 | [Proved](equal-row-and-column-pairs.md) | Any signed integers |

## Stack

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [2390](https://leetcode.com/problems/removing-stars-from-a-string/) | [Remove the nearest surviving character before each star](removing-stars-from-a-string.md) | 2 | [Proved](removing-stars-from-a-string.md) | Every pop must be legal |
| [735](https://leetcode.com/problems/asteroid-collision/) | [Resolve collisions until no pair can collide](asteroid-collision.md) | 4 | [Proved](asteroid-collision.md) | Includes 0 or 1 asteroid |
| [394](https://leetcode.com/problems/decode-string/) | [Expand nested repetitions in order](decode-string.md) | 5 | [Proved](decode-string.md) | Valid encodings, output ≤ 100,000 |

## Queue

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [933](https://leetcode.com/problems/number-of-recent-calls/) | [Count calls inside the inclusive time window](number-of-recent-calls.md) | 2 | [Proved](number-of-recent-calls.md) | Strictly increasing times |
| [649](https://leetcode.com/problems/dota2-senate/) | [Decide which party survives successive bans](dota2-senate.md) | 5 | [Proved](dota2-senate.md) | As stated |

## Linked List

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [2095](https://leetcode.com/problems/delete-the-middle-node-of-a-linked-list/) | [Remove the node at index floor(n/2)](delete-the-middle-node-of-a-linked-list.md) | 4 | [Proved](delete-the-middle-node-of-a-linked-list.md) | Any finite acyclic list |
| [328](https://leetcode.com/problems/odd-even-linked-list/) | [Group odd positions before even ones, preserving order](odd-even-linked-list.md) | 4 | [Proved](odd-even-linked-list.md) | Any finite acyclic list |
| [206](https://leetcode.com/problems/reverse-linked-list/) | [Reverse the chain using exactly the original nodes](reverse-linked-list.md) | 4 | [Proved](reverse-linked-list.md) | Any finite acyclic list |
| [2130](https://leetcode.com/problems/maximum-twin-sum-of-a-linked-list/) | [Maximize the sum of opposite nodes](maximum-twin-sum-of-a-linked-list.md) | 4 | [Proved](maximum-twin-sum-of-a-linked-list.md) | Includes odd lengths |

## Binary Tree - DFS

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [104](https://leetcode.com/problems/maximum-depth-of-binary-tree/) | [Count nodes on the longest root-to-leaf path](maximum-depth-of-binary-tree.md) | 4 | [Proved](maximum-depth-of-binary-tree.md) | Depth bounded by 10,000 |
| [872](https://leetcode.com/problems/leaf-similar-trees/) | [Compare the two leaf sequences in order](leaf-similar-trees.md) | 4 | [Proved](leaf-similar-trees.md) | Any signed leaf values |
| [1448](https://leetcode.com/problems/count-good-nodes-in-binary-tree/) | [Count nodes that match or exceed every ancestor](count-good-nodes-in-binary-tree.md) | 4 | [Proved](count-good-nodes-in-binary-tree.md) | Unrestricted node values |
| [437](https://leetcode.com/problems/path-sum-iii/) | [Count downward paths with a target sum](path-sum-iii.md) | 4 | [Proved](path-sum-iii.md) | Unrestricted targets |
| [1372](https://leetcode.com/problems/longest-zigzag-path-in-a-binary-tree/) | [Maximize edges along an alternating path](longest-zigzag-path-in-a-binary-tree.md) | 4 | [Proved](longest-zigzag-path-in-a-binary-tree.md) | Values unrestricted |
| [236](https://leetcode.com/problems/lowest-common-ancestor-of-a-binary-tree/) | [Find the deepest shared ancestor](lowest-common-ancestor-of-a-binary-tree.md) | 4 | [Proved](lowest-common-ancestor-of-a-binary-tree.md) | Distinct objects of the concrete node type |

## Binary Tree - BFS

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [199](https://leetcode.com/problems/binary-tree-right-side-view/) | [Select the rightmost visible node on each level](binary-tree-right-side-view.md) | 4 | [Proved](binary-tree-right-side-view.md) | Unrestricted node values |
| [1161](https://leetcode.com/problems/maximum-level-sum-of-a-binary-tree/) | [Find the earliest level with the largest sum](maximum-level-sum-of-a-binary-tree.md) | 4 | [Proved](maximum-level-sum-of-a-binary-tree.md) | As stated |

## Binary Search Tree

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [700](https://leetcode.com/problems/search-in-a-binary-search-tree/) | [Return the subtree rooted at the requested key](search-in-a-binary-search-tree.md) | 4 | [Proved](search-in-a-binary-search-tree.md) | Any finite strict BST |
| [450](https://leetcode.com/problems/delete-node-in-a-bst/) | [Delete one key and keep the remaining keys in search order](delete-node-in-a-bst.md) | 4 | [Proved](delete-node-in-a-bst.md) | Any finite strict BST |

## Graphs - DFS

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [841](https://leetcode.com/problems/keys-and-rooms/) | [Check whether the available keys unlock every room](keys-and-rooms.md) | 4 | [Proved](keys-and-rooms.md) | Allows repeated keys |
| [547](https://leetcode.com/problems/number-of-provinces/) | [Count groups of connected cities](number-of-provinces.md) | 4 | [Proved](number-of-provinces.md) | Allows zero diagonal entries |
| [1466](https://leetcode.com/problems/reorder-routes-to-make-all-paths-lead-to-the-city-zero/) | [Minimize edge reversals needed to reach the capital](reorder-routes-to-make-all-paths-lead-to-the-city-zero.md) | 4 | [Proved](reorder-routes-to-make-all-paths-lead-to-the-city-zero.md) | Underlying graph must be a tree |
| [399](https://leetcode.com/problems/evaluate-division/) | [Infer ratios along paths and detect missing answers](evaluate-division.md) | 5 | [Proved](evaluate-division.md) | Consistent stored binary64 ratios |

## Graphs - BFS

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [1926](https://leetcode.com/problems/nearest-exit-from-entrance-in-maze/) | [Minimize steps to a boundary other than the entrance](nearest-exit-from-entrance-in-maze.md) | 4 | [Proved](nearest-exit-from-entrance-in-maze.md) | Open entrance required |
| [994](https://leetcode.com/problems/rotting-oranges/) | [Determine when the last fresh orange rots](rotting-oranges.md) | 4 | [Proved](rotting-oranges.md) | Distinct row arrays required |

## Heap / Priority Queue

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [215](https://leetcode.com/problems/kth-largest-element-in-an-array/) | [Select the kth largest value including duplicates](kth-largest-element-in-an-array.md) | 3 | [Proved](kth-largest-element-in-an-array.md) | As stated |
| [2336](https://leetcode.com/problems/smallest-number-in-infinite-set/) | [Track the smallest available positive integer after removals and returns](smallest-number-in-infinite-set.md) | 4 | [Proved](smallest-number-in-infinite-set.md) | At most 1,000 calls |
| [2542](https://leetcode.com/problems/maximum-subsequence-score/) | [Maximize a subsequence sum times its paired minimum](maximum-subsequence-score.md) | 5 | [Proved](maximum-subsequence-score.md) | Arrays may coincide |
| [2462](https://leetcode.com/problems/total-cost-to-hire-k-workers/) | [Apply the hiring rule with the correct tie break](total-cost-to-hire-k-workers.md) | 5 | [Proved](total-cost-to-hire-k-workers.md) | As stated |

## Binary Search

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [374](https://leetcode.com/problems/guess-number-higher-or-lower/) | [Locate a hidden number using directional feedback](guess-number-higher-or-lower.md) | 1 | [Proved](guess-number-higher-or-lower.md) | Fixed hidden number |
| [2300](https://leetcode.com/problems/successful-pairs-of-spells-and-potions/) | [Count products meeting a threshold for each spell](successful-pairs-of-spells-and-potions.md) | 3 | [Proved](successful-pairs-of-spells-and-potions.md) | Includes negative potions |
| [162](https://leetcode.com/problems/find-peak-element/) | [Find an index strictly above its neighbors](find-peak-element.md) | 1 | [Proved](find-peak-element.md) | Adjacent values differ |
| [875](https://leetcode.com/problems/koko-eating-bananas/) | [Minimize the eating rate that meets the deadline](koko-eating-bananas.md) | 3 | [Proved](koko-eating-bananas.md) | At least one hour per pile |

## Backtracking

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [17](https://leetcode.com/problems/letter-combinations-of-a-phone-number/) | [Enumerate all keypad spellings](letter-combinations-of-a-phone-number.md) | 2 | [Proved](letter-combinations-of-a-phone-number.md) | Also covers empty input |
| [216](https://leetcode.com/problems/combination-sum-iii/) | [Enumerate distinct digit sets of the required size and sum](combination-sum-iii.md) | 3 | [Proved](combination-sum-iii.md) | All 480 inputs |

## One-dimensional dynamic programming

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [1137](https://leetcode.com/problems/n-th-tribonacci-number/) | [Sum three preceding terms with the correct base cases](n-th-tribonacci-number.md) | 1 | [Proved](n-th-tribonacci-number.md) | As stated |
| [746](https://leetcode.com/problems/min-cost-climbing-stairs/) | [Minimize the cost of reaching the top step](min-cost-climbing-stairs.md) | 1 | [Proved](min-cost-climbing-stairs.md) | As stated |
| [198](https://leetcode.com/problems/house-robber/) | [Maximize the sum over nonadjacent houses](house-robber.md) | 3 | [Proved](house-robber.md) | As stated |
| [790](https://leetcode.com/problems/domino-and-tromino-tiling/) | [Count tilings of a two-row board](domino-and-tromino-tiling.md) | 5 | [Proved](domino-and-tromino-tiling.md) | As stated |

## Multidimensional dynamic programming

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [62](https://leetcode.com/problems/unique-paths/) | [Count paths using only down and right moves](unique-paths.md) | 2 | [Proved](unique-paths.md) | At most 2 billion paths guaranteed |
| [1143](https://leetcode.com/problems/longest-common-subsequence/) | [Maximize the length of a shared subsequence](longest-common-subsequence.md) | 3 | [Proved](longest-common-subsequence.md) | Includes empty strings |
| [714](https://leetcode.com/problems/best-time-to-buy-and-sell-stock-with-transaction-fee/) | [Maximize trading profit after fees](best-time-to-buy-and-sell-stock-with-transaction-fee.md) | 3 | [Proved](best-time-to-buy-and-sell-stock-with-transaction-fee.md) | As stated |
| [72](https://leetcode.com/problems/edit-distance/) | [Minimize insertions, deletions and substitutions](edit-distance.md) | 3 | [Proved](edit-distance.md) | Any alphabet |

## Bit Manipulation

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [338](https://leetcode.com/problems/counting-bits/) | [Count set bits for every integer through n](counting-bits.md) | 1 | [Proved](counting-bits.md) | As stated |
| [136](https://leetcode.com/problems/single-number/) | [Recover the sole unpaired value](single-number.md) | 1 | [Proved](single-number.md) | Pairs plus one singleton |
| [1318](https://leetcode.com/problems/minimum-flips-to-make-a-or-b-equal-to-c/) | [Minimize bit changes needed for the target OR](minimum-flips-to-make-a-or-b-equal-to-c.md) | 2 | [Proved](minimum-flips-to-make-a-or-b-equal-to-c.md) | As stated |

## Trie

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [208](https://leetcode.com/problems/implement-trie-prefix-tree/) | [Distinguish complete words from their prefixes](implement-trie.md) | 4 | [Proved](implement-trie.md) | Any finite call count |
| [1268](https://leetcode.com/problems/search-suggestions-system/) | [Return the first three matching products per prefix](search-suggestions-system.md) | 4 | [Proved](search-suggestions-system.md) | Allows duplicate or empty products |

## Intervals

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [435](https://leetcode.com/problems/non-overlapping-intervals/) | [Remove the fewest intervals to eliminate overlaps](non-overlapping-intervals.md) | 3 | [Proved](non-overlapping-intervals.md) | Full signed integer range |
| [452](https://leetcode.com/problems/minimum-number-of-arrows-to-burst-balloons/) | [Hit all closed intervals with the fewest points](minimum-number-of-arrows-to-burst-balloons.md) | 3 | [Proved](minimum-number-of-arrows-to-burst-balloons.md) | As stated |

## Monotonic Stack

| Problem | Goal | Level | Proof | Input scope |
| --- | --- | --- | --- | --- |
| [739](https://leetcode.com/problems/daily-temperatures/) | [Count days until the next warmer temperature](daily-temperatures.md) | 2 | [Proved](daily-temperatures.md) | Any signed temperatures |
| [901](https://leetcode.com/problems/online-stock-span/) | [Measure the trailing span ending at each price](online-stock-span.md) | 4 | [Proved](online-stock-span.md) | Includes nonpositive prices |
