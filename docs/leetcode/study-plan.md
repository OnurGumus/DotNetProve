# LeetCode 75 study plan

**71 proved · 2 composed · 2 exhaustive · 75 paired solutions**

Follow the [official study plan](https://leetcode.com/studyplan/leetcode-75/) in order.
Open a problem number for its constraints or a verdict for the C# and F# proofs.
The **Input scope** column compares the public claim with the problem.
“As stated” uses the problem’s bounds. Other entries flag a broader input
range, a condition worth checking or the evidence available when only
steps have been proved. Each walkthrough gives the full bounds,
model, limitations and mutation evidence.
[How to check the assumptions](index.md#check-the-assumptions) · [How to read a verdict](index.md#read-the-results)

The verdicts count problems. For **Composed**, the prover checks the named
steps in both languages. The walkthrough supplies the remaining
argument by hand, such as how a stack handles nested repetitions. For **Exhaustive**, the runtime oracle
also checks every input in the finite domain. Neither label represents
an automated end-to-end proof of the public method.

Each solution builds without proof annotations. A time limit, missing inference or an inconclusive solver
result leaves the corresponding claim open even if the runtime tests pass.

## Array / String

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [1768](https://leetcode.com/problems/merge-strings-alternately/) | Alternate letters, then keep the remaining suffix | [Proved](merge-strings-alternately.md) | Any alphabet |
| [1071](https://leetcode.com/problems/greatest-common-divisor-of-strings/) | Find the longest block that repeats to form both strings | [Proved](greatest-common-divisor-of-strings.md) | Any alphabet |
| [1431](https://leetcode.com/problems/kids-with-the-greatest-number-of-candies/) | Mark every child who could tie or beat the current maximum | [Proved](kids-with-the-greatest-number-of-candies.md) | As stated |
| [605](https://leetcode.com/problems/can-place-flowers/) | Fit the requested planting without adjacent flowers | [Proved](can-place-flowers.md) | As stated |
| [345](https://leetcode.com/problems/reverse-vowels-of-a-string/) | Keep every non-vowel fixed while reversing the vowels | [Proved](reverse-vowels-of-a-string.md) | Includes non-ASCII text |
| [151](https://leetcode.com/problems/reverse-words-in-a-string/) | Reverse word order and normalize spaces | [Proved](reverse-words-in-a-string.md) | At least one word |
| [238](https://leetcode.com/problems/product-of-array-except-self/) | Multiply all entries except the current one | [Proved](product-of-array-except-self.md) | Exact when products fit |
| [334](https://leetcode.com/problems/increasing-triplet-subsequence/) | Detect three increasing values at increasing indices | [Proved](increasing-triplet-subsequence.md) | As stated |
| [443](https://leetcode.com/problems/string-compression/) | Encode runs in place and return the used length | [Proved](string-compression.md) | Any UTF-16 code units |

## Two Pointers

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [283](https://leetcode.com/problems/move-zeroes/) | Keep the order of nonzero values and move all zeros to the end | [Proved](move-zeroes.md) | As stated |
| [392](https://leetcode.com/problems/is-subsequence/) | Match characters in order with gaps allowed | [Proved](is-subsequence.md) | Any alphabet |
| [11](https://leetcode.com/problems/container-with-most-water/) | Maximize the area between two vertical lines | [Proved](container-with-most-water.md) | As stated |
| [1679](https://leetcode.com/problems/max-number-of-k-sum-pairs/) | Maximize disjoint pairs with the target sum | [Proved](max-number-of-k-sum-pairs.md) | As stated |

## Sliding Window

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [643](https://leetcode.com/problems/maximum-average-subarray-i/) | Find the largest mean over windows of length k | [Proved](maximum-average-subarray-i.md) | As stated |
| [1456](https://leetcode.com/problems/maximum-number-of-vowels-in-a-substring-of-given-length/) | Count the most vowels in any full window | [Proved](maximum-number-of-vowels-in-a-substring-of-given-length.md) | Any text, lowercase vowels only |
| [1004](https://leetcode.com/problems/max-consecutive-ones-iii/) | Find the longest run after at most k zero flips | [Proved](max-consecutive-ones-iii.md) | As stated |
| [1493](https://leetcode.com/problems/longest-subarray-of-1s-after-deleting-one-element/) | Maximize the run of ones after exactly one deletion | [Proved](longest-subarray-of-1s-after-deleting-one-element.md) | As stated |

## Prefix Sum

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [1732](https://leetcode.com/problems/find-the-highest-altitude/) | Include the starting elevation when finding the peak | [Proved](find-the-highest-altitude.md) | As stated |
| [724](https://leetcode.com/problems/find-pivot-index/) | Find the first position with equal sums on either side | [Proved](find-pivot-index.md) | As stated |

## Hash Map / Set

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [2215](https://leetcode.com/problems/find-the-difference-of-two-arrays/) | Keep distinct values unique to each input | [Proved](find-the-difference-of-two-arrays.md) | As stated |
| [1207](https://leetcode.com/problems/unique-number-of-occurrences/) | Check that no two values have the same frequency | [Proved](unique-number-of-occurrences.md) | As stated |
| [1657](https://leetcode.com/problems/determine-if-two-strings-are-close/) | Compare letter sets and frequency multisets | [Proved](determine-if-two-strings-are-close.md) | As stated |
| [2352](https://leetcode.com/problems/equal-row-and-column-pairs/) | Count matching row and column sequences | [Proved](equal-row-and-column-pairs.md) | Any signed integers |

## Stack

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [2390](https://leetcode.com/problems/removing-stars-from-a-string/) | Remove the nearest surviving character before each star | [Proved](proof-steps.md#removing-stars-from-a-string) | Every pop must be legal |
| [735](https://leetcode.com/problems/asteroid-collision/) | Resolve collisions until no pair can collide | [Proved](proof-steps.md#asteroid-collision) | Includes 0 or 1 asteroid |
| [394](https://leetcode.com/problems/decode-string/) | Expand nested repetitions in order | [Composed](proof-steps.md#decode-string) | Two input patterns plus frame checks |

## Queue

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [933](https://leetcode.com/problems/number-of-recent-calls/) | Count calls inside the inclusive time window | [Proved](proof-steps.md#number-of-recent-calls) | Strictly increasing times |
| [649](https://leetcode.com/problems/dota2-senate/) | Decide which party survives successive bans | [Proved](proof-steps.md#dota2-senate) | As stated |

## Linked List

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [2095](https://leetcode.com/problems/delete-the-middle-node-of-a-linked-list/) | Remove the node at index floor(n/2) | [Proved](proof-steps.md#delete-the-middle-node-of-a-linked-list) | Any finite acyclic list |
| [328](https://leetcode.com/problems/odd-even-linked-list/) | Group odd positions before even ones, preserving order | [Proved](proof-steps.md#odd-even-linked-list) | Any finite acyclic list |
| [206](https://leetcode.com/problems/reverse-linked-list/) | Reverse the chain using exactly the original nodes | [Proved](reverse-linked-list.md) | Any finite acyclic list |
| [2130](https://leetcode.com/problems/maximum-twin-sum-of-a-linked-list/) | Maximize the sum of opposite nodes | [Proved](proof-steps.md#maximum-twin-sum-of-a-linked-list) | Includes odd lengths |

## Binary Tree - DFS

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [104](https://leetcode.com/problems/maximum-depth-of-binary-tree/) | Count nodes on the longest root-to-leaf path | [Proved](proof-steps.md#maximum-depth-of-binary-tree) | Depth bounded by 10,000 |
| [872](https://leetcode.com/problems/leaf-similar-trees/) | Compare the two leaf sequences in order | [Proved](proof-steps.md#leaf-similar-trees) | Any signed leaf values |
| [1448](https://leetcode.com/problems/count-good-nodes-in-binary-tree/) | Count nodes that match or exceed every ancestor | [Proved](proof-steps.md#count-good-nodes-in-binary-tree) | Unrestricted node values |
| [437](https://leetcode.com/problems/path-sum-iii/) | Count downward paths with a target sum | [Proved](proof-steps.md#path-sum-iii) | Unrestricted targets |
| [1372](https://leetcode.com/problems/longest-zigzag-path-in-a-binary-tree/) | Maximize edges along an alternating path | [Proved](proof-steps.md#longest-zigzag-path-in-a-binary-tree) | Values unrestricted |
| [236](https://leetcode.com/problems/lowest-common-ancestor-of-a-binary-tree/) | Find the deepest shared ancestor | [Proved](proof-steps.md#lowest-common-ancestor-of-a-binary-tree) | Distinct objects of the concrete node type |

## Binary Tree - BFS

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [199](https://leetcode.com/problems/binary-tree-right-side-view/) | Select the rightmost visible node on each level | [Proved](proof-steps.md#binary-tree-right-side-view) | Unrestricted node values |
| [1161](https://leetcode.com/problems/maximum-level-sum-of-a-binary-tree/) | Find the earliest level with the largest sum | [Proved](proof-steps.md#maximum-level-sum-of-a-binary-tree) | As stated |

## Binary Search Tree

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [700](https://leetcode.com/problems/search-in-a-binary-search-tree/) | Return the subtree rooted at the requested key | [Proved](proof-steps.md#search-in-a-binary-search-tree) | Any finite strict BST |
| [450](https://leetcode.com/problems/delete-node-in-a-bst/) | Delete one key and keep the remaining keys in search order | [Proved](delete-node-in-a-bst.md) | Any finite strict BST |

## Graphs - DFS

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [841](https://leetcode.com/problems/keys-and-rooms/) | Check whether the available keys unlock every room | [Proved](proof-steps.md#keys-and-rooms) | Allows repeated keys |
| [547](https://leetcode.com/problems/number-of-provinces/) | Count groups of connected cities | [Proved](proof-steps.md#number-of-provinces) | Allows zero diagonal entries |
| [1466](https://leetcode.com/problems/reorder-routes-to-make-all-paths-lead-to-the-city-zero/) | Minimize edge reversals needed to reach the capital | [Proved](proof-steps.md#reorder-routes-to-make-all-paths-lead-to-the-city-zero) | Underlying graph must be a tree |
| [399](https://leetcode.com/problems/evaluate-division/) | Infer ratios along paths and detect missing answers | [Composed](proof-steps.md#evaluate-division) | Decision and rounding steps |

## Graphs - BFS

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [1926](https://leetcode.com/problems/nearest-exit-from-entrance-in-maze/) | Minimize steps to a boundary other than the entrance | [Proved](proof-steps.md#nearest-exit-from-entrance-in-maze) | Open entrance required |
| [994](https://leetcode.com/problems/rotting-oranges/) | Determine when the last fresh orange rots | [Proved](proof-steps.md#rotting-oranges) | Distinct row arrays required |

## Heap / Priority Queue

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [215](https://leetcode.com/problems/kth-largest-element-in-an-array/) | Select the kth largest value including duplicates | [Proved](proof-steps.md#kth-largest-element-in-an-array) | As stated |
| [2336](https://leetcode.com/problems/smallest-number-in-infinite-set/) | Track the smallest available positive integer after removals and returns | [Proved](proof-steps.md#smallest-number-in-infinite-set) | At most 1,000 calls |
| [2542](https://leetcode.com/problems/maximum-subsequence-score/) | Maximize a subsequence sum times its paired minimum | [Proved](proof-steps.md#maximum-subsequence-score) | Arrays may coincide |
| [2462](https://leetcode.com/problems/total-cost-to-hire-k-workers/) | Apply the hiring rule with the correct tie break | [Proved](proof-steps.md#total-cost-to-hire-k-workers) | As stated |

## Binary Search

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [374](https://leetcode.com/problems/guess-number-higher-or-lower/) | Locate a hidden number using directional feedback | [Proved](proof-steps.md#guess-number-higher-or-lower) | Fixed hidden number |
| [2300](https://leetcode.com/problems/successful-pairs-of-spells-and-potions/) | Count products meeting a threshold for each spell | [Proved](proof-steps.md#successful-pairs-of-spells-and-potions) | Includes negative potions |
| [162](https://leetcode.com/problems/find-peak-element/) | Find an index strictly above its neighbors | [Proved](proof-steps.md#find-peak-element) | Adjacent values differ |
| [875](https://leetcode.com/problems/koko-eating-bananas/) | Minimize the eating rate that meets the deadline | [Proved](proof-steps.md#koko-eating-bananas) | At least one hour per pile |

## Backtracking

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [17](https://leetcode.com/problems/letter-combinations-of-a-phone-number/) | Enumerate all keypad spellings | [Exhaustive](proof-steps.md#letter-combinations-of-a-phone-number) | Oracle also covers empty input |
| [216](https://leetcode.com/problems/combination-sum-iii/) | Enumerate distinct digit sets of the required size and sum | [Exhaustive](proof-steps.md#combination-sum-iii) | Oracle covers all 480 inputs |

## One-dimensional dynamic programming

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [1137](https://leetcode.com/problems/n-th-tribonacci-number/) | Sum three preceding terms with the correct base cases | [Proved](proof-steps.md#n-th-tribonacci-number) | As stated |
| [746](https://leetcode.com/problems/min-cost-climbing-stairs/) | Minimize the cost of reaching the top step | [Proved](proof-steps.md#min-cost-climbing-stairs) | As stated |
| [198](https://leetcode.com/problems/house-robber/) | Maximize the sum over nonadjacent houses | [Proved](house-robber.md) | As stated |
| [790](https://leetcode.com/problems/domino-and-tromino-tiling/) | Count tilings of a two-row board | [Proved](proof-steps.md#domino-and-tromino-tiling) | As stated |

## Multidimensional dynamic programming

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [62](https://leetcode.com/problems/unique-paths/) | Count paths using only down and right moves | [Proved](proof-steps.md#unique-paths) | At most 2 billion paths guaranteed |
| [1143](https://leetcode.com/problems/longest-common-subsequence/) | Maximize the length of a shared subsequence | [Proved](proof-steps.md#longest-common-subsequence) | Includes empty strings |
| [714](https://leetcode.com/problems/best-time-to-buy-and-sell-stock-with-transaction-fee/) | Maximize trading profit after fees | [Proved](proof-steps.md#best-time-to-buy-and-sell-stock-with-transaction-fee) | As stated |
| [72](https://leetcode.com/problems/edit-distance/) | Minimize insertions, deletions and substitutions | [Proved](proof-steps.md#edit-distance) | Any alphabet |

## Bit Manipulation

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [338](https://leetcode.com/problems/counting-bits/) | Count set bits for every integer through n | [Proved](proof-steps.md#counting-bits) | As stated |
| [136](https://leetcode.com/problems/single-number/) | Recover the sole unpaired value | [Proved](proof-steps.md#single-number) | Pairs plus one singleton |
| [1318](https://leetcode.com/problems/minimum-flips-to-make-a-or-b-equal-to-c/) | Minimize bit changes needed for the target OR | [Proved](proof-steps.md#minimum-flips-to-make-a-or-b-equal-to-c) | As stated |

## Trie

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [208](https://leetcode.com/problems/implement-trie-prefix-tree/) | Distinguish complete words from their prefixes | [Proved](implement-trie.md) | Any finite call count |
| [1268](https://leetcode.com/problems/search-suggestions-system/) | Return the first three matching products per prefix | [Proved](proof-steps.md#search-suggestions-system) | Allows duplicate or empty products |

## Intervals

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [435](https://leetcode.com/problems/non-overlapping-intervals/) | Remove the fewest intervals to eliminate overlaps | [Proved](proof-steps.md#non-overlapping-intervals) | Full signed integer range |
| [452](https://leetcode.com/problems/minimum-number-of-arrows-to-burst-balloons/) | Hit all closed intervals with the fewest points | [Proved](proof-steps.md#minimum-number-of-arrows-to-burst-balloons) | As stated |

## Monotonic Stack

| Problem | Goal | Proof | Input scope |
| --- | --- | --- | --- |
| [739](https://leetcode.com/problems/daily-temperatures/) | Count days until the next warmer temperature | [Proved](proof-steps.md#daily-temperatures) | Any signed temperatures |
| [901](https://leetcode.com/problems/online-stock-span/) | Measure the trailing span ending at each price | [Proved](proof-steps.md#online-stock-span) | Includes nonpositive prices |
