# How independent is each proof?

A second copy of a loop can repeat the same mistake. Start by asking what
wrong answer the proof would reject. In [Highest Altitude](find-the-highest-altitude.md),
a value above every point still fails unless the ride actually reaches it.
Computing the heights is useful. Repeating the running maximum would add little.

Read the **main check** column as a guide to the argument in both languages.

- **Property, positions and identity** describe acceptable outputs directly.
- **Optimality** requires a feasible answer and a reason no competitor improves it.
- **History** relates an operation to earlier calls or choices.
- **Enumeration** covers a finite domain. Its bounds are part of the claim.
- **Reference and recurrence** share some problem structure with the solution.
  Check the initial state, transitions and whether the stated bounds permit a
  model for every input. A proof against a table relies on that model.

Runtime tests provide a separate way to challenge the model on the inputs they
exercise. They cannot turn an unresolved solver check into a proof. Follow a
lesson link for its domain, supporting lemmas and deliberate mistake.

## Array / String

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [1768. Merge Strings Alternately](merge-strings-alternately.md) | Positions | Derive the source and offset from an output index, including the longer tail. |
| [1071. Greatest Common Divisor of Strings](greatest-common-divisor-of-strings.md) | Optimality | A block must repeat to form both inputs. Compare its length with any other common repeating block. |
| [1431. Kids With the Greatest Number of Candies](kids-with-the-greatest-number-of-candies.md) | Property | Compare each child's new total with the original field. A tie must qualify. |
| [605. Can Place Flowers](can-place-flowers.md) | Optimality | Check a capacity table against any legal placement. The spacing restriction applies to existing flowers too. |
| [345. Reverse Vowels of a String](reverse-vowels-of-a-string.md) | Positions | Pair vowel ranks from opposite ends and require all other positions to stay fixed. |
| [151. Reverse Words in a String](reverse-words-in-a-string.md) | Positions | Track a source letter by its suffix counts. Check separator positions and exact length separately. |
| [238. Product of Array Except Self](product-of-array-except-self.md) | Reference | Both scans use partial products. The short runtime cases omit each index directly. Distinguish wraparound from exact multiplication. |
| [334. Increasing Triplet Subsequence](increasing-triplet-subsequence.md) | Property | Search for three increasing indices with strictly increasing values. This tests both the positive and the negative answer. |
| [443. String Compression](string-compression.md) | Positions | Select a run and an output slot. Check its symbol or decimal digit and the reported length. |

## Two Pointers

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [283. Move Zeroes](move-zeroes.md) | Positions | Count earlier zeroes to locate each retained item. The suffix must contain only zeroes. |
| [392. Is Subsequence](is-subsequence.md) | Reference | Use reachable prefix lengths to check the greedy scan. One text position cannot supply two matches. |
| [11. Container With Most Water](container-with-most-water.md) | Optimality | Compare the selected area with the best over all endpoint pairs. The reference has no pointer elimination rule. |
| [1679. Max Number of K-Sum Pairs](max-number-of-k-sum-pairs.md) | Optimality | Complement frequencies bound the number of pairs. Equal partners consume two occurrences. |

## Sliding Window

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [643. Maximum Average Subarray I](maximum-average-subarray-i.md) | Optimality | Compare all fixed-length window sums before division. Casting before division keeps the fractional part. |
| [1456. Maximum Number of Vowels in a Substring of Given Length](maximum-number-of-vowels-in-a-substring-of-given-length.md) | Optimality | Count actual vowels in candidate windows. An upper bound alone would allow a result of the window length every time. |
| [1004. Max Consecutive Ones III](max-consecutive-ones-iii.md) | Optimality | Compare with any interval whose zero count fits the budget. Count flips on the original input. |
| [1493. Longest Subarray of 1's After Deleting One Element](longest-subarray-of-1s-after-deleting-one-element.md) | Optimality | Charge one deletion even in a window of all ones. A zero-free array catches the optional-deletion mistake. |

## Prefix Sum

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [1732. Find the Highest Altitude](find-the-highest-altitude.md) | Optimality | Share prefix sums only. Every point must be at most the answer and some point must attain it, including the start. |
| [724. Find Pivot Index](find-pivot-index.md) | Positions | Compare the sums on either side and exclude every earlier tie. A missing answer rules out all positions. |

## Hash Map / Set

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [2215. Find the Difference of Two Arrays](find-the-difference-of-two-arrays.md) | Property | Ask about arbitrary values in both directions. Strict order also excludes duplicates. |
| [1207. Unique Number of Occurrences](unique-number-of-occurrences.md) | Property | Compare the frequencies of distinct present keys. Equal counts for absent keys are irrelevant. |
| [1657. Determine if Two Strings Are Close](determine-if-two-strings-are-close.md) | Property | Keep the letter set and the multiset of positive frequencies. Either check alone accepts impossible conversions. |
| [2352. Equal Row and Column Pairs](equal-row-and-column-pairs.md) | Reference | Both sides enumerate row and column pairs. The proof uses whole-sequence equality. Runtime tests group equal rows by content. |

## Stack

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [2390. Removing Stars From a String](removing-stars-from-a-string.md) | Positions | Prefix balance describes legal erasures. Trace which letters survive and in what order. |
| [735. Asteroid Collision](asteroid-collision.md) | Reference | Describe a whole destroyed suffix and its stopping boundary. The stack processes one collision at a time. |
| [394. Decode String](decode-string.md) | Reference | The proof shares the nesting structure. Check decimal places, repetition and restoration of the saved parent independently. |

## Queue

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [933. Number of Recent Calls](number-of-recent-calls.md) | History | Count timestamps inside the inclusive interval. Test the oldest permitted millisecond. |
| [649. Dota2 Senate](dota2-senate.md) | Reference | Compare queue tickets with a recursive banning game. Check the strategy against arbitrary legal opposing choices. |

## Linked List

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [2095. Delete the Middle Node of a Linked List](delete-the-middle-node-of-a-linked-list.md) | Identity | Compare the surviving node identities with two slices of the original list. Even lengths remove the later middle. |
| [328. Odd Even Linked List](odd-even-linked-list.md) | Identity | Use original positions to separate odd and even nodes while preserving order inside each group. |
| [206. Reverse Linked List](reverse-linked-list.md) | Identity | Compare node identities in reverse snapshot order. Equal values cannot hide a lost node. |
| [2130. Maximum Twin Sum of a Linked List](maximum-twin-sum-of-a-linked-list.md) | Optimality | Pair opposite positions in the original values. Compare the maximum across all such pairs. |

## Binary Tree - DFS

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [104. Maximum Depth of Binary Tree](maximum-depth-of-binary-tree.md) | Recurrence | The child-depth rule shares the recursive structure. Root-to-node path lengths give a separate runtime check. |
| [872. Leaf-Similar Trees](leaf-similar-trees.md) | Reference | Compare ordered leaf sequences. Internal values and tree shape may differ. |
| [1448. Count Good Nodes in Binary Tree](count-good-nodes-in-binary-tree.md) | Reference | A node qualifies against all its ancestors. Runtime tests inspect explicit paths and include ties. |
| [437. Path Sum III](path-sum-iii.md) | Reference | Count matching ancestor prefixes on the current branch. Runtime tests sum actual paths from their endpoints. |
| [1372. Longest ZigZag Path in a Binary Tree](longest-zigzag-path-in-a-binary-tree.md) | Recurrence | Check how a path extends in each direction. Runtime tests walk from every start in both directions. |
| [236. Lowest Common Ancestor of a Binary Tree](lowest-common-ancestor-of-a-binary-tree.md) | Identity | Check containment of both original nodes and select the first qualifying subtree in postorder. |

## Binary Tree - BFS

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [199. Binary Tree Right Side View](binary-tree-right-side-view.md) | Positions | Group by depth and select the rightmost node. Child order matters even when the depth is correct. |
| [1161. Maximum Level Sum of a Binary Tree](maximum-level-sum-of-a-binary-tree.md) | Optimality | Use totals by depth and select the earliest maximum. Negative levels and ties challenge the initial choice. |

## Binary Search Tree

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [700. Search in a Binary Search Tree](search-in-a-binary-search-tree.md) | Identity | Relate membership to the original node. Read-only descent and unique keys exclude replacement nodes. |
| [450. Delete Node in a BST](delete-node-in-a-bst.md) | Property | Check the remaining key set and the ordering invariant. Several replacement shapes are legal. |

## Graphs - DFS

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [841. Keys and Rooms](keys-and-rooms.md) | Property | Use directed reachability from room zero. Unreachable cycles may supply each other with keys. |
| [547. Number of Provinces](number-of-provinces.md) | Property | Count connected components via reachability. A repeated edge must not contribute another component. |
| [1466. Reorder Routes to Make All Paths Lead to the City Zero](reorder-routes-to-make-all-paths-lead-to-the-city-zero.md) | Property | Cut each tree edge and check whether its direction prevents the far side from reaching zero. |
| [399. Evaluate Division](evaluate-division.md) | Reference | Compare graph ratios using exact values of stored inputs and check final rounding. Missing variables need their own rule. |

## Graphs - BFS

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [1926. Nearest Exit from Entrance in Maze](nearest-exit-from-entrance-in-maze.md) | Optimality | Take the minimum positive boundary distance. A boundary entrance cannot serve as its own exit. |
| [994. Rotting Oranges](rotting-oranges.md) | Optimality | Use distances from all initial sources. Unreachable fruit and no fresh fruit require different answers. |

## Heap / Priority Queue

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [215. Kth Largest Element in an Array](kth-largest-element-in-an-array.md) | Property | Count items strictly above and at least as large as the proposed answer. Duplicates occupy separate ranks. |
| [2336. Smallest Number in Infinite Set](smallest-number-in-infinite-set.md) | History | Track membership over the observable range. The call bound guarantees a present value in that range. |
| [2542. Maximum Subsequence Score](maximum-subsequence-score.md) | Optimality | Check a selection of the required size against competitors. The sorting and priority ordering assumptions still matter. |
| [2462. Total Cost to Hire K Workers](total-cost-to-hire-k-workers.md) | History | Check the winner in the union of the two windows, with original indices breaking ties. Overlap must not duplicate workers. |

## Binary Search

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [374. Guess Number Higher or Lower](guess-number-higher-or-lower.md) | Property | The judge fixes one hidden number for every query. Compare directly with that number. |
| [2300. Successful Pairs of Spells and Potions](successful-pairs-of-spells-and-potions.md) | Positions | Count qualifying products at each original spell. Track repeated potions and allow both input arrays to coincide. |
| [162. Find Peak Element](find-peak-element.md) | Property | Require a valid position above each actual neighbor. Any qualifying peak is acceptable. |
| [875. Koko Eating Bananas](koko-eating-bananas.md) | Optimality | Count rounded hours at a candidate speed. Check feasibility and rule out a slower feasible speed. |

## Backtracking

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [17. Letter Combinations of a Phone Number](letter-combinations-of-a-phone-number.md) | Enumeration | A literal keypad defines the Cartesian product. Check every spelling for the finite input domain. |
| [216. Combination Sum III](combination-sum-iii.md) | Enumeration | Represent rows by masks and compare against all valid subsets. Check order within rows and reject duplicates. |

## One-dimensional dynamic programming

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [1137. N-th Tribonacci Number](n-th-tribonacci-number.md) | Recurrence | Anchor three seeds and relate four calls. Runtime tests count ordered compositions for every allowed index. |
| [746. Min Cost Climbing Stairs](min-cost-climbing-stairs.md) | Optimality | A legal last jump must attain the table cost. An arbitrary paid-stair mask checks that no legal path costs less. |
| [198. House Robber](house-robber.md) | Optimality | Bound the payout for any nonadjacent selection and reconstruct a selection that earns it. |
| [790. Domino and Tromino Tiling](domino-and-tromino-tiling.md) | Recurrence | Relate the board recurrence to exposed corners. The runtime model tracks a board missing one corner separately. |

## Multidimensional dynamic programming

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [62. Unique Paths](unique-paths.md) | Recurrence | Anchor both borders and sum predecessor counts. Runtime tests count arrangements of moves with binomial coefficients. |
| [1143. Longest Common Subsequence](longest-common-subsequence.md) | Recurrence | Require a real predecessor and bound both alternatives on mismatch. Runtime tests intersect sets of subsequences. |
| [714. Best Time to Buy and Sell Stock with Transaction Fee](best-time-to-buy-and-sell-stock-with-transaction-fee.md) | Recurrence | Each state must attain a legal choice and dominate both alternatives. Runtime tests enumerate complete trading plans. |
| [72. Edit Distance](edit-distance.md) | Recurrence | On mismatch require a cheapest legal edit. Runtime tests find shortest paths through single edits of words. |

## Bit Manipulation

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [338. Counting Bits](counting-bits.md) | Recurrence | Division and remainder express the same bit decomposition as shifts and masks. Runtime tests compare with population count. |
| [136. Single Number](single-number.md) | Property | Count occurrences of an arbitrary bit in the input and check parity. Include the sign bit. |
| [1318. Minimum Flips to Make a OR b Equal to c](minimum-flips-to-make-a-or-b-equal-to-c.md) | Optimality | Check the cheapest repair for each bit column. One flip affects only one column. |

## Trie

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [208. Implement Trie](implement-trie.md) | History | Distinguish terminal words from reachable prefixes. Inserting a longer word need not insert the shorter word. |
| [1268. Search Suggestions System](search-suggestions-system.md) | Reference | Sort, filter and take three for each prefix. The shrinking search range must agree with that query. |

## Intervals

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [435. Non-overlapping Intervals](non-overlapping-intervals.md) | Optimality | A packing and an equally sized covering certify the number retained. Touching intervals can coexist. |
| [452. Minimum Number of Arrows to Burst Balloons](minimum-number-of-arrows-to-burst-balloons.md) | Optimality | Match a covering to disjoint intervals that require distinct arrows. Shared endpoints permit one shot. |

## Monotonic Stack

| Lesson | Main check | What to look for |
| --- | --- | --- |
| [739. Daily Temperatures](daily-temperatures.md) | Positions | Check that the reported day is warmer and every intervening day fails. Zero rules out any later warmer day. |
| [901. Online Stock Span](online-stock-span.md) | History | Check the full qualifying suffix and the preceding price. An equal price still belongs inside the span. |
