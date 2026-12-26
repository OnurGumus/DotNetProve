# Proving a solution in steps

Start with the [study plan](study-plan.md) or choose a topic below. Each example has the same public behavior and runtime tests in C# and F#. Run a pair from the repository root with the [prerequisites](index.md#run-a-proof) installed.

```sh
python3 examples/algorithms/check.py SearchBST RecentCounter
python3 examples/algorithms/check.py --fsharp SearchBST RecentCounter
```

**Proved** covers the stated public behavior under the problem's input and resource assumptions. **Partial** identifies a verified step and names the remaining obligation. Each named check ran at 32 and 64 bits in both languages. The reasoning beside a partial result explains how the step fits the algorithm. The runtime tests exercise the complete implementation.

[Stacks](#stacks) · [Queues](#queues) · [Linked lists](#linked-lists) · [Binary trees](#binary-trees) · [Graphs](#graphs) · [Grid searches](#grid-searches) · [Selection and priority queues](#selection-and-priority-queues)

[Binary search](#binary-search) · [Backtracking](#backtracking) · [One-dimensional dynamic programming](#one-dimensional-dynamic-programming) · [Multidimensional dynamic programming](#multidimensional-dynamic-programming) · [Bit manipulation](#bit-manipulation) · [Prefix search](#prefix-search) · [Intervals](#intervals) · [Monotonic stacks](#monotonic-stacks)

## Try breaking a proof

A useful check should reject a small mistake. Each of these edits to a local
copy of the C# solution failed at both widths. Make one change at a time
and leave the specification alone.

| Problem | Change in the solution | What the proof catches |
| --- | --- | --- |
| [Delete the Middle Node](#delete-the-middle-node-of-a-linked-list) | Set `slow.next` to null. | With A, B, C, removing B also loses C. |
| [Odd Even Linked List](#odd-even-linked-list) | Set the last odd link to null. | A two-node list loses its second node. |
| [Kth Largest](#kth-largest-element-in-an-array) | Require strictly more than k hits to advance `low`. | Exactly k hits would move `high` to a feasible value, breaking its invariant. |

## Stacks

### Removing Stars From a String

[2390](https://leetcode.com/problems/removing-stars-from-a-string/) · **Proved** · [C# solution](../../examples/algorithms/RemoveStars/Solution.cs) · [C# proof](../../examples/algorithms/RemoveStars/Proof.cs) · [F# solution](../../examples/algorithms/RemoveStars/Solution.fs) · [F# proof](../../examples/algorithms/RemoveStars/Proof.fs) · [Tests](../../examples/algorithms/RemoveStars/Program.cs)

Read `ab*c` from left to right. The stack depths are 0, 1, 2, 1, 2. Both `b` and `c` occupy slot 1, but only `c` survives. Returning to depth 1 after reading `b` identifies exactly when that letter was erased.

`SurvivingPrefix` accepts a proof-only table of prefix balances. Its initial zero and unit steps determine it uniquely. Nonnegative balances express the problem's guarantee that each pop is legal. For each slot below the final height, take the last upward step from that slot. It exists because the depth starts at zero and moves by one. The proof checks the final length and the character at every such surviving position. Neither the table nor the observed index directs a write.

### Asteroid Collision

[735](https://leetcode.com/problems/asteroid-collision/) · **Partial** · [C# solution](../../examples/algorithms/AsteroidCollision/Solution.cs) · [C# proof](../../examples/algorithms/AsteroidCollision/Proof.cs) · [F# solution](../../examples/algorithms/AsteroidCollision/Solution.fs) · [F# proof](../../examples/algorithms/AsteroidCollision/Proof.fs) · [Tests](../../examples/algorithms/AsteroidCollision/Program.cs)

In `[8, 2, -5]`, the last asteroid first destroys 2 and then meets 8. A collision can happen only at a positive followed by a negative. The stack already has no such pair before the next arrival, so each pop exposes the only possible new collision. Every push can pay for at most one pop. The tests resolve collisions from the opposite end over all 65,536 eight-item inputs drawn from four signed sizes.

**Checked by `CollisionOutcome`** — The sign selects the larger magnitude. Equal magnitudes give neither survivor.

**Still open** — The outer loop must revisit each exposed pair and preserve the order of survivors.

### Decode String

[394](https://leetcode.com/problems/decode-string/) · **Partial** · [C# solution](../../examples/algorithms/DecodeString/Solution.cs) · [C# proof](../../examples/algorithms/DecodeString/Proof.cs) · [F# solution](../../examples/algorithms/DecodeString/Solution.fs) · [F# proof](../../examples/algorithms/DecodeString/Proof.fs) · [Tests](../../examples/algorithms/DecodeString/Program.cs)

In `2[x3[ab]]`, close the inner block before repeating the outer one. Each saved frame holds the text preceding an opening bracket and the number of copies due when it closes. The current buffer contains the decoded prefix at the current nesting depth. The digit proof covers every prefix of counts through 300, including zeroes inside a count such as 101.

**Checked by `DecimalPlace`** — Recover both the prefix and the final digit from the new repeat count.

**Still open** — The parser must match nested brackets, restore each parent and append the decoded child the requested number of times.

## Queues

### Number of Recent Calls

[933](https://leetcode.com/problems/number-of-recent-calls/) · **Proved** · [C# solution](../../examples/algorithms/RecentCounter/Solution.cs) · [C# proof](../../examples/algorithms/RecentCounter/Proof.cs) · [F# solution](../../examples/algorithms/RecentCounter/Solution.fs) · [F# proof](../../examples/algorithms/RecentCounter/Proof.fs) · [Tests](../../examples/algorithms/RecentCounter/Program.cs)

With calls at 1, 100, 3001 and 3002 the answers are 1, 2, 3 and 3. At 3001 the first call is exactly 3,000 milliseconds old and still counts. The next call removes it.

`EmptyHistory` checks the initial cursors and capacity. `InclusiveWindow` checks a whole `Ping` with any previously expired prefix, any available append slot and any old position. Appending preserves the earlier timestamps. The first retained time is in range, every preceding time has expired and the returned count equals the suffix length. Increasing timestamps ensure all later entries qualify and an expired entry stays expired at the next call. The 10,000-call limit supplies the free slot.

### Dota2 Senate

[649](https://leetcode.com/problems/dota2-senate/) · **Partial** · [C# solution](../../examples/algorithms/Dota2Senate/Solution.cs) · [C# proof](../../examples/algorithms/Dota2Senate/Proof.cs) · [F# solution](../../examples/algorithms/Dota2Senate/Solution.fs) · [F# proof](../../examples/algorithms/Dota2Senate/Proof.fs) · [Tests](../../examples/algorithms/Dota2Senate/Program.cs)

In `RDD`, the first R removes the next D. The remaining D acts before R's next turn. Removing the earliest opponent delays the next possible hostile turn at least as long as removing a later opponent. The two queues store turn numbers. If there are `n` seats, a winner at turn `i` returns at `i + n`, after the outstanding turns. Every contest eliminates one senator.

**Checked by `NextRound`** — The earliest senator keeps their seat and returns after every pending turn within the round.

**Still open** — The two queues must preserve turn order, and banning the earliest opponent must be optimal.

## Linked lists

### Delete the Middle Node of a Linked List

[2095](https://leetcode.com/problems/delete-the-middle-node-of-a-linked-list/) · **Proved** · [C# solution](../../examples/algorithms/DeleteMiddle/Solution.cs) · [C# proof](../../examples/algorithms/DeleteMiddle/Proof.cs) · [F# solution](../../examples/algorithms/DeleteMiddle/Solution.fs) · [F# proof](../../examples/algorithms/DeleteMiddle/Proof.fs) · [Tests](../../examples/algorithms/DeleteMiddle/Program.cs)

For five nodes, removing position 2 requires editing position 1. Give the fast pointer a lead of two nodes. The slow pointer advances once per complete pair in the remaining suffix. For every length of at least two, this is exactly one position before the later middle. A singleton has no predecessor and returns null. The tests compare original objects, including repeated values.

**Checked by `RemovesExactlyMiddle`** — Split the original snapshot at `n / 2`. Keep the prefix, skip the first node of the suffix, then join the two pieces. Comparing objects catches a solution that deletes the wrong copy of a repeated value.

### Odd Even Linked List

[328](https://leetcode.com/problems/odd-even-linked-list/) · **Proved** · [C# solution](../../examples/algorithms/OddEvenList/Solution.cs) · [C# proof](../../examples/algorithms/OddEvenList/Proof.cs) · [F# solution](../../examples/algorithms/OddEvenList/Solution.fs) · [F# proof](../../examples/algorithms/OddEvenList/Proof.fs) · [Tests](../../examples/algorithms/OddEvenList/Program.cs)

Label the nodes A through E. After the first two edits A points to C and B points to D. Keep B separately so the final odd node can reconnect to the start of the even list. The two partial lists grow in original order. The final join produces A, C, E, B, D.

**Checked by `StablePositions`** — Filter the snapshot twice. Zero-based indices 0, 2, 4 give the odd positions and 1, 3 give the even positions. Concatenating the filters fixes every link, including the join at E and the null tail at D.

### Maximum Twin Sum of a Linked List

[2130](https://leetcode.com/problems/maximum-twin-sum-of-a-linked-list/) · **Partial** · [C# solution](../../examples/algorithms/PairSum/Solution.cs) · [C# proof](../../examples/algorithms/PairSum/Proof.cs) · [F# solution](../../examples/algorithms/PairSum/Solution.fs) · [F# proof](../../examples/algorithms/PairSum/Proof.fs) · [Tests](../../examples/algorithms/PairSum/Program.cs)

For `[5, 4, 2, 1]`, the two sums are 6 and 6. The reflected index `n - 1 - i` pairs the two halves without overlap. A prefix invariant identifies every entry of the sums array. The specification checks both an upper bound on all pairs and the existence of a pair reaching it. The test oracle zips the values with their reverse.

**Checked by `TwinMaximum`** — The maximum bounds every twin sum and is attained by at least one pair.

**Still open** — The snapshot must contain every linked value in order.

## Binary trees

### Maximum Depth of Binary Tree

[104](https://leetcode.com/problems/maximum-depth-of-binary-tree/) · **Partial** · [C# solution](../../examples/algorithms/MaxDepth/Solution.cs) · [C# proof](../../examples/algorithms/MaxDepth/Proof.cs) · [F# solution](../../examples/algorithms/MaxDepth/Solution.fs) · [F# proof](../../examples/algorithms/MaxDepth/Proof.fs) · [Tests](../../examples/algorithms/MaxDepth/Program.cs)

An empty tree contributes zero. A nonempty path visits the current node and continues into at most one child. By induction, one of those children supplies a path as long as its computed height. Adding one to the larger height therefore gives an attainable upper bound. A leaf has height one. The recursive code needs enough call stack for the tree height.

**Checked by `LongestExtension`** — An extended path attains the reported height and neither child can extend farther.

**Still open** — Structural induction must connect the empty case and both recursive calls to the child heights.

### Leaf-Similar Trees

[872](https://leetcode.com/problems/leaf-similar-trees/) · **Partial** · [C# solution](../../examples/algorithms/LeafSimilar/Solution.cs) · [C# proof](../../examples/algorithms/LeafSimilar/Proof.cs) · [F# solution](../../examples/algorithms/LeafSimilar/Solution.fs) · [F# proof](../../examples/algorithms/LeafSimilar/Proof.fs) · [Tests](../../examples/algorithms/LeafSimilar/Program.cs)

A single internal node inserted above a leaf can change the shape without changing the leaf sequence. Traverse left before right and emit a value only when neither child exists. Pushing right first on a stack achieves the same order. The comparison checks every position, including duplicates, and rejects a shorter matching prefix.

**Checked by `LeafOrder`** — The comparison accepts exactly sequences with equal lengths and corresponding entries.

**Still open** — The traversals must extract every leaf exactly once in left-to-right order.

### Count Good Nodes in Binary Tree

[1448](https://leetcode.com/problems/count-good-nodes-in-binary-tree/) · **Partial** · [C# solution](../../examples/algorithms/GoodNodes/Solution.cs) · [C# proof](../../examples/algorithms/GoodNodes/Proof.cs) · [F# solution](../../examples/algorithms/GoodNodes/Solution.fs) · [F# proof](../../examples/algorithms/GoodNodes/Proof.fs) · [Tests](../../examples/algorithms/GoodNodes/Program.cs)

On a path `3 → 1 → 3`, both 3s count. Pass the maximum of the current value and all ancestors to each child. The current value equals that maximum exactly when it qualifies. Giving each pending branch its own maximum prevents a large value on the left from hiding good nodes on the right.

**Checked by `AncestorThreshold`** — The threshold dominates every ancestor and equals the current value exactly for good nodes.

**Still open** — The stack must propagate the right threshold down each branch and count each node once.

### Path Sum III

[437](https://leetcode.com/problems/path-sum-iii/) · **Partial** · [C# solution](../../examples/algorithms/PathSum/Solution.cs) · [C# proof](../../examples/algorithms/PathSum/Proof.cs) · [F# solution](../../examples/algorithms/PathSum/Solution.fs) · [F# proof](../../examples/algorithms/PathSum/Proof.fs) · [Tests](../../examples/algorithms/PathSum/Program.cs)

For target zero on a three-node chain of zeroes there are six paths. Equal prefix sums at different depths identify distinct starts. Look up the prefix minus the target before adding the current prefix, to exclude empty paths. Remove this contribution when returning to the parent. Signed 64-bit sums accommodate a thousand nodes worth a billion each.

**Checked by `PathDifference`** — Subtracting a matching ancestor prefix leaves exactly the target, even for negative totals.

**Still open** — The table must contain the multiplicities of prefixes on the current branch only.

### Longest ZigZag Path in a Binary Tree

[1372](https://leetcode.com/problems/longest-zigzag-path-in-a-binary-tree/) · **Partial** · [C# solution](../../examples/algorithms/LongestZigZag/Solution.cs) · [C# proof](../../examples/algorithms/LongestZigZag/Proof.cs) · [F# solution](../../examples/algorithms/LongestZigZag/Solution.fs) · [F# proof](../../examples/algorithms/LongestZigZag/Proof.fs) · [Tests](../../examples/algorithms/LongestZigZag/Program.cs)

For a path with directions left, left, right, the longest alternating suffix has two edges. Store lengths ending with a left and with a right edge. Moving left extends the second length and resets the first alternative for the opposite direction to zero. This lets a new path start at any node. The test oracle tries both starting directions from every node.

**Checked by `AlternatingExtension`** — Extending an attainable maximum dominates every legal extension by one edge.

**Still open** — The traversal must pass the opposite length, reset the other one and consider every endpoint.

### Lowest Common Ancestor of a Binary Tree

[236](https://leetcode.com/problems/lowest-common-ancestor-of-a-binary-tree/) · **Partial** · [C# solution](../../examples/algorithms/LowestCommonAncestor/Solution.cs) · [C# proof](../../examples/algorithms/LowestCommonAncestor/Proof.cs) · [F# solution](../../examples/algorithms/LowestCommonAncestor/Solution.fs) · [F# proof](../../examples/algorithms/LowestCommonAncestor/Proof.fs) · [Tests](../../examples/algorithms/LowestCommonAncestor/Program.cs)

Use bit 0 for the first target and bit 1 for the second. A completed subtree has mask 3 exactly when it contains both. Finishing children before their parent ensures the first complete mask identifies the deepest common ancestor. Including the current node in the mask handles an ancestor that is itself a target.

**Checked by `BothTargets`** — The combined mask is complete exactly when both target identities occur somewhere below or here.

**Still open** — Postorder must finish both children first and select the first complete subtree.

### Binary Tree Right Side View

[199](https://leetcode.com/problems/binary-tree-right-side-view/) · **Partial** · [C# solution](../../examples/algorithms/RightSideView/Solution.cs) · [C# proof](../../examples/algorithms/RightSideView/Proof.cs) · [F# solution](../../examples/algorithms/RightSideView/Solution.fs) · [F# proof](../../examples/algorithms/RightSideView/Proof.fs) · [Tests](../../examples/algorithms/RightSideView/Program.cs)

Suppose the right child has no children but the left child has a right child. That grandchild is visible. Queue all children from left to right and process exactly the width saved at the beginning of each level. The final position is the visible one even when its parent was hidden.

**Checked by `RightmostPosition`** — The last position qualifies and no qualifying position has a neighbor farther right.

**Still open** — The queue must process exactly one level in left-to-right order per outer iteration.

### Maximum Level Sum of a Binary Tree

[1161](https://leetcode.com/problems/maximum-level-sum-of-a-binary-tree/) · **Partial** · [C# solution](../../examples/algorithms/MaxLevelSum/Solution.cs) · [C# proof](../../examples/algorithms/MaxLevelSum/Proof.cs) · [F# solution](../../examples/algorithms/MaxLevelSum/Solution.fs) · [F# proof](../../examples/algorithms/MaxLevelSum/Proof.fs) · [Tests](../../examples/algorithms/MaxLevelSum/Program.cs)

A root worth −5 and a single child worth −5 must return level 1. Compare a completed sum with the previous maximum using a strict improvement. Initializing below the smallest possible level sum lets negative levels win. At most 10,000 entries of magnitude at most 100,000 keep the sum in range.

**Checked by `EarliestPeak`** — A replacement beats every earlier contender, and a tie preserves the first winner.

**Still open** — The scan must accumulate the exact sums, include negative levels and return the correct one-based index.

### Search in a Binary Search Tree

[700](https://leetcode.com/problems/search-in-a-binary-search-tree/) · **Proved** · [C# solution](../../examples/algorithms/SearchBST/Solution.cs) · [C# proof](../../examples/algorithms/SearchBST/Proof.cs) · [F# solution](../../examples/algorithms/SearchBST/Solution.fs) · [F# proof](../../examples/algorithms/SearchBST/Proof.fs) · [Tests](../../examples/algorithms/SearchBST/Program.cs)

A search for 4 below a root of 7 can discard the entire right subtree. The prover checks that every continuing branch enters a strict child and preserves membership of the requested key. That descent terminates on a finite tree.

`FindsOriginalNode` snapshots the keys before the call. A null answer requires absence. A hit requires presence and the requested key on the returned object. Strict ordering gives uniqueness, and the traversal cannot allocate a replacement or change the tree. In the regression test, returning the original root on a hit fails on a root of −1 with a right child of 0.

## Graphs

### Keys and Rooms

[841](https://leetcode.com/problems/keys-and-rooms/) · **Partial** · [C# solution](../../examples/algorithms/KeysAndRooms/Solution.cs) · [C# proof](../../examples/algorithms/KeysAndRooms/Proof.cs) · [F# solution](../../examples/algorithms/KeysAndRooms/Solution.fs) · [F# proof](../../examples/algorithms/KeysAndRooms/Proof.fs) · [Tests](../../examples/algorithms/KeysAndRooms/Program.cs)

A room containing its own key must never schedule itself again. Mark each room when first discovered. Every scheduled room has a path from zero. At exhaustion a path to an unseen room would have a first edge from a visited room, whose keys were all inspected. Tests enumerate every directed graph on four rooms, including self-loops.

**Checked by `FirstKey`** — Only the selected room becomes reachable, and a second key never schedules it again.

**Still open** — The traversal must inspect all reachable key rings and maintain the remaining-room count.

### Number of Provinces

[547](https://leetcode.com/problems/number-of-provinces/) · **Partial** · [C# solution](../../examples/algorithms/Provinces/Solution.cs) · [C# proof](../../examples/algorithms/Provinces/Proof.cs) · [F# solution](../../examples/algorithms/Provinces/Solution.fs) · [F# proof](../../examples/algorithms/Provinces/Proof.fs) · [Tests](../../examples/algorithms/Provinces/Program.cs)

Three cities joined by two links form one province even when the endpoints have no direct connection. After a flood finishes, every city connected to its start is marked. Each subsequent unmarked start therefore contributes one new component. Tests compare with transitive closure on all undirected graphs on six vertices.

**Checked by `FrontierEdge`** — After considering one edge, reachability includes its endpoint exactly when old or adjacent.

**Still open** — Repeated expansion must reach the entire component and the outer scan must count it once.

### Reorder Routes to Make All Paths Lead to the City Zero

[1466](https://leetcode.com/problems/reorder-routes-to-make-all-paths-lead-to-the-city-zero/) · **Partial** · [C# solution](../../examples/algorithms/ReorderRoutes/Solution.cs) · [C# proof](../../examples/algorithms/ReorderRoutes/Proof.cs) · [F# solution](../../examples/algorithms/ReorderRoutes/Solution.fs) · [F# proof](../../examples/algorithms/ReorderRoutes/Proof.fs) · [Tests](../../examples/algorithms/ReorderRoutes/Program.cs)

Delete one road conceptually. Only one of the two pieces contains the capital. Every city in the other piece needs that road oriented toward the capital. Each outward road therefore requires one reversal, and reversing all of them suffices. The test oracle enumerates all possible reversal subsets on small trees.

**Checked by `ForcedDirection`** — Exactly one of keeping and reversing the road leaves its source at the child.

**Still open** — The tree traversal must assign every edge to its unique child and sum its forced cost.

### Evaluate Division

[399](https://leetcode.com/problems/evaluate-division/) · **Partial** · [C# solution](../../examples/algorithms/EvaluateDivision/Solution.cs) · [C# proof](../../examples/algorithms/EvaluateDivision/Proof.cs) · [F# solution](../../examples/algorithms/EvaluateDivision/Solution.fs) · [F# proof](../../examples/algorithms/EvaluateDivision/Proof.fs) · [Tests](../../examples/algorithms/EvaluateDivision/Program.cs)

Given `a/b = 2` and `b/c = 3`, following both edges yields 6. The reverse edges use reciprocals. Along any path the intermediate variables cancel, and consistency makes the first path sufficient. Check for missing variables before testing equality, since an unknown variable divided by itself still has no answer. Tests derive consistent ratios from independent scales and check both disconnected and unknown names.

**Checked by `MissingBeforeIdentity`** — Only known, distinct variables require path search. A missing self-query still fails.

**Still open** — Reachability, reciprocal edges, products and floating-point accuracy along complete paths remain open.

## Grid searches

### Nearest Exit from Entrance in Maze

[1926](https://leetcode.com/problems/nearest-exit-from-entrance-in-maze/) · **Partial** · [C# solution](../../examples/algorithms/NearestExit/Solution.cs) · [C# proof](../../examples/algorithms/NearestExit/Proof.cs) · [F# solution](../../examples/algorithms/NearestExit/Solution.fs) · [F# proof](../../examples/algorithms/NearestExit/Proof.fs) · [Tests](../../examples/algorithms/NearestExit/Program.cs)

A border entrance has distance zero and cannot count as an exit. Starting there, enqueue unvisited open neighbors one move farther away. A FIFO queue processes distances in increasing layers. A shorter path to the first exit would have reached an earlier layer. Tests compare with all-pairs shortest distances on every maze up to three rows by three columns.

**Checked by `BoundaryAfterMove`** — A noninitial cell qualifies exactly when a cardinal neighbor lies outside the grid.

**Still open** — The queue must enumerate all and only reachable open cells in order of shortest distance.

### Rotting Oranges

[994](https://leetcode.com/problems/rotting-oranges/) · **Partial** · [C# solution](../../examples/algorithms/RottingOranges/Solution.cs) · [C# proof](../../examples/algorithms/RottingOranges/Proof.cs) · [F# solution](../../examples/algorithms/RottingOranges/Solution.fs) · [F# proof](../../examples/algorithms/RottingOranges/Proof.fs) · [Tests](../../examples/algorithms/RottingOranges/Program.cs)

In `[2, 1, 2]` the middle orange changes once after one minute. Start all sources at time zero. Mark a neighbor when scheduling its infection so two sources cannot decrement the fresh count twice. The final time is the largest reachable infection time, unless some fresh fruit remains. The tests simulate simultaneous updates on all 19,683 three-by-three grids.

**Checked by `InfectOnce`** — Exactly one fresh cell changes per successful infection and the second attempt fails.

**Still open** — The traversal must assign earliest infection times and detect isolated fresh cells.

## Selection and priority queues

### Kth Largest Element in an Array

[215](https://leetcode.com/problems/kth-largest-element-in-an-array/) · **Proved** · [C# solution](../../examples/algorithms/KthLargest/Solution.cs) · [C# proof](../../examples/algorithms/KthLargest/Proof.cs) · [F# solution](../../examples/algorithms/KthLargest/Solution.fs) · [F# proof](../../examples/algorithms/KthLargest/Proof.fs) · [Tests](../../examples/algorithms/KthLargest/Program.cs)

For `[5, 5, 1]` and rank 2, two entries reach 5 but none reaches 6. Count entries strictly above `mid - 1`. A threshold with at least k hits is feasible, as is every lower threshold. Maintain a feasible low and an infeasible high until adjacent. This takes at most 15 passes over the allowed value range and leaves the input unchanged.

**Checked by `ThresholdRank`** — Suppose the result is `v`. Fewer than k entries exceed `v`, but at least k exceed `v - 1`. This also forces `v` to occur in the input. The proof checks the count loop, the two bounds after either update and the decreasing distance between them.

### Smallest Number in Infinite Set

[2336](https://leetcode.com/problems/smallest-number-in-infinite-set/) · **Proved** · [C# solution](../../examples/algorithms/SmallestInfiniteSet/Solution.cs) · [C# proof](../../examples/algorithms/SmallestInfiniteSet/Proof.cs) · [F# solution](../../examples/algorithms/SmallestInfiniteSet/Solution.fs) · [F# proof](../../examples/algorithms/SmallestInfiniteSet/Proof.fs) · [Tests](../../examples/algorithms/SmallestInfiniteSet/Program.cs)

Start with every positive number present. Popping twice, restoring 1 twice and popping again yields 1, 2, 1. A Boolean slot records absence, so repeated restorations cannot create extra copies.

`InitiallyPresent` checks all 1,001 slots. `FirstPresent` checks the returned rank, every earlier position and the effect on any chosen slot. `RestoreOne` checks the public add operation on an arbitrary represented set. Each pop removes one number and each restoration can only increase availability. Before any of the 1,000 permitted calls, at least one of the first 1,001 numbers remains. All legal restorations also fit that range, so no operation can observe the omitted infinite tail.

### Maximum Subsequence Score

[2542](https://leetcode.com/problems/maximum-subsequence-score/) · **Partial** · [C# solution](../../examples/algorithms/MaxScore/Solution.cs) · [C# proof](../../examples/algorithms/MaxScore/Proof.cs) · [F# solution](../../examples/algorithms/MaxScore/Solution.fs) · [F# proof](../../examples/algorithms/MaxScore/Proof.fs) · [Tests](../../examples/algorithms/MaxScore/Program.cs)

Sort by the second value in descending order. At a threshold, every eligible subset has minimum at least that threshold. Evict the smallest first value whenever the heap exceeds k. The retained sum is at least the sum of any competing selection from the prefix. At an optimum's minimum threshold its entire selection is eligible. Nonnegative inputs make the threshold product a lower bound on the retained selection's actual score. Use 64-bit arithmetic for scores reaching 10¹⁵.

**Checked by `OptimalEviction`** — Removing a minimum preserves at least as much sum as removing any other entry.

**Still open** — The heap must maintain the best k values and the threshold sweep must include an optimal score.

### Total Cost to Hire K Workers

[2462](https://leetcode.com/problems/total-cost-to-hire-k-workers/) · **Partial** · [C# solution](../../examples/algorithms/TotalCost/Solution.cs) · [C# proof](../../examples/algorithms/TotalCost/Proof.cs) · [F# solution](../../examples/algorithms/TotalCost/Solution.fs) · [F# proof](../../examples/algorithms/TotalCost/Proof.fs) · [Tests](../../examples/algorithms/TotalCost/Program.cs)

With costs `[2, 9, 1, 2]` and one candidate per side, both ends tie. Hiring the left worker exposes 9. Hiring the right one would expose 1 and change the later total. Keep each side ordered by cost and original index. The unseen interval shrinks whenever a vacancy is filled and prevents adding any worker twice when the ranges overlap.

**Checked by `EarlierWorker`** — For disjoint ordered sides the cheaper head wins and the earlier index resolves equal costs.

**Still open** — Each queue must expose its lexicographic minimum, avoid duplicate candidates and refill from the correct side.

## Binary search

### Guess Number Higher or Lower

[374](https://leetcode.com/problems/guess-number-higher-or-lower/) · **Proved** · [C# solution](../../examples/algorithms/GuessNumber/Solution.cs) · [C# proof](../../examples/algorithms/GuessNumber/Proof.cs) · [F# solution](../../examples/algorithms/GuessNumber/Solution.fs) · [F# proof](../../examples/algorithms/GuessNumber/Proof.fs) · [Tests](../../examples/algorithms/GuessNumber/Program.cs)

For a hidden 6 in 1 through 10, a guess of 5 rules out 1 through 5. A guess of 8 then keeps 6 through 8. The midpoint uses the distance between the bounds so their sum cannot overflow. The local `Pick` and `guess` members simulate the judge. Only the invariant reads `Pick` directly during the search. On LeetCode, inherit the provided game class and use its feedback method.

**Checked by `FindsHiddenNumber`** — Every legal hidden number is found, even when the upper bound is Int32.MaxValue.

### Successful Pairs of Spells and Potions

[2300](https://leetcode.com/problems/successful-pairs-of-spells-and-potions/) · **Partial** · [C# solution](../../examples/algorithms/SuccessfulPairs/Solution.cs) · [C# proof](../../examples/algorithms/SuccessfulPairs/Proof.cs) · [F# solution](../../examples/algorithms/SuccessfulPairs/Solution.fs) · [F# proof](../../examples/algorithms/SuccessfulPairs/Proof.fs) · [Tests](../../examples/algorithms/SuccessfulPairs/Program.cs)

With a spell of 3, potions [1, 2, 2, 4] and a target of 6, the first successful index is 1. Both twos count. Sorting turns the local boundary into a suffix, and widening the product before multiplication keeps 100,000 times 100,000 exact.

**Checked by `SuffixBoundary`** — The returned boundary has a failure just before it and a success at it whenever those positions exist.

**Still open** — Sorting must preserve the multiset, make the whole suffix qualify and produce one correct answer per spell.

### Find Peak Element

[162](https://leetcode.com/problems/find-peak-element/) · **Proved** · [C# solution](../../examples/algorithms/FindPeak/Solution.cs) · [C# proof](../../examples/algorithms/FindPeak/Proof.cs) · [F# solution](../../examples/algorithms/FindPeak/Solution.fs) · [F# proof](../../examples/algorithms/FindPeak/Proof.fs) · [Tests](../../examples/algorithms/FindPeak/Program.cs)

A rising edge guarantees a peak on the right, possibly at the last index. A falling edge gives the symmetric guarantee on the left. Adjacent values differ, so a flat edge never occurs. The tests try every pattern of rises and falls on fourteen positions.

**Checked by `StrictPeak`** — Compare only real neighbors. A singleton is a peak even at the minimum representable integer.

### Koko Eating Bananas

[875](https://leetcode.com/problems/koko-eating-bananas/) · **Partial** · [C# solution](../../examples/algorithms/EatingSpeed/Solution.cs) · [C# proof](../../examples/algorithms/EatingSpeed/Proof.cs) · [F# solution](../../examples/algorithms/EatingSpeed/Solution.fs) · [F# proof](../../examples/algorithms/EatingSpeed/Proof.fs) · [Tests](../../examples/algorithms/EatingSpeed/Program.cs)

A pile of 7 at speed 3 takes three hours. Reserve the first banana, divide the remaining 6 by 3, then add one hour. Even an exact multiple works because reserving that banana removes the extra hour. A long accumulator handles the slowest speed across 10,000 large piles.

**Checked by `WholeHours`** — A pile takes one hour exactly when it fits in a single batch. At speed one, it takes as many hours as there are bananas. The general formula stays between those bounds.

**Still open** — The search must sum the rounded hours and return the first speed that meets the deadline.

## Backtracking

### Letter Combinations of a Phone Number

[17](https://leetcode.com/problems/letter-combinations-of-a-phone-number/) · **Partial** · [C# solution](../../examples/algorithms/LetterCombinations/Solution.cs) · [C# proof](../../examples/algorithms/LetterCombinations/Proof.cs) · [F# solution](../../examples/algorithms/LetterCombinations/Solution.fs) · [F# proof](../../examples/algorithms/LetterCombinations/Proof.fs) · [Tests](../../examples/algorithms/LetterCombinations/Program.cs)

For `27`, each of the three letters for 2 leads to all four letters for 7. Only the current prefix matters while descending. Constructing a string at a leaf copies the buffer so the next branch cannot change the answer. A separate Cartesian product checks every input through length four.

**Checked by `KeyWidth`** — The branch count is three or four according to the digit.

**Still open** — The keypad mapping and recursive enumeration must produce every spelling exactly once.

### Combination Sum III

[216](https://leetcode.com/problems/combination-sum-iii/) · **Partial** · [C# solution](../../examples/algorithms/CombinationSum/Solution.cs) · [C# proof](../../examples/algorithms/CombinationSum/Proof.cs) · [F# solution](../../examples/algorithms/CombinationSum/Solution.fs) · [F# proof](../../examples/algorithms/CombinationSum/Proof.fs) · [Tests](../../examples/algorithms/CombinationSum/Program.cs)

After choosing 2, try only digits from 3 through 9. A request for three more digits cannot start at 8. Increasing choices give each set a unique order. Tests compare every legal size and target against all 512 subsets of digits 1 through 9.

**Checked by `SafePruning`** — The guard rejects only when too few distinct digits remain or the next digit exceeds the budget.

**Still open** — The recursion must cover every feasible subset exactly once and copy its digits before backtracking.

## One-dimensional dynamic programming

### Reading a reference table

In the next three examples, proof builds receive a table that the normal solution never allocates.
The spec describes its starting values and how each later value follows from earlier ones.
The solution can read that table only in its proof annotations. For example, changing
`a + b + c` to `a + c` in Tribonacci breaks the correspondence between the registers
and the table.

Why is it safe to assume the table follows the recurrence? For a fixed input, the starting
values and the rule determine every entry. The bounds also have to admit that sequence.
For Tribonacci, the runtime test constructs all 38 entries in wider arithmetic. For the
staircase, even paying for every stair fits the bound. For tilings, taking the remainder
keeps each entry below the modulus.

### N-th Tribonacci Number

[1137](https://leetcode.com/problems/n-th-tribonacci-number/) · **Proved** · [C# solution](../../examples/algorithms/Tribonacci/Solution.cs) · [C# proof](../../examples/algorithms/Tribonacci/Proof.cs) · [F# solution](../../examples/algorithms/Tribonacci/Solution.fs) · [F# proof](../../examples/algorithms/Tribonacci/Proof.fs) · [Tests](../../examples/algorithms/Tribonacci/Program.cs)

The sequence begins 0, 1, 1, 2, 4, 7. At step 5 the registers contain 1, 2, 4. The proof uses an arbitrary table with the required three seeds and exact sums in widened arithmetic. The tests independently build every entry through 37 and check the last value is 2,082,876,103.

**Checked by `ThreeTerms`** — The three starting values and the recurrence uniquely determine every legal answer.

### Min Cost Climbing Stairs

[746](https://leetcode.com/problems/min-cost-climbing-stairs/) · **Proved** · [C# solution](../../examples/algorithms/ClimbingCost/Solution.cs) · [C# proof](../../examples/algorithms/ClimbingCost/Proof.cs) · [F# solution](../../examples/algorithms/ClimbingCost/Solution.fs) · [F# proof](../../examples/algorithms/ClimbingCost/Proof.fs) · [Tests](../../examples/algorithms/ClimbingCost/Program.cs)

For [10, 15, 20], start at index 1 and jump to the top for 15. Each path ends with a one-step or two-step jump, so taking the cheaper predecessor gives an attainable optimum. A path pays at most 1,000 charges of at most 999. The proof compares the two registers with all landings in a table satisfying that rule.

**Checked by `LastJump`** — The optimum at each landing is the cheaper of its two possible last jumps.

### Domino and Tromino Tiling

[790](https://leetcode.com/problems/domino-and-tromino-tiling/) · **Partial** · [C# solution](../../examples/algorithms/Tilings/Solution.cs) · [C# proof](../../examples/algorithms/Tilings/Proof.cs) · [F# solution](../../examples/algorithms/Tilings/Solution.fs) · [F# proof](../../examples/algorithms/Tilings/Proof.fs) · [Tests](../../examples/algorithms/Tilings/Program.cs)

Let F count full boards and G count boards missing one specified corner. Inspecting the last tiles gives F(n) = F(n−1) + F(n−2) + 2G(n−1) and G(n) = G(n−1) + F(n−2). Subtracting consecutive full-board equations gives F(n) = 2F(n−1) + F(n−3). The test uses both states for every legal width. The proof uses the shorter recurrence modulo 1,000,000,007.

**Checked by `BoardRecurrence`** — Compare the rolling registers with the unique modular sequence, including widths one and two.

**Still open** — The geometric decomposition into complete boards and boards missing one corner is a separate counting argument.

## Multidimensional dynamic programming

### Unique Paths

[62](https://leetcode.com/problems/unique-paths/) · **Partial** · [C# solution](../../examples/algorithms/UniquePaths/Solution.cs) · [C# proof](../../examples/algorithms/UniquePaths/Proof.cs) · [F# solution](../../examples/algorithms/UniquePaths/Solution.fs) · [F# proof](../../examples/algorithms/UniquePaths/Proof.fs) · [Tests](../../examples/algorithms/UniquePaths/Program.cs)

On a 3 by 3 board, the rows evolve from [1, 1, 1] to [1, 2, 3] to [1, 3, 6]. Before writing column j, the entry to the left is current and the entry at j still belongs to the row above. The tests count choices of down moves with arbitrary-precision arithmetic for every legal pair of dimensions.

**Checked by `DisjointArrivals`** — For any row starting with one whose prefix sums fit in an integer, the sweep replaces each entry with its prefix sum. Its write range protects the first column.

**Still open** — The public method must initialize the first row and apply the verified sweep exactly once per remaining row. A check against one reference table for the entire grid did not finish.

### Longest Common Subsequence

[1143](https://leetcode.com/problems/longest-common-subsequence/) · **Partial** · [C# solution](../../examples/algorithms/LongestSubsequence/Solution.cs) · [C# proof](../../examples/algorithms/LongestSubsequence/Proof.cs) · [F# solution](../../examples/algorithms/LongestSubsequence/Solution.fs) · [F# proof](../../examples/algorithms/LongestSubsequence/Proof.fs) · [Tests](../../examples/algorithms/LongestSubsequence/Program.cs)

For `abcde` and `ace`, the matching final e extends a common subsequence of the shorter prefixes. With unequal final characters at least one must be dropped. Save the old diagonal before updating the row. A separate recursive search checks every pair of binary strings through length five.

**Checked by `BestSubsequence`** — Match equal last characters. Otherwise discard one endpoint and keep the longer subsequence.

**Still open** — The row boundaries, saved diagonal and updated neighbors must represent the correct prefix problems.

### Best Time to Buy and Sell Stock with Transaction Fee

[714](https://leetcode.com/problems/best-time-to-buy-and-sell-stock-with-transaction-fee/) · **Proved** · [C# solution](../../examples/algorithms/StockFee/Solution.cs) · [C# proof](../../examples/algorithms/StockFee/Proof.cs) · [F# solution](../../examples/algorithms/StockFee/Solution.fs) · [F# proof](../../examples/algorithms/StockFee/Proof.fs) · [Tests](../../examples/algorithms/StockFee/Program.cs)

After day zero, holding no share is worth zero and holding one is worth the negative purchase price. Each later state either persists or comes from the other state via one trade. A sale pays the fee once. At most 25,000 completed sales at 50,000 per sale bound both balances from above. Tests enumerate all buy, sell and skip choices on eight-day histories over three prices.

**Checked by `CashChoice` and `TradingHistory`** — Each balance matches the optimum over legal choices for its holding state. The final result uses the cash state.

### Edit Distance

[72](https://leetcode.com/problems/edit-distance/) · **Partial** · [C# solution](../../examples/algorithms/EditDistance/Solution.cs) · [C# proof](../../examples/algorithms/EditDistance/Proof.cs) · [F# solution](../../examples/algorithms/EditDistance/Solution.fs) · [F# proof](../../examples/algorithms/EditDistance/Proof.fs) · [Tests](../../examples/algorithms/EditDistance/Program.cs)

Changing `cat` to `cut` costs one replacement. The diagonal represents a match or replacement, the cell to the left an insertion and the cell above a deletion. The first row and column charge one operation per character. Tests compare all short binary strings against a direct recursive search.

**Checked by `CheapestEdit`** — Equal characters need no edit. Otherwise pay once for insertion, deletion or replacement.

**Still open** — The row boundaries, saved diagonal and updated neighbors must represent the correct prefix problems.

## Bit manipulation

### Counting Bits

[338](https://leetcode.com/problems/counting-bits/) · **Proved** · [C# solution](../../examples/algorithms/CountingBits/Solution.cs) · [C# proof](../../examples/algorithms/CountingBits/Proof.cs) · [F# solution](../../examples/algorithms/CountingBits/Solution.fs) · [F# proof](../../examples/algorithms/CountingBits/Proof.fs) · [Tests](../../examples/algorithms/CountingBits/Program.cs)

For 13, binary 1101, the answer is the count for 6 plus one. Division by two always points to a smaller completed entry. The proof relates shifts and masks to integer quotient and remainder. A runtime check compares all entries through 100,000 with `BitOperations.PopCount`.

**Checked by `EveryBitCount`** — The zero entry and the quotient and remainder rule uniquely determine the population count of every entry.

### Single Number

[136](https://leetcode.com/problems/single-number/) · **Proved** · [C# solution](../../examples/algorithms/SingleNumber/Solution.cs) · [C# proof](../../examples/algorithms/SingleNumber/Proof.cs) · [F# solution](../../examples/algorithms/SingleNumber/Solution.fs) · [F# proof](../../examples/algorithms/SingleNumber/Proof.fs) · [Tests](../../examples/algorithms/SingleNumber/Program.cs)

Choose any bit, including bit 31. Its parity starts false and toggles when that bit appears. Two occurrences cancel even when far apart, so only the unpaired number contributes to the final parity. The proof checks that stronger per-bit rule for arbitrary arrays without assuming a particular arrangement of the pairs.

**Checked by `OddMultiplicityBit`** — Each bit of the returned integer equals the parity of that input bit. On the promised inputs this identifies the unique value.

### Minimum Flips to Make a OR b Equal to c

[1318](https://leetcode.com/problems/minimum-flips-to-make-a-or-b-equal-to-c/) · **Proved** · [C# solution](../../examples/algorithms/MinimumFlips/Solution.cs) · [C# proof](../../examples/algorithms/MinimumFlips/Proof.cs) · [F# solution](../../examples/algorithms/MinimumFlips/Solution.fs) · [F# proof](../../examples/algorithms/MinimumFlips/Proof.fs) · [Tests](../../examples/algorithms/MinimumFlips/Program.cs)

For input bits 1 and 1 with target 0, both ones must clear. Counting mismatching columns alone misses one flip. A second mask counts these double repairs. The proof constructs an attainable minimum for a single column, then compares the running total with the two masks for all thirty possible columns.

**Checked by `CheapestRepair` and `AllColumns`** — The per-column minimum is attainable and the total agrees with the mismatch count plus the second flips.

## Prefix search

### Search Suggestions System

[1268](https://leetcode.com/problems/search-suggestions-system/) · **Partial** · [C# solution](../../examples/algorithms/SearchSuggestions/Solution.cs) · [C# proof](../../examples/algorithms/SearchSuggestions/Proof.cs) · [F# solution](../../examples/algorithms/SearchSuggestions/Solution.fs) · [F# proof](../../examples/algorithms/SearchSuggestions/Proof.fs) · [Tests](../../examples/algorithms/SearchSuggestions/Program.cs)

The matching products for `mo` form one consecutive block in ordinal order. After typing another letter, trim both ends of that block. A product ending at `mo` must also leave. Tests compare against filtering all products by the complete prefix before taking the first three.

**Checked by `ExtendPrefix`** — When the earlier prefix agrees, testing one more character decides the entire extended prefix.

**Still open** — Ordinal sorting must keep matches contiguous, and the two range updates must retain exactly the matching products.

## Intervals

### Non-overlapping Intervals

[435](https://leetcode.com/problems/non-overlapping-intervals/) · **Partial** · [C# solution](../../examples/algorithms/EraseOverlap/Solution.cs) · [C# proof](../../examples/algorithms/EraseOverlap/Proof.cs) · [F# solution](../../examples/algorithms/EraseOverlap/Solution.fs) · [F# proof](../../examples/algorithms/EraseOverlap/Proof.fs) · [Tests](../../examples/algorithms/EraseOverlap/Program.cs)

After choosing [1, 2], the interval [2, 3] still fits. Replacing a chosen interval by a compatible one that finishes earlier leaves every later choice available. Tests enumerate all subsets on short inputs, including duplicates.

**Checked by `EarlierFinish`** — Replacing a retained interval by an earlier finish preserves every possible next choice.

**Still open** — The scan must keep a maximum compatible subset, so its complement is a minimum removal set.

### Minimum Number of Arrows to Burst Balloons

[452](https://leetcode.com/problems/minimum-number-of-arrows-to-burst-balloons/) · **Partial** · [C# solution](../../examples/algorithms/MinimumArrows/Solution.cs) · [C# proof](../../examples/algorithms/MinimumArrows/Proof.cs) · [F# solution](../../examples/algorithms/MinimumArrows/Solution.fs) · [F# proof](../../examples/algorithms/MinimumArrows/Proof.fs) · [Tests](../../examples/algorithms/MinimumArrows/Program.cs)

The closed intervals [1, 2] and [2, 3] share a shot at 2. Move a shot hitting the earliest ending balloon to that endpoint. Any balloon it already hit starts no later than the old position and ends no earlier than the chosen endpoint. Tests try all subsets of right endpoints.

**Checked by `RightmostShot`** — Moving a shot right to the earliest end preserves each later balloon that the original shot hit.

**Still open** — The sorted scan must repeatedly apply the exchange argument and count every required shot.

## Monotonic stacks

### Daily Temperatures

[739](https://leetcode.com/problems/daily-temperatures/) · **Proved** · [C# solution](../../examples/algorithms/DailyTemperatures/Solution.cs) · [C# proof](../../examples/algorithms/DailyTemperatures/Proof.cs) · [F# solution](../../examples/algorithms/DailyTemperatures/Solution.fs) · [F# proof](../../examples/algorithms/DailyTemperatures/Proof.fs) · [Tests](../../examples/algorithms/DailyTemperatures/Program.cs)

For [70, 69, 69, 72], a jump from either 69 lands on 72. If today is at least as warm as a later day, every position its jump bypasses is also too cold for today. The invariant follows one arbitrary challenger through the entire backwards scan. A zero answer must rule out every later day.

**Checked by `FirstWarmer`** — The output length matches the input. Each positive wait reaches a warmer day without passing an earlier warmer one. Each zero excludes all warmer successors.

### Online Stock Span

[901](https://leetcode.com/problems/online-stock-span/) · **Proved** · [C# solution](../../examples/algorithms/StockSpan/Solution.cs) · [C# proof](../../examples/algorithms/StockSpan/Proof.cs) · [F# solution](../../examples/algorithms/StockSpan/Solution.fs) · [F# proof](../../examples/algorithms/StockSpan/Proof.fs) · [Tests](../../examples/algorithms/StockSpan/Program.cs)

After prices [100, 80, 60, 70, 60, 75], the span for 75 is four. The search jumps over the block ending at 70 because every price in it is at most 70. The constructor creates distinct storage for 10,000 calls. Each update preserves an arbitrary earlier entry and records the exact new span. This establishes the same block property for the next call.

**Checked by `EmptySpans` and `LongestSuffix`** — The initial history is empty. The update preserves old entries and returns the longest qualifying suffix, including ties.
