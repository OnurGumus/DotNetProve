# Proving a solution in steps

Start with the [study plan](study-plan.md) or choose a topic below. Each example has the same public behavior and runtime tests in C# and F#. Run a pair from the repository root with the [prerequisites](index.md#run-a-proof) installed.

```sh
python3 examples/algorithms/check.py SearchBST RecentCounter
python3 examples/algorithms/check.py --fsharp SearchBST RecentCounter
```

**Proved** covers the stated public behavior under the problem's input and resource assumptions. **Partial** identifies a verified step and names the remaining obligation. Each named check ran at 32 and 64 bits in both languages. The reasoning beside a partial result explains how the step fits the algorithm. The runtime tests exercise the complete implementation.

[Stacks](#stacks) · [Queues](#queues) · [Linked lists](#linked-lists) · [Binary trees](#binary-trees) · [Graphs](#graphs) · [Grid searches](#grid-searches) · [Selection and priority queues](#selection-and-priority-queues)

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
