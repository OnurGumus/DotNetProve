# Proving a solution in steps

Start with the [study plan](study-plan.md) or choose a topic below. Each example has the same public behavior and runtime tests in C# and F#. Run a pair from the repository root with the [prerequisites](index.md#run-a-proof) installed.

```sh
python3 examples/algorithms/check.py SearchBST RecentCounter
python3 examples/algorithms/check.py --fsharp SearchBST RecentCounter
```

Each named DotNetProve check runs at 32 and 64 bits in both languages.
**Proved** covers the stated behavior under the documented assumptions.
Each walkthrough explains the induction and the library contracts it relies on.
The two [backtracking examples](#backtracking) also check every legal input
against independent runtime oracles. Runtime checks execute on the host,
separately from the two proof widths. [Read the results](index.md#read-the-results).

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
| [Maximum Depth](#maximum-depth-of-binary-tree) | Read the left child twice. | A root with only a right child loses one level. |
| [Asteroid Collision](#asteroid-collision) | Change the incoming sign test to `rock > 0`. | The pair `[1, -1]` survives when it should disappear. |
| [Decode String](#decode-string) | Pass the child first in `Close(text, parent, times)`. | `2[a]` becomes `a` instead of `aa`, even though the individual copy still works. |
| [Dota2 Senate](#dota2-senate) | Change `r < d` to `r > d`. | In `RD`, Radiant acts first and wins. The reversed comparison awards Dire the win. |
| [Evaluate Division](#evaluate-division) | Use the forward fraction in both directions. | With *a/b* = 2, asking for *b/a* gives 2 instead of 0.5. |
| [Path Sum III](#path-sum-iii) | Increment the departing prefix instead of decrementing it. | A zero root and two zero children give seven paths instead of five for target zero. |
| [Letter Combinations](#letter-combinations-of-a-phone-number) | Use `digit >= '7'` for the extra offset. | Key 7 starts at q and loses p. |
| [Combination Sum III](#combination-sum-iii) | Start the search at 2. | The search misses `[1, 2]` for size 2 and target 3. |
| [Maximum Subsequence Score](#maximum-subsequence-score) | Add the threshold instead of multiplying by it. | Two singleton arrays containing 1 give 2 instead of 1. |
| [Total Cost](#total-cost-to-hire-k-workers) | Break a cost tie in favor of the right side. | With costs `[2,1,2,2]`, two hires and one candidate per side, the total rises from 3 to 4. |
| [Search Suggestions](#search-suggestions-system) | Cap each row at two. | The third matching product goes missing. |
| [Maximum Twin Sum](#maximum-twin-sum-of-a-linked-list) | Append zero instead of the current value. | The snapshot of a node holding one contains zero. |
| [Leaf-Similar Trees](#leaf-similar-trees) | Push the left child first. | The right leaf comes out first. |
| [Count Good Nodes](#count-good-nodes-in-binary-tree) | Require a strict improvement over the preceding maximum. | Three zeroes in a chain should all count. |
| [Longest ZigZag Path](#longest-zigzag-path-in-a-binary-tree) | Extend the left length when going left. | A right edge followed by a left edge should give two. |
| [Successful Pairs](#successful-pairs-of-spells-and-potions) | Multiply before widening to `long`. | The product can overflow a signed 32-bit integer. |
| [Koko Eating Bananas](#koko-eating-bananas) | Change `<=` to `<` in `MeetsDeadline`. | `DeadlineBoundary` rejects a run finishing in the last available hour. |
| [Non-overlapping Intervals](#non-overlapping-intervals) and [Minimum Arrows](#minimum-number-of-arrows-to-burst-balloons) | Swap `>` and `>=` in their decisions. | Two intervals touching at one endpoint can both be kept and need only one shot. |
| [Unique Paths](#unique-paths) | Read `paths[n]` at the end. | The read is outside the row. |
| [Domino and Tromino Tiling](#domino-and-tromino-tiling) | Return zero for the small boards. | A board of width one has one tiling. |
| [Edit Distance](#edit-distance) and [Longest Common Subsequence](#longest-common-subsequence) | Return `-1`. | The result disagrees with the final prefix entry. |

## Stacks

### Removing Stars From a String

[2390](https://leetcode.com/problems/removing-stars-from-a-string/) · **Proved** · [C# solution](../../examples/algorithms/RemoveStars/Solution.cs) · [C# proof](../../examples/algorithms/RemoveStars/Proof.cs) · [F# solution](../../examples/algorithms/RemoveStars/Solution.fs) · [F# proof](../../examples/algorithms/RemoveStars/Proof.fs) · [Tests](../../examples/algorithms/RemoveStars/Program.cs)

Read `ab*c` from left to right. The stack depths are 0, 1, 2, 1, 2. Both `b` and `c` occupy slot 1, but only `c` survives. Returning to depth 1 after reading `b` identifies exactly when that letter was erased.

`SurvivingPrefix` accepts a proof-only table of prefix balances. Its initial zero and unit steps determine it uniquely. Nonnegative balances express the problem's guarantee that each pop is legal. For each slot below the final height, take the last upward step from that slot. It exists because the depth starts at zero and moves by one. The proof checks the final length and the character at every such surviving position. Neither the table nor the observed index directs a write.

### Asteroid Collision

[735](https://leetcode.com/problems/asteroid-collision/) · **Proved** · [C# solution](../../examples/algorithms/AsteroidCollision/Solution.cs) · [C# proof](../../examples/algorithms/AsteroidCollision/Proof.cs) · [F# solution](../../examples/algorithms/AsteroidCollision/Solution.fs) · [F# proof](../../examples/algorithms/AsteroidCollision/Proof.fs) · [Tests](../../examples/algorithms/AsteroidCollision/Program.cs)

In `[8, 2, -5]`, the incoming asteroid destroys 2 and then meets 8. The survivors are `[8]`. `FinalSurvivors` checks the public result, including order and multiplicity, on [signed lines](../reference/arrays-and-spans.md#adjacent-collisions) of up to 10,000 nonzero values of magnitude at most 1,000.

Start with a settled stack. Only the new last pair can collide. The checker executes the direction and magnitude helpers on symbolic inputs. If the newcomer wins, the loop removes the top and retries the same arrival against a shorter stack. A tie destroys both. If the top wins, the stack stays unchanged. A surviving arrival joins the stack only when its boundary is safe. The checker follows the actual list reads, removals, append and final array copy.

Why does the order of collisions give the same result? Two possible collisions cannot share an asteroid. It would have to move both ways. Disjoint collisions commute. The prover checks that deleting the two blocks in either order maps each survivor to the same original position. Each collision shortens the line, so induction on length gives a unique final result. The independent runtime test resolves the rightmost collision first on all 65,536 length-eight lines over −2, −1, 1 and 2.

### Decode String

[394](https://leetcode.com/problems/decode-string/) · **Proved** · [C# solution](../../examples/algorithms/DecodeString/Solution.cs) · [C# proof](../../examples/algorithms/DecodeString/Proof.cs) · [F# solution](../../examples/algorithms/DecodeString/Solution.fs) · [F# proof](../../examples/algorithms/DecodeString/Proof.fs) · [Tests](../../examples/algorithms/DecodeString/Program.cs)

In `2[x3[ab]]`, the inner close produces `xababab` before the outer close doubles it. [`FullExpansion`](../reference/text-and-numbers.md#nested-repetitions) checks the public result for valid encodings up to 30 characters, repeat counts from 1 to 300 and decoded lengths up to 100,000.

At each term boundary the active text contains all completed siblings. `DecimalPlace` checks how digits accumulate. Before another digit of a legal count the prefix is at most 30. At `[` the scan saves the text and count, then clears both. Induction on the nested terms leaves older frames untouched. At `]` the top frame therefore holds exactly the parent and count for this child. At the end of a valid input all frames have closed.

`FrameCapacity` checks the allocation size and `AppendBlock` checks each copy. The public proof follows both calls, the copy loop and the final string construction. After the parent and any number of copies, the offset plus the length of the remaining copies equals the capacity. Each write fills the next block in order and leaves the prefix alone. Zero remaining copies means the entire array is filled. Positive counts ensure every intermediate text fits the final output bound.

## Queues

### Number of Recent Calls

[933](https://leetcode.com/problems/number-of-recent-calls/) · **Proved** · [C# solution](../../examples/algorithms/RecentCounter/Solution.cs) · [C# proof](../../examples/algorithms/RecentCounter/Proof.cs) · [F# solution](../../examples/algorithms/RecentCounter/Solution.fs) · [F# proof](../../examples/algorithms/RecentCounter/Proof.fs) · [Tests](../../examples/algorithms/RecentCounter/Program.cs)

With calls at 1, 100, 3001 and 3002 the answers are 1, 2, 3 and 3. At 3001 the first call is exactly 3,000 milliseconds old and still counts. The next call removes it.

`EmptyHistory` checks the initial cursors and capacity. `InclusiveWindow` checks a whole `Ping` with any previously expired prefix, any available append slot and any old position. Appending preserves the earlier timestamps. The first retained time is in range, every preceding time has expired and the returned count equals the suffix length. Increasing timestamps ensure all later entries qualify and an expired entry stays expired at the next call. The 10,000-call limit supplies the free slot.

### Dota2 Senate

[649](https://leetcode.com/problems/dota2-senate/) · **Proved** · [C# solution](../../examples/algorithms/Dota2Senate/Solution.cs) · [C# proof](../../examples/algorithms/Dota2Senate/Proof.cs) · [F# solution](../../examples/algorithms/Dota2Senate/Solution.fs) · [F# proof](../../examples/algorithms/Dota2Senate/Proof.fs) · [Tests](../../examples/algorithms/Dota2Senate/Program.cs)

In `RDD`, the first R bans the first D. The second D acts before R returns. [`WinningParty`](../reference/text-and-numbers.md#two-party-turns) checks the final party under optimal play for every seating of 1 to 10,000 senators.

The two queues partition the seats in increasing order. Their heads identify the earliest actor and opponent. `NextRound` and `LiveWindow` check that the returning actor keeps the same seat one round later, after all survivors. Every ban removes one live turn. Even after *n* − 1 bans the largest turn is below *n*². The public proof checks both queues, the comparisons, the return to the winning queue and the final party name.

**Why ban the earliest opponent?** Compare two games with the same round length. In game A, R has at least as many turns as in game B, and its first, second and later turns come no later than their counterparts in B. D has the reverse advantage in B.

- If R acts in B, it also acts in A. Both games remove the two heads. The remaining entries still compare in order. When B adds a new R turn, its counterpart in A is either an earlier returning R or a turn still waiting in A. Either comes no later. The same reasoning applies to D with the games reversed.
- This comparison survives every greedy step. If R wins in B, A cannot run out of R first, and when B runs out of D so does A.
- Against any later ban, banning the first D leaves the same R queue and delays or preserves every surviving D turn. The comparison shows that the greedy continuation wins whenever the alternative does. Induction on the smaller games after a ban gives optimal play for both parties.

The prover checks the turn and queue comparisons at an arbitrary rank. The runtime oracle independently tries every legal ban for all 8,190 seatings through length 12.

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

[2130](https://leetcode.com/problems/maximum-twin-sum-of-a-linked-list/) · **Proved** · [C# solution](../../examples/algorithms/PairSum/Solution.cs) · [C# proof](../../examples/algorithms/PairSum/Proof.cs) · [F# solution](../../examples/algorithms/PairSum/Solution.fs) · [F# proof](../../examples/algorithms/PairSum/Proof.fs) · [Tests](../../examples/algorithms/PairSum/Program.cs)

For `[5, 4, 2, 1]`, the two sums are 6 and 6. The reflected index `n - 1 - i` pairs the two halves without overlap. A prefix invariant identifies every entry of the sums array. The specification checks both an upper bound on all pairs and the existence of a pair reaching it. The test oracle zips the values with their reverse.

`PairSum` calls `Maximum(Snapshot(head))`. `SnapshotInOrder` proves that the copy contains exactly one value per node, in order, for an acyclic chain of up to 100,000 nodes. It allows any signed integer payload and assumes successful list growth and array allocation.

On the problem inputs, the snapshot therefore has even length from 2 through 100,000 and values from 1 through 100,000. `TwinMaximum` proves that the returned maximum is attained and bounds every reflected pair sum. Its [projection](../reference/arrays-and-spans.md#checked-projections) checks that the public method copies the given chain in order, passes that snapshot to the calculation and returns its result.

## Binary trees

### Maximum Depth of Binary Tree

[104](https://leetcode.com/problems/maximum-depth-of-binary-tree/) · **Proved** · [C# solution](../../examples/algorithms/MaxDepth/Solution.cs) · [C# proof](../../examples/algorithms/MaxDepth/Proof.cs) · [F# solution](../../examples/algorithms/MaxDepth/Solution.fs) · [F# proof](../../examples/algorithms/MaxDepth/Proof.fs) · [Tests](../../examples/algorithms/MaxDepth/Program.cs)

An empty tree contributes zero. A nonempty path visits the current node and continues into at most one child. By induction, one of those children supplies a path as long as its computed height. Adding one to the larger height therefore gives an attainable upper bound. A leaf has height one. The recursive code needs enough call stack for the tree height.

`LongestPath` checks the public method against `Prove.TreeHeight` on every binary tree of height at most 10,000. This includes every permitted tree because a path cannot contain more nodes than the entire tree. The prover checks the empty case and all four combinations of present children. Each present child can have any positive height below the limit. Reading the left child twice fails on a root with only a right child. The expected height is two and the method returns one.

### Leaf-Similar Trees

[872](https://leetcode.com/problems/leaf-similar-trees/) · **Proved** · [C# solution](../../examples/algorithms/LeafSimilar/Solution.cs) · [C# proof](../../examples/algorithms/LeafSimilar/Proof.cs) · [F# solution](../../examples/algorithms/LeafSimilar/Solution.fs) · [F# proof](../../examples/algorithms/LeafSimilar/Proof.fs) · [Tests](../../examples/algorithms/LeafSimilar/Program.cs)

A single internal node inserted above a leaf can change the shape without changing the leaf sequence. Traverse left before right and emit a value only when neither child exists. Pushing right first on a stack achieves the same order. The comparison checks every position, including duplicates, and rejects a shorter matching prefix.

`LeavesLeftToRight` checks the stack traversal on trees with up to 200 nodes. The stack represents the leaf sequences still to emit, from top to bottom. Popping a leaf emits its value once. Popping an internal node replaces its sequence with the left and right sequences in that order. The total number of unvisited nodes drops by one.

`LeafOrder` follows the public method through both traversals. Each nonempty traversal produces its own array, even for identical inputs. The proof checks which root supplies each sequence and verifies the actual comparison for every pair of leaf sequences with at most 200 entries each. Swapping the pushes reverses two distinct leaves under the same parent.

### Count Good Nodes in Binary Tree

[1448](https://leetcode.com/problems/count-good-nodes-in-binary-tree/) · **Proved** · [C# solution](../../examples/algorithms/GoodNodes/Solution.cs) · [C# proof](../../examples/algorithms/GoodNodes/Proof.cs) · [F# solution](../../examples/algorithms/GoodNodes/Solution.fs) · [F# proof](../../examples/algorithms/GoodNodes/Proof.fs) · [Tests](../../examples/algorithms/GoodNodes/Program.cs)

On a path `3 → 1 → 3`, both 3s count. Pass the maximum of the current value and all ancestors to each child. The current value equals that maximum exactly when it qualifies. Giving each pending branch its own maximum prevents a large value on the left from hiding good nodes on the right.

`AncestorThreshold` checks how equality affects the path maximum. `GoodNodesTraversal` checks the public traversal on every tree with up to 100,000 nodes. It starts the root with the smallest signed integer, so the root counts even if its value is that minimum. Each pending subtree carries the maximum of its strict ancestors. Popping a node increments the count exactly when the node reaches that maximum, then sends the updated maximum to each present child. Each step leaves one fewer node unvisited.

### Path Sum III

[437](https://leetcode.com/problems/path-sum-iii/) · **Proved** · [C# solution](../../examples/algorithms/PathSum/Solution.cs) · [C# proof](../../examples/algorithms/PathSum/Proof.cs) · [F# solution](../../examples/algorithms/PathSum/Solution.fs) · [F# proof](../../examples/algorithms/PathSum/Proof.fs) · [Tests](../../examples/algorithms/PathSum/Program.cs)

A three-node chain of zeroes has six paths of sum zero. To distinguish equal sums at different depths, count their occurrences. At entry to a node, each lookup counts matching prefixes strictly above the node, including the empty prefix seeded once at zero. Missing keys and stored zeroes have the same meaning.

`MatchingPaths` compares the public method with [the number of nonempty downward paths](../reference/linked-structures.md#levels-prefixes-and-common-ancestors). The traversal looks up the current prefix minus the target before entering the current prefix. That order excludes the empty path. The prover checks widened arithmetic, both recursive calls and restoration at an arbitrary dictionary key.

A null child contributes zero and leaves the table alone. For a present node, the left visit restores the table by induction, so the right visit starts with the same entries. Removing this node’s occurrence then restores the caller’s table. Each matching path ends here, in the left subtree or in the right subtree. With at most 1,000 nodes there are at most 500,500 paths, attained by the all-zero chain. The check accepts any signed 32-bit values and target. It assumes stack space for the tree height.

### Longest ZigZag Path in a Binary Tree

[1372](https://leetcode.com/problems/longest-zigzag-path-in-a-binary-tree/) · **Proved** · [C# solution](../../examples/algorithms/LongestZigZag/Solution.cs) · [C# proof](../../examples/algorithms/LongestZigZag/Proof.cs) · [F# solution](../../examples/algorithms/LongestZigZag/Solution.fs) · [F# proof](../../examples/algorithms/LongestZigZag/Proof.fs) · [Tests](../../examples/algorithms/LongestZigZag/Program.cs)

For a path with directions left, left, right, the longest alternating suffix has two edges. Store lengths ending with a left and with a right edge. Moving left extends the second length and resets the first alternative for the opposite direction to zero. This lets a new path start at any node. The test oracle tries both starting directions from every node.

`AlternatingExtension` checks the one-edge bound. `LongestZigZagTraversal` checks the public method on trees of up to 50,000 nodes. Each stack entry records the longest alternating paths ending at that node with each last direction, using zero when no such edge exists. The proof checks both zeroes at the root, the extension and reset for each existing child, and the maximum over all visited endpoints. A step removes one unvisited node, so the empty stack gives the maximum over the tree.

### Lowest Common Ancestor of a Binary Tree

[236](https://leetcode.com/problems/lowest-common-ancestor-of-a-binary-tree/) · **Proved** · [C# solution](../../examples/algorithms/LowestCommonAncestor/Solution.cs) · [C# proof](../../examples/algorithms/LowestCommonAncestor/Proof.cs) · [F# solution](../../examples/algorithms/LowestCommonAncestor/Solution.fs) · [F# proof](../../examples/algorithms/LowestCommonAncestor/Proof.fs) · [Tests](../../examples/algorithms/LowestCommonAncestor/Program.cs)

`DeepestSharedNode` checks the returned object on trees of up to 100,000 nodes. Both targets must belong to the tree and be distinct. Values may repeat. If the root is one target and its child is the other, the answer is the root.

The work stack schedules each parent’s finish after both child visits. Each completed subtree leaves one mask on the second stack. A null child contributes zero. A parent pops exactly two masks and combines them with its own identity tests. Bit zero records the first target and bit one the second.

The prover checks the mask helper for every legal pair of identity tests. It checks progress and the merge for arbitrary disjoint child memberships. A child containing both targets would already have ended the search. The first complete mask therefore identifies the deepest common ancestor. Both targets are present, so the search cannot exhaust the root without an answer.

### Binary Tree Right Side View

[199](https://leetcode.com/problems/binary-tree-right-side-view/) · **Proved** · [C# solution](../../examples/algorithms/RightSideView/Solution.cs) · [C# proof](../../examples/algorithms/RightSideView/Proof.cs) · [F# solution](../../examples/algorithms/RightSideView/Solution.fs) · [F# proof](../../examples/algorithms/RightSideView/Proof.fs) · [Tests](../../examples/algorithms/RightSideView/Program.cs)

A root with two children shows the right child on level two. If only the left subtree continues, its last node on level three becomes visible. `RightmostLevels` checks the complete returned list for trees of up to 100 nodes, including the empty list for a null root.

Freeze the queue width before visiting a level. After *i* removals, the queue contains the remaining parents followed by the children of the first *i* parents. The checker tracks the position of an arbitrary surviving entry across a pop. Enqueuing each nonnull left child before its right sibling keeps the next level in order. Exactly one append occurs when the current node is the last parent. Each node enters and leaves the queue once.

### Maximum Level Sum of a Binary Tree

[1161](https://leetcode.com/problems/maximum-level-sum-of-a-binary-tree/) · **Proved** · [C# solution](../../examples/algorithms/MaxLevelSum/Solution.cs) · [C# proof](../../examples/algorithms/MaxLevelSum/Proof.cs) · [F# solution](../../examples/algorithms/MaxLevelSum/Solution.fs) · [F# proof](../../examples/algorithms/MaxLevelSum/Proof.fs) · [Tests](../../examples/algorithms/MaxLevelSum/Program.cs)

With root −5 and a single child −5, both levels have equal totals and level one wins. `PeakLevel` compares the public result with the earliest maximum for nonempty trees of up to 10,000 nodes. The selected field ranges from −100,000 to 100,000.

The same queue argument as in [Right Side View](#binary-tree-right-side-view) separates parents from children. The running sum starts at zero and its absolute bound grows by 100,000 per addition. Even the smallest possible total exceeds the initial sentinel. The prover checks that the root wins the first comparison, the saved sum dominates every earlier contender and only a strict improvement replaces the one-based index.

### Search in a Binary Search Tree

[700](https://leetcode.com/problems/search-in-a-binary-search-tree/) · **Proved** · [C# solution](../../examples/algorithms/SearchBST/Solution.cs) · [C# proof](../../examples/algorithms/SearchBST/Proof.cs) · [F# solution](../../examples/algorithms/SearchBST/Solution.fs) · [F# proof](../../examples/algorithms/SearchBST/Proof.fs) · [Tests](../../examples/algorithms/SearchBST/Program.cs)

A search for 4 below a root of 7 can discard the entire right subtree. The prover checks that every continuing branch enters a strict child and preserves membership of the requested key. That descent terminates on a finite tree.

`FindsOriginalNode` snapshots the keys before the call. A null answer requires absence. A hit requires presence and the requested key on the returned object. Strict ordering gives uniqueness, and the traversal cannot allocate a replacement or change the tree. In the regression test, returning the original root on a hit fails on a root of −1 with a right child of 0.

## Graphs

The following six checks compare each public method with a [graph query](../reference/arrays-and-spans.md#graph-traversals). DotNetProve reads the compiled traversal and checks induction steps over arbitrary vertices, edges and queue states.

### Keys and Rooms

[841](https://leetcode.com/problems/keys-and-rooms/) · **Proved** · [C# solution](../../examples/algorithms/KeysAndRooms/Solution.cs) · [C# proof](../../examples/algorithms/KeysAndRooms/Proof.cs) · [F# solution](../../examples/algorithms/KeysAndRooms/Solution.fs) · [F# proof](../../examples/algorithms/KeysAndRooms/Proof.fs) · [Tests](../../examples/algorithms/KeysAndRooms/Program.cs)

`AllReachable` compares the public method with reachability from room zero on up to 1,000 rooms. The stack starts with room zero and the remaining count starts at one less than the room count. Each first visit marks a room before another key can schedule it. Even duplicate keys and cycles consume just one unit of the counter per new room.

Every popped room contributes its entire key ring. When the stack empties, all outgoing keys from marked rooms lead to marked rooms. Following any path from zero therefore reaches only marked rooms. Every mark also has a path back through its discoveries to the initial room. The remaining count is zero exactly when all rooms are reachable.

### Number of Provinces

[547](https://leetcode.com/problems/number-of-provinces/) · **Proved** · [C# solution](../../examples/algorithms/Provinces/Solution.cs) · [C# proof](../../examples/algorithms/Provinces/Proof.cs) · [F# solution](../../examples/algorithms/Provinces/Solution.fs) · [F# proof](../../examples/algorithms/Provinces/Proof.fs) · [Tests](../../examples/algorithms/Provinces/Program.cs)

`CountComponents` compares the public method with the number of components in a symmetric zero-one matrix of up to 200 cities. A new flood starts only at an unmarked city. Every pop scans its complete row and marks each new neighbor before pushing it.

At exhaustion the marked set is closed under edges, so the flood covers its entire component. Symmetry keeps earlier components disjoint from the current one. The outer scan increments once at the first city of each component. A diagonal entry makes no difference because that city is already marked.

### Reorder Routes to Make All Paths Lead to the City Zero

[1466](https://leetcode.com/problems/reorder-routes-to-make-all-paths-lead-to-the-city-zero/) · **Proved** · [C# solution](../../examples/algorithms/ReorderRoutes/Solution.cs) · [C# proof](../../examples/algorithms/ReorderRoutes/Proof.cs) · [F# solution](../../examples/algorithms/ReorderRoutes/Solution.fs) · [F# proof](../../examples/algorithms/ReorderRoutes/Proof.fs) · [Tests](../../examples/algorithms/ReorderRoutes/Program.cs)

`MinimumReversals` checks a tree of up to 50,000 cities rooted at zero. Each directed road contributes two adjacency entries. The original direction has cost one and the reverse has cost zero. The stack stores each city with its parent, so the return edge is skipped. In a tree each other neighbor is a child with a unique route to the root.

Cutting a road separates the child from zero. Every feasible orientation must point across this cut toward the parent. The checker compares each stored cost with that forced reversal and bounds the accumulated total by the number of edges processed. Following the resulting parent links reaches zero, so the cost is achievable as well as necessary.

### Evaluate Division

[399](https://leetcode.com/problems/evaluate-division/) · **Proved** · [C# solution](../../examples/algorithms/EvaluateDivision/Solution.cs) · [C# proof](../../examples/algorithms/EvaluateDivision/Proof.cs) · [F# solution](../../examples/algorithms/EvaluateDivision/Solution.fs) · [F# proof](../../examples/algorithms/EvaluateDivision/Proof.fs) · [Tests](../../examples/algorithms/EvaluateDivision/Program.cs)

`PathRatios` checks the public answer array for up to 20 consistent equations and 20 queries. The graph contains both directions of every equation, with numerator and denominator swapped for the reverse. An unknown source leaves the answer at −1, even for a self-query. A known source starts at 1/1. Extending the path to *u* by the ratio *u/v* gives the source divided by *v*. Consistency makes the first such path sufficient. A destination outside the reached set keeps its −1.

**Rounding the path product.** Interpret each positive binary64 value at most 20 as its exact stored value. Shifting by 52 minus its base-two exponent gives an integer in [2⁵², 2⁵³). The shift lies between 48 and 1,126, including subnormals. The implementation multiplies exact `BigInteger` fractions. A simple path uses at most 20 edges, so neither integer needs more than 22,541 bits.

The checker follows the alignment, division and tie branches in the rounding helper. Comparing the aligned integers corrects the exponent estimate from the two bit lengths. Divide in units of the resulting spacing, with 2⁻¹⁰⁷⁴ the smallest unit. Compare twice the remainder with the divisor and choose the even integer on ties. The rounded significand is at most 2⁵³, so its conversion to double is exact. Final scaling can produce zero or positive infinity. This proof assumes the [framework arithmetic and graph contracts](../reference/arrays-and-spans.md#graph-traversals). Independently rounded equations with inconsistent cycles fall outside the guarantee.

## Grid searches

### Nearest Exit from Entrance in Maze

[1926](https://leetcode.com/problems/nearest-exit-from-entrance-in-maze/) · **Proved** · [C# solution](../../examples/algorithms/NearestExit/Solution.cs) · [C# proof](../../examples/algorithms/NearestExit/Proof.cs) · [F# solution](../../examples/algorithms/NearestExit/Solution.fs) · [F# proof](../../examples/algorithms/NearestExit/Proof.fs) · [Tests](../../examples/algorithms/NearestExit/Program.cs)

`ShortestExit` checks a rectangular maze of up to 100 by 100 cells. The queue starts at the open entrance with distance zero. Each pop checks exactly the four orthogonal neighbors. Bounds checks guard each read and a flat mark array records each open cell at most once.

With head distance *d*, the remaining entries have distance *d* or *d* + 1 in order. A new neighbor has a path of length *d* + 1. A shorter path would have reached a predecessor in an earlier layer. The prover checks this layer step, the first-match update and the actual boundary predicate. Distance zero excludes the entrance. Exhaustion without a match gives −1.

### Rotting Oranges

[994](https://leetcode.com/problems/rotting-oranges/) · **Proved** · [C# solution](../../examples/algorithms/RottingOranges/Solution.cs) · [C# proof](../../examples/algorithms/RottingOranges/Proof.cs) · [F# solution](../../examples/algorithms/RottingOranges/Solution.fs) · [F# proof](../../examples/algorithms/RottingOranges/Proof.fs) · [Tests](../../examples/algorithms/RottingOranges/Program.cs)

`InfectionTime` compares the public return value with the cover time of the initial grid. The grid has at most 10 rows and 10 columns, with independent row arrays because the spread writes in place. The initial scan counts every fresh cell and enqueues every rotten cell at time zero.

Each first infection sets the target to 2 before enqueueing it and removes one unit from the fresh count. Two simultaneous sources cannot schedule the same fruit twice. FIFO order gives the earliest infection time for every reached target. At exhaustion the last time is the maximum, initially zero. A positive remaining count means some target was unreachable and the method must return −1. The runtime tests also compare the final grids.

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

[2542](https://leetcode.com/problems/maximum-subsequence-score/) · **Proved** · [C# solution](../../examples/algorithms/MaxScore/Solution.cs) · [C# proof](../../examples/algorithms/MaxScore/Proof.cs) · [F# solution](../../examples/algorithms/MaxScore/Solution.fs) · [F# proof](../../examples/algorithms/MaxScore/Proof.fs) · [Tests](../../examples/algorithms/MaxScore/Program.cs)

[`BestSelection`](../reference/arrays-and-spans.md#ordered-selection) checks the returned maximum for equal nonempty arrays of up to 100,000 values from 0 through 100,000, with *k* from 1 through their length. The solution copies both arrays independently, sorts the paired copies by the second value and scans backward. This preserves the pairing even when the input arrays alias.

Process indices in descending order of the second value. Until the heap fills, it contains every first value seen. Thereafter, enqueue the new value with itself as priority and dequeue one minimum. `OptimalEviction` compares that removal with an arbitrary alternative. `TopPartition` checks that old discards cannot outrank a retained old value or a retained newcomer, and that the removed minimum is no larger than the surviving old values. If the newcomer survives, it is at least the old minimum. Ties can use either copy. Thus each full heap contains the largest *k* first values of its prefix, and its running sum is exact.

`ThresholdRecord` checks that scoring keeps the greater of the previous best and the new product, including products up to 10¹⁵. At threshold *t* the heap's actual minimum second value is at least *t*. Nonnegative first values make the recorded product no greater than that feasible selection's score. Conversely, consider the last index of an optimal selection in sweep order. Its second value is the selection's minimum, even within a tie. The heap is full and its sum is at least that selection's sum. Since the threshold is nonnegative, this product is at least the optimum. Together the bounds force equality.

### Total Cost to Hire K Workers

[2462](https://leetcode.com/problems/total-cost-to-hire-k-workers/) · **Proved** · [C# solution](../../examples/algorithms/TotalCost/Solution.cs) · [C# proof](../../examples/algorithms/TotalCost/Proof.cs) · [F# solution](../../examples/algorithms/TotalCost/Solution.fs) · [F# proof](../../examples/algorithms/TotalCost/Proof.fs) · [Tests](../../examples/algorithms/TotalCost/Program.cs)

[`HiringTotal`](../reference/arrays-and-spans.md#ordered-selection) checks the returned sum for up to 100,000 costs from 1 through 100,000. The hiring count and the window width are each between 1 and the number of workers.

At every round the remaining workers in original order consist of the left heap's indices, the unseen interval and the right heap's indices. `DisjointWindows` checks the transfer of an arbitrary index when filling either side, including an empty interval. The two loops fill the left and right heaps before each hire. Each worker enters at most once. If any unseen worker remains after the fills, both windows are full. Once the interval empties the two heaps together contain every remaining worker, exactly the union required when candidate windows meet or overlap.

Each priority is the pair (cost, original index). The default tuple comparison is lexicographic, and the priority queue exposes a minimum. Removing workers preserves the relative order of original indices. `EarlierWorker` checks cross-window ties. `GlobalMinimum` compares the selected head with an arbitrary candidate from either side. With just one nonempty side its head wins directly. At least one side is nonempty before each requested hire.

The chosen heap loses one worker. At the next round, refilling that side restores its window if unseen workers remain and otherwise leaves every remaining worker eligible. This proves the partition for the next round. Adding the selected cost once per round gives the specified total, at most 10¹⁰.

## Binary search

### Guess Number Higher or Lower

[374](https://leetcode.com/problems/guess-number-higher-or-lower/) · **Proved** · [C# solution](../../examples/algorithms/GuessNumber/Solution.cs) · [C# proof](../../examples/algorithms/GuessNumber/Proof.cs) · [F# solution](../../examples/algorithms/GuessNumber/Solution.fs) · [F# proof](../../examples/algorithms/GuessNumber/Proof.fs) · [Tests](../../examples/algorithms/GuessNumber/Program.cs)

For a hidden 6 in 1 through 10, a guess of 5 rules out 1 through 5. A guess of 8 then keeps 6 through 8. The midpoint uses the distance between the bounds so their sum cannot overflow. The local `Pick` and `guess` members simulate the judge. Only the invariant reads `Pick` directly during the search. On LeetCode, inherit the provided game class and use its feedback method.

**Checked by `FindsHiddenNumber`** — Every legal hidden number is found, even when the upper bound is Int32.MaxValue.

### Successful Pairs of Spells and Potions

[2300](https://leetcode.com/problems/successful-pairs-of-spells-and-potions/) · **Proved** · [C# solution](../../examples/algorithms/SuccessfulPairs/Solution.cs) · [C# proof](../../examples/algorithms/SuccessfulPairs/Proof.cs) · [F# solution](../../examples/algorithms/SuccessfulPairs/Solution.fs) · [F# proof](../../examples/algorithms/SuccessfulPairs/Proof.fs) · [Tests](../../examples/algorithms/SuccessfulPairs/Program.cs)

With a spell of 3, potions [1, 2, 2, 4] and a target of 6, the first successful index is 1. Both twos count. Sorting turns the local boundary into a suffix, and widening the product before multiplication keeps 100,000 times 100,000 exact.

`SuffixBoundary` checks one search. `EveryBoundary` checks the whole output loop for any observed spell index. It verifies the result length and that the count for that index puts a failure immediately before the suffix and a success at its start, whenever those entries exist. Neither proof requires distinct potion values.

`IncreasingProducts` proves that multiplying by a positive spell preserves potion order without overflow. Together with ascending order, the two boundary checks therefore classify every potion, even for an empty or full suffix.

`EveryBoundary` checks that the public method clones the potions, sorts the clone and passes it to the loop with the original spells and threshold. The two arrays at the loop are distinct even when the caller passes the same array twice. The framework sorting contract supplies ascending order and preserves duplicates.

### Find Peak Element

[162](https://leetcode.com/problems/find-peak-element/) · **Proved** · [C# solution](../../examples/algorithms/FindPeak/Solution.cs) · [C# proof](../../examples/algorithms/FindPeak/Proof.cs) · [F# solution](../../examples/algorithms/FindPeak/Solution.fs) · [F# proof](../../examples/algorithms/FindPeak/Proof.fs) · [Tests](../../examples/algorithms/FindPeak/Program.cs)

A rising edge guarantees a peak on the right, possibly at the last index. A falling edge gives the symmetric guarantee on the left. Adjacent values differ, so a flat edge never occurs. The tests try every pattern of rises and falls on fourteen positions.

**Checked by `StrictPeak`** — Compare only real neighbors. A singleton is a peak even at the minimum representable integer.

### Koko Eating Bananas

[875](https://leetcode.com/problems/koko-eating-bananas/) · **Proved** · [C# solution](../../examples/algorithms/EatingSpeed/Solution.cs) · [C# proof](../../examples/algorithms/EatingSpeed/Proof.cs) · [F# solution](../../examples/algorithms/EatingSpeed/Solution.fs) · [F# proof](../../examples/algorithms/EatingSpeed/Proof.fs) · [Tests](../../examples/algorithms/EatingSpeed/Program.cs)

A pile of 7 at speed 3 takes three hours. Reserve the first banana, divide the remaining 6 by 3, then add one hour. Even an exact multiple works because reserving that banana removes the extra hour. A long accumulator handles the slowest speed across 10,000 large piles.

`WholeHours` checks rounding for one pile. `DeadlineBoundary` covers totals up to ten trillion hours and includes equality. `FirstFeasibleRate` compares the public result with an arbitrary legal rate. A proof-only array records the cumulative hours at that rate, starting at zero. It exists for every input because each of at most 10,000 piles costs at most a billion hours.

For each prefix of piles, a faster midpoint takes at most the reference time and a slower one takes at least that time. The outer search keeps every feasible candidate at or above the lower bound and every infeasible candidate below the upper bound. A billion bananas per hour always suffices because each pile takes one hour and the deadline permits at least that many hours. When the bounds meet, the returned speed is at most a candidate exactly when the candidate meets the deadline.

## Backtracking

### Letter Combinations of a Phone Number

[17](https://leetcode.com/problems/letter-combinations-of-a-phone-number/) · **Proved** · [C# solution](../../examples/algorithms/LetterCombinations/Solution.cs) · [C# proof](../../examples/algorithms/LetterCombinations/Proof.cs) · [F# solution](../../examples/algorithms/LetterCombinations/Solution.fs) · [F# proof](../../examples/algorithms/LetterCombinations/Proof.fs) · [Tests](../../examples/algorithms/LetterCombinations/Program.cs)

[`AllSpellings`](../topics/recursion.md#backtracking-with-a-shared-buffer) checks the public result. For input `"27"`, each choice on 2 contributes four words. The first block runs from `ap` to `as`, the second from `bp` to `bs` and the third from `cp` to `cs`. For any suffix with *b* spellings, choice *j* starts at row *j × b*. The prover checks that these blocks meet without gaps or overlap and that at most 256 strings are emitted.

`KeyWidth` checks each loop bound. `KeyMapping` checks the character at every legal choice against each key's first printed letter. At depth *i* the first *i* slots specify a prefix. Each child extends it by a distinct permitted letter, and later calls write only later slots. Consequently every valid spelling follows one unique path. The leaf constructs a string that copies all slots before any subsequent writes. Empty input skips the traversal.

The shared runtime harness builds the Cartesian product from an independent literal keypad and compares the entire ordered output for each input. Recursively appending every digit from 2 through 9 covers all lengths through four, including the empty input. It requires 4,681 inputs and 475,254 spellings, the sum of 26 to powers one through four. Both implementations run against this oracle.

### Combination Sum III

[216](https://leetcode.com/problems/combination-sum-iii/) · **Proved** · [C# solution](../../examples/algorithms/CombinationSum/Solution.cs) · [C# proof](../../examples/algorithms/CombinationSum/Proof.cs) · [F# solution](../../examples/algorithms/CombinationSum/Solution.fs) · [F# proof](../../examples/algorithms/CombinationSum/Proof.fs) · [Tests](../../examples/algorithms/CombinationSum/Program.cs)

[`AllSubsets`](../topics/recursion.md#backtracking-with-a-shared-buffer) checks the public method against an arbitrary subset of digits 1 through 9. For example, `[1, 2, 6]` can only come from the branch starting with 1. The proof follows the search from the original length and target. For this row it takes 1 and 2, skips 3 through 5, then takes 6. At every step the guard must allow the search to continue until the last required digit. A guard on an unreachable prefix cannot rule out a row.

At a call the chosen prefix is strictly increasing, the unused suffix starts at `first`, and the two budgets are the remaining length and sum. `SafePruning` checks the stop condition. For any feasible next digit, `FeasibleChoice` checks that every loop index through that digit passes the guard. Choosing the digit reduces both budgets and requires a strictly larger successor. Induction on the remaining length therefore covers every feasible subset once, in increasing order. Only leaves with both budgets zero are emitted. `IndependentRow` checks that the returned snapshot keeps each original position even after an arbitrary slot is overwritten.

The shared runtime harness crosses lengths 2 through 9 with targets 1 through 60. It enumerates all 512 masks over nine digits for each input, removes each returned row from the reference set exactly once, and requires that set to end empty. It also requires 480 inputs and 502 expected rows, all subsets except the empty set and nine singletons.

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

[790](https://leetcode.com/problems/domino-and-tromino-tiling/) · **Proved** · [C# solution](../../examples/algorithms/Tilings/Solution.cs) · [C# proof](../../examples/algorithms/Tilings/Proof.cs) · [F# solution](../../examples/algorithms/Tilings/Solution.fs) · [F# proof](../../examples/algorithms/Tilings/Proof.fs) · [Tests](../../examples/algorithms/Tilings/Program.cs)

Let F count full boards and G count boards missing one specified corner. Inspecting the last tiles gives F(n) = F(n−1) + F(n−2) + 2G(n−1) and G(n) = G(n−1) + F(n−2). Subtracting consecutive full-board equations gives F(n) = 2F(n−1) + F(n−3). The test uses both states for every legal width. The proof uses the shorter recurrence modulo 1,000,000,007.

`TilingFrontier` derives the shorter recurrence from tile placements. At the boundary between columns, either neither cell of the next column is occupied, just the top, just the bottom, or both. Use bits 1 and 2 for these cells and bits 4 and 8 for the following column. For each incoming mask, cover the first vacant cell with one of three domino placements or four L shapes. If another cell remains, only the second horizontal domino can fit. Always choosing the first vacancy avoids counting the same tiles in two orders.

For each of the four masks, the number of ways to finish after three more columns equals twice the number after two more columns, plus one if the incoming mask was empty. Sum this identity over all partial tilings at the boundary three columns from the end. The extra one counts precisely the complete tilings of that shorter board. The identity holds modulo 1,000,000,007 as well. The proof checks widths one and two from an empty mask. `BoardRecurrence` checks the rolling implementation against that sequence for widths 1 through 1,000.

## Multidimensional dynamic programming

### Unique Paths

[62](https://leetcode.com/problems/unique-paths/) · **Proved** · [C# solution](../../examples/algorithms/UniquePaths/Solution.cs) · [C# proof](../../examples/algorithms/UniquePaths/Proof.cs) · [F# solution](../../examples/algorithms/UniquePaths/Solution.fs) · [F# proof](../../examples/algorithms/UniquePaths/Proof.fs) · [Tests](../../examples/algorithms/UniquePaths/Program.cs)

On a 3 by 3 board, the rows evolve from [1, 1, 1] to [1, 2, 3] to [1, 3, 6]. Before writing column j, the entry to the left is current and the entry at j still belongs to the row above. The tests count choices of down moves with arbitrary-precision arithmetic for every legal pair of dimensions.

`GridPaths` checks the public method for dimensions 1 through 100. The reference table has ones along both edges. Every other entry is the sum from above and from the left, checked in 64-bit arithmetic. Each row starts 128 entries after the preceding row, so the low seven bits select a column. Padding between rows has no constraints.

The table exists for every permitted answer. Any route to an intermediate cell extends to a distinct route to the destination by a fixed suffix, so no intermediate count exceeds the final count. The proof checks initialization, every call to `Advance` and the last cell returned. `DisjointArrivals` also checks a single sweep on any compatible row.

### Longest Common Subsequence

[1143](https://leetcode.com/problems/longest-common-subsequence/) · **Proved** · [C# solution](../../examples/algorithms/LongestSubsequence/Solution.cs) · [C# proof](../../examples/algorithms/LongestSubsequence/Proof.cs) · [F# solution](../../examples/algorithms/LongestSubsequence/Solution.fs) · [F# proof](../../examples/algorithms/LongestSubsequence/Proof.fs) · [Tests](../../examples/algorithms/LongestSubsequence/Program.cs)

For `abcde` and `ace`, the matching final e extends a common subsequence of the shorter prefixes. With unequal final characters at least one must be dropped. Save the old diagonal before updating the row. A separate recursive search checks every pair of binary strings through length five.

`BestSubsequence` checks the choice at a cell. `LongestSubsequenceTable` compares the public method with a table over every pair of prefixes through length 1,000, including empty prefixes. Both edges start at zero. Each cell is bounded by the shorter prefix length, so the reference bound of 1,000 covers every input.

Before each update the overwritten columns agree with the new row, the untouched columns agree with the previous row and the saved diagonal is the previous value one column to the left. The proof checks that the final result is the entry for both complete strings.

### Best Time to Buy and Sell Stock with Transaction Fee

[714](https://leetcode.com/problems/best-time-to-buy-and-sell-stock-with-transaction-fee/) · **Proved** · [C# solution](../../examples/algorithms/StockFee/Solution.cs) · [C# proof](../../examples/algorithms/StockFee/Proof.cs) · [F# solution](../../examples/algorithms/StockFee/Solution.fs) · [F# proof](../../examples/algorithms/StockFee/Proof.fs) · [Tests](../../examples/algorithms/StockFee/Program.cs)

After day zero, holding no share is worth zero and holding one is worth the negative purchase price. Each later state either persists or comes from the other state via one trade. A sale pays the fee once. At most 25,000 completed sales at 50,000 per sale bound both balances from above. Tests enumerate all buy, sell and skip choices on eight-day histories over three prices.

**Checked by `CashChoice` and `TradingHistory`** — Each balance matches the optimum over legal choices for its holding state. The final result uses the cash state.

### Edit Distance

[72](https://leetcode.com/problems/edit-distance/) · **Proved** · [C# solution](../../examples/algorithms/EditDistance/Solution.cs) · [C# proof](../../examples/algorithms/EditDistance/Proof.cs) · [F# solution](../../examples/algorithms/EditDistance/Solution.fs) · [F# proof](../../examples/algorithms/EditDistance/Proof.fs) · [Tests](../../examples/algorithms/EditDistance/Program.cs)

Changing `cat` to `cut` costs one replacement. The diagonal represents a match or replacement, the cell to the left an insertion and the cell above a deletion. The first row and column charge one operation per character. Tests compare all short binary strings against a direct recursive search.

`CheapestEdit` checks the local minimum. `EditDistanceTable` checks the complete method against a table of prefix distances. An empty prefix costs the length of the other prefix. Each distance fits within 500 because substitutions followed by insertions or deletions cost at most the longer length.

The proof checks the initialized first row, the first column of every subsequent row, the saved diagonal and both sides of the moving update position. It then compares the returned value with the final prefix distance.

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

[1268](https://leetcode.com/problems/search-suggestions-system/) · **Proved** · [C# solution](../../examples/algorithms/SearchSuggestions/Solution.cs) · [C# proof](../../examples/algorithms/SearchSuggestions/Proof.cs) · [F# solution](../../examples/algorithms/SearchSuggestions/Solution.fs) · [F# proof](../../examples/algorithms/SearchSuggestions/Proof.fs) · [Tests](../../examples/algorithms/SearchSuggestions/Program.cs)

[`EveryPrefix`](../reference/arrays-and-spans.md#ordered-selection) checks every returned row for up to 1,000 products and a search word of up to 1,000 characters. The array and word must be nonempty. The solution sorts the products in place. The runtime oracle keeps the original order separately to catch lost products.

After the ordinal sort the full half-open interval matches the empty prefix. Inside the interval for the previous prefix, compare the next characters, assigning an ended product a value below any letter. This sequence is nondecreasing because the earlier characters are identical. `ExtendPrefix` checks that the single-character comparison decides membership in the extended prefix, including products that just ended.

`TrimRange` checks that removing either mismatching endpoint decreases the width without removing a match. Both loops guard against an empty interval. If any interval remains, the two endpoints now match. `FirstThree` checks that every intervening character also matches by order, and that the exclusive row end includes exactly the available first three positions. A discarded product cannot match any longer prefix. The scan appends the products in this range to a fresh row for this prefix, and the entire surviving interval, including matches beyond the first three, is available for the next character.

## Intervals

### Non-overlapping Intervals

[435](https://leetcode.com/problems/non-overlapping-intervals/) · **Proved** · [C# solution](../../examples/algorithms/EraseOverlap/Solution.cs) · [C# proof](../../examples/algorithms/EraseOverlap/Proof.cs) · [F# solution](../../examples/algorithms/EraseOverlap/Solution.fs) · [F# proof](../../examples/algorithms/EraseOverlap/Proof.fs) · [Tests](../../examples/algorithms/EraseOverlap/Program.cs)

After choosing [1, 2], the interval [2, 3] still fits. Replacing a chosen interval by a compatible one that finishes earlier leaves every later choice available. Tests enumerate all subsets on short inputs, including duplicates.

`FewestRemovals` checks a certificate for the sorted scan. The observed index occurs only in loop invariants, so the scan builds the same certificate for every index. Each interval belongs to a consecutive group with a common point. Its start is strictly below that point and its end is at least the point. Any two intervals in a group overlap for a positive length, so at most one can be retained.

The first interval of each group ends at the group point. The first interval of the next group begins at or beyond that point. Keeping these first intervals attains the bound, and the method subtracts their count from the number of intervals. `EarlierFinish` also checks the local exchange rule.

The prover checks that the public method copies column one, sorts the rows by those ends, then reads column zero from the reordered rows and passes both columns to the scan. The framework contract for `Array.Sort(ends, ranges)` keeps each key with its row, including ties. The two columns use linear extra space. Only the proof build records the groups and points.

### Minimum Number of Arrows to Burst Balloons

[452](https://leetcode.com/problems/minimum-number-of-arrows-to-burst-balloons/) · **Proved** · [C# solution](../../examples/algorithms/MinimumArrows/Solution.cs) · [C# proof](../../examples/algorithms/MinimumArrows/Proof.cs) · [F# solution](../../examples/algorithms/MinimumArrows/Solution.fs) · [F# proof](../../examples/algorithms/MinimumArrows/Proof.fs) · [Tests](../../examples/algorithms/MinimumArrows/Program.cs)

The closed intervals [1, 2] and [2, 3] share a shot at 2. Move a shot hitting the earliest ending balloon to that endpoint. Any balloon it already hit starts no later than the old position and ends no earlier than the chosen endpoint. Tests try all subsets of right endpoints.

`MinimumShots` checks a group number and shot position at an arbitrary index in the sorted scan. The scan cannot read that index when choosing shots or writing either array. Group numbers start at one, stay the same or increase by one. Every balloon contains its group’s shot, including both endpoints. The last group number is the reported count.

The first balloon of each group ends at the shot. Each later group starts strictly beyond the preceding shot, so those first balloons are pairwise disjoint. Every solution needs at least that many shots. `RightmostShot` also checks the local exchange rule.

The prover checks that the public method copies column one, sorts the rows by those ends, then reads column zero from the reordered rows and passes both columns to the scan. The framework contract for `Array.Sort(ends, ranges)` keeps each key with its row, including ties. The two columns use linear extra space. Only the proof build records the groups and points.

## Monotonic stacks

### Daily Temperatures

[739](https://leetcode.com/problems/daily-temperatures/) · **Proved** · [C# solution](../../examples/algorithms/DailyTemperatures/Solution.cs) · [C# proof](../../examples/algorithms/DailyTemperatures/Proof.cs) · [F# solution](../../examples/algorithms/DailyTemperatures/Solution.fs) · [F# proof](../../examples/algorithms/DailyTemperatures/Proof.fs) · [Tests](../../examples/algorithms/DailyTemperatures/Program.cs)

For [70, 69, 69, 72], a jump from either 69 lands on 72. If today is at least as warm as a later day, every position its jump bypasses is also too cold for today. The invariant follows one arbitrary challenger through the entire backwards scan. A zero answer must rule out every later day.

**Checked by `FirstWarmer`** — The output length matches the input. Each positive wait reaches a warmer day without passing an earlier warmer one. Each zero excludes all warmer successors.

### Online Stock Span

[901](https://leetcode.com/problems/online-stock-span/) · **Proved** · [C# solution](../../examples/algorithms/StockSpan/Solution.cs) · [C# proof](../../examples/algorithms/StockSpan/Proof.cs) · [F# solution](../../examples/algorithms/StockSpan/Solution.fs) · [F# proof](../../examples/algorithms/StockSpan/Proof.fs) · [Tests](../../examples/algorithms/StockSpan/Program.cs)

After prices [100, 80, 60, 70, 60, 75], the span for 75 is four. The search jumps over the block ending at 70 because every price in it is at most 70. The constructor creates distinct storage for 10,000 calls. Each update preserves an arbitrary earlier entry and records the exact new span. This establishes the same block property for the next call.

**Checked by `EmptySpans` and `LongestSuffix`** — The initial history is empty. The update preserves old entries and returns the longest qualifying suffix, including ties.
