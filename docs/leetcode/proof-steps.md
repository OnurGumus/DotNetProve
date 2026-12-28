# Proving a solution in steps

Start with the [study plan](study-plan.md) or choose a topic below. Each example has the same public behavior and runtime tests in C# and F#. Run a pair from the repository root with the [prerequisites](index.md#run-a-proof) installed.

```sh
python3 examples/algorithms/check.py SearchBST FindPeak
python3 examples/algorithms/check.py --fsharp SearchBST FindPeak
```

Each named DotNetProve check targets 32 and 64 bits in both languages.
**Proved** covers the stated behavior under the documented assumptions.
**Composed** combines checked steps with a written proof of the surrounding
control flow. The induction, the correspondence between local variables and
proof parameters, and the use of library contracts require human review.
**Exhaustive** adds an independent check of the public method over its full
finite input domain. Runtime checks execute on the host, separately from
the two proof widths. [Read the results](index.md#read-the-results).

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
| [Decode String](#decode-string) | Return the old offset after copying a block. | A nonempty copy must advance by the block length. |
| [Lowest Common Ancestor](#lowest-common-ancestor-of-a-binary-tree) | Give both targets the same bit. | When the root is one target and its child the other, the search exhausts the stack. |
| [Reorder Routes](#reorder-routes-to-make-all-paths-lead-to-the-city-zero) | Charge one on the way back to the parent. | On the single road from 0 to 1 the method counts two reversals instead of one. |
| [Path Sum III](#path-sum-iii) | Increment the departing prefix instead of decrementing it. | With a root and two children all holding zero, target zero gives seven paths instead of five. |
| [Combination Sum III](#combination-sum-iii) | Return the working buffer instead of copying it. | A later write changes a saved row. |
| [Search Suggestions](#search-suggestions-system) | Cap the slice at two. | The third matching product goes missing. |
| [Successful Pairs](#successful-pairs-of-spells-and-potions) | Multiply before widening to `long`. | The product can overflow a signed 32-bit integer. |
| [Koko Eating Bananas](#koko-eating-bananas) | Change `<=` to `<` in `MeetsDeadline`. | `DeadlineBoundary` rejects a run finishing in the last available hour. |

## Stacks

### Removing Stars From a String

[2390](https://leetcode.com/problems/removing-stars-from-a-string/) · **Proved** · [C# solution](../../examples/algorithms/RemoveStars/Solution.cs) · [C# proof](../../examples/algorithms/RemoveStars/Proof.cs) · [F# solution](../../examples/algorithms/RemoveStars/Solution.fs) · [F# proof](../../examples/algorithms/RemoveStars/Proof.fs) · [Tests](../../examples/algorithms/RemoveStars/Program.cs)

Read `ab*c` from left to right. The stack depths are 0, 1, 2, 1, 2. Both `b` and `c` occupy slot 1, but only `c` survives. Returning to depth 1 after reading `b` identifies exactly when that letter was erased.

`SurvivingPrefix` accepts a proof-only table of prefix balances. Its initial zero and unit steps determine it uniquely. Nonnegative balances express the problem's guarantee that each pop is legal. For each slot below the final height, take the last upward step from that slot. It exists because the depth starts at zero and moves by one. The prover checks the final length and the character at every such surviving position. Only the [spec](../../examples/algorithms/RemoveStars/Proof.fs) receives the table and the observed index. See [how the loop keeps a surviving entry](../topics/loops.md#tracking-a-surviving-entry).

### Asteroid Collision

[735](https://leetcode.com/problems/asteroid-collision/) · **Proved** · [C# solution](../../examples/algorithms/AsteroidCollision/Solution.cs) · [C# proof](../../examples/algorithms/AsteroidCollision/Proof.cs) · [F# solution](../../examples/algorithms/AsteroidCollision/Solution.fs) · [F# proof](../../examples/algorithms/AsteroidCollision/Proof.fs) · [Tests](../../examples/algorithms/AsteroidCollision/Program.cs)

In `[8, 2, -5]`, the incoming asteroid destroys 2 and then meets 8. Why is it safe to settle the prefix first? Two possible collisions cannot share an asteroid. The shared asteroid would have to move in both directions. Disjoint collisions commute, and each collision shortens the list. Inducting on length therefore gives the same final survivors for every order of reductions.

`CollisionOutcome` checks the magnitude comparison. `ExposedPair` checks when the top disappears, when the incoming asteroid survives and when its predecessor must fight next. The predecessor can have either sign.

Start with an empty, settled stack. Only the new last pair can violate that property. On a loss or tie the newcomer is gone, leaving either the old stack or its prefix. On a win, the loop removes just the top and retests the same newcomer against the shorter stack. With zero or one old entry, a pop leaves no predecessor to check. At a safe boundary the single append preserves order. Thus each iteration ends with the settled prefix, and every retry consumes an old entry. Both implementations copy the occupied slice.

`Survivors` specifies the row of survivors after each arrival. An incoming left mover removes the maximal suffix of smaller right movers. The boundary then decides whether to append, cancel a tie or keep the remaining row. Each row depends only on the previous one and the arrival. The spec compares the returned length and an arbitrary output position with the last row. The reference arrays are separate from the input and are never passed to the solution.

For each legal input, start row zero empty. Scan each previous row backwards until the first entry that can stay, then apply the boundary rule. This constructs a unique length and occupied prefix for every row. Row `i` has at most `i` entries, so the 16,384 slots between row starts fit even the longest input of 10,000. The verifier checks the [two loops](../topics/loops.md#checking-a-buffer-that-shrinks-before-a-write) against these rows. The argument that all collision orders agree is given above.

### Decode String

[394](https://leetcode.com/problems/decode-string/) · **Composed** · [C# solution](../../examples/algorithms/DecodeString/Solution.cs) · [C# proof](../../examples/algorithms/DecodeString/Proof.cs) · [F# solution](../../examples/algorithms/DecodeString/Solution.fs) · [F# proof](../../examples/algorithms/DecodeString/Proof.fs) · [Tests](../../examples/algorithms/DecodeString/Program.cs)

In `2[x3[ab]]`, the inner close produces `xababab` before the outer close doubles it. Maintain one frame per unmatched opening bracket. Each frame holds the decoded parent prefix and the pending repeat count. The active text holds all completed terms since the most recent opening bracket.

`DecimalPlace` checks the digit update. Before another digit of a legal count through 300 the prefix is at most 30. A literal extends the active text. An opening bracket saves the pair, clears the text and resets the count. A valid closing bracket always has a matching opening bracket on top. Nested terms have already closed, so the popped count applies to the entire active text.

`FrameCapacity` checks the allocated length against wide arithmetic. `AppendBlock` checks the returned offset and every position inside and outside a copy. After copying the parent and then *j* children the offset is the parent length plus *j* child lengths. While *j* is below the count another child fits. The final offset fills the array exactly. The decoded output limit of 100,000 also bounds each intermediate text because repetitions are positive. Constructing the string copies this array. Valid input ends with no pending digits or frames, so the active text is the complete decoding.

## Queues

### Number of Recent Calls

[933](https://leetcode.com/problems/number-of-recent-calls/) · **Proved** · [C# solution](../../examples/algorithms/RecentCounter/Solution.cs) · [C# proof](../../examples/algorithms/RecentCounter/Proof.cs) · [F# solution](../../examples/algorithms/RecentCounter/Solution.fs) · [F# proof](../../examples/algorithms/RecentCounter/Proof.fs) · [Tests](../../examples/algorithms/RecentCounter/Program.cs)

With calls at 1, 100, 3001 and 3002 the answers are 1, 2, 3 and 3. At 3001 the first call is exactly 3,000 milliseconds old and still counts. The next call removes it.

`EmptyHistory` checks the initial cursors and capacity. `InclusiveWindow` checks a whole `Ping` with any previously expired prefix, any available append slot and any old position. Appending preserves the earlier timestamps. The first retained time is in range, every preceding time has expired and the returned count equals the suffix length. Increasing timestamps ensure all later entries qualify and an expired entry stays expired at the next call. The 10,000-call limit supplies the free slot.

### Dota2 Senate

[649](https://leetcode.com/problems/dota2-senate/) · **Proved** · [C# solution](../../examples/algorithms/Dota2Senate/Solution.cs) · [C# proof](../../examples/algorithms/Dota2Senate/Proof.cs) · [F# solution](../../examples/algorithms/Dota2Senate/Solution.fs) · [F# proof](../../examples/algorithms/Dota2Senate/Proof.fs) · [Tests](../../examples/algorithms/Dota2Senate/Program.cs)

`SurvivingParty` checks the public method for every string of 1 to 10,000 R and D seats. Both loops terminate without throwing or overflowing, and the named party held at least one seat. This settles the winner for unanimous inputs. The [two-queue proof](../reference/collections.md#dividing-work-between-two-queues) tracks where each index goes and uses the total number of pending turns as the decreasing measure.

`OpeningBloc` proves the winner for every allowed length when one party holds the first half of the seats, rounded up. The condition `i < seats.Length - i` selects exactly these positions. In `DDDRR`, for instance, D has three turns before the first R. Both R senators lose their turns before they can act. More generally, if there are *m* opponents, the first *m* turns precede all of them. The [queue order check](../reference/collections.md#repeating-appointments) preserves that lead after each ban. With the comparison reversed, even `RD` gives the wrong answer.

`TurnOrder` checks the public result for **every** legal seating against a separate model. The model deletes the first opponent and moves the actor to the back by issuing consecutive tickets. The implementation schedules that actor one round later. The [schedule comparison](../reference/collections.md#comparing-schedules) checks that both clocks preserve the same turn order. To compare different bans, the next checks represent the live turns as a string.

`BanExchange` compares the two possible next turns for any pair of opposing targets. In `RDRD`, banning the last D leaves `DRR` after the actor moves to the back. Banning the first D leaves `RDR`. The only change is that a D moves one position later. In `RDD` the targets are adjacent, so both choices leave `DR`.

The proof checks every position in both resulting strings. For distinct targets, the opposing turn moves across exactly `late - early - 1` positions. Each adjacent swap fixes the next character and leaves a shorter suffix to check. [String induction](../topics/recursion.md#string-induction) verifies this step in `Slide` and its F# counterpart.

`SmallSenate` checks the public method on all 30 seatings of one through four senators. At those sizes a majority wins and the first senator breaks a tie. The proof follows both [queue selections](../reference/collections.md#choosing-a-queue), first when assigning seats and again after a ban. The majority rule stops working at five seats. In `RRDDD`, the two R senators ban two D senators before D gets a turn, and R wins.

In `RDD`, the first R bans the first D. The second D acts at 2 before R returns at 3. D gets time 5 in the implementation and ticket 4 in the model. Both return Dire. The initial queues partition the seat indices in increasing order. Their heads give the earliest actor and earliest opponent. `NextRound` and `LiveWindow` check the seat and ordering arithmetic, including a surviving ally ahead of the banned opponent. The new turn goes after every survivor and all live turns still span less than one round. There are at most *n* − 1 bans, so the largest new turn is below *n*², at most 100,000,000. The nonempty queue at termination identifies the sole surviving party.

`RadiantWins` returns the greedy winner as a Boolean. It reads the actor at the front, removes the first opponent and puts the actor last. With no opponent left, it returns whether the actor is R. [Determinism and string induction](../topics/recursion.md#reusing-a-recursive-result) let the following proofs refer to this same result across calls.

`MoreAllies` compares two greedy games of the same length, from 1 to 10,000 seats. The second game can change any D turns to R while keeping every R. If both games still have opponents, each actor bans its own first opponent. The proof checks that the shorter strings still satisfy the same relation, even when the actors or targets differ. When either game is unanimous, D has won the original game or R has won the improved game. Either result rules out an R win turning into a loss.

`EarlierAlly` compares two games that differ only by changing an adjacent `DR` to `RD`. In `RRDDRD` and `RRDRDD`, the first R bans the D at index 2 in both games. That leaves `RDRDR` and `RRDDR`. The swapped pair has moved from index 3 to index 1. The proof checks three cases for every legal pair.

- If the ban comes before the pair, removing the actor and the target shifts the pair two places toward the front. Repeat the comparison on the shorter strings.
- If the actor bans a member of the pair, the same party survives in both strings and the continuations coincide.
- If the pair starts at the front, `DRw` and `RDw` become `wD` and `wR`. This is exactly one change of ally. Both this case and equal continuations satisfy `MoreAllies`.

`Delay` moves a turn any number of places later. Each recursive call crosses one neighbor. Equal parties leave the string unchanged. When D crosses R, `EarlierAlly` preserves an R win. When R crosses D, the same implication read backwards by contraposition preserves a D win. With no places left to cross, `MoreAllies` applies to the identical strings.

`EarlierBan` checks **every pair of distinct legal bans** for either acting party, through 10,000 seats. Removing the actor shifts the earlier target to `early - 1` in the continuation that banned the later target. In the other continuation the remaining opponent sits at `late - 2`. The proof checks the preconditions of `Delay` on these actual continuations. If the actor wins after the later ban with greedy play from there, it also wins after the earlier ban. Fewer than three seats cannot offer two distinct bans.

`Agreement` proves that the public queue algorithm returns the same winner as `RadiantWins`. With one party left, both return that party. Otherwise the [one-step comparison](../reference/collections.md#comparing-schedules) checks that the live queue labels after one ban match the shorter string from `AfterBan`. For example, `RDD` becomes `DR`. The recursive call proves agreement on that shorter game.

`Play` gives the predicted winner a fixed strategy and lets the opponent choose **any legal ban**. With *m* senators left, the opponent can choose a target in `choices[m - 2]`. An invalid choice defaults to the first opponent. Exactly one senator leaves on each turn, so no two turns use the same slot. Every legal sequence of responses fits in this array, including responses chosen after seeing earlier moves.

`WinningStrategy` takes the party named by the public method and checks that it wins for every such array. On that party's turn, taking the first opponent gives the next greedy game. On the other party's turn, `Delay` shows that choosing a later target cannot turn the predicted winner's win into a loss. Induction on the remaining seats finishes the proof. Neither side can force a different result against that strategy.

The runtime oracle independently solves the game by considering legal bans for every seating through length 12.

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

For `5 → 4 → 2 → 3`, the outer pair sums to 8 and the inner pair sums to 6.
Returning 9 would bound both sums, but no pair reaches 9. Returning 6 would
pick a real pair, but miss the larger sum.

**Checked by `TwinMaximum`** — The spec builds a chain from the input values
and calls `PairSum`. Every allowed list has such a sequence, including lists
with repeated values. The verifier [checks the copy](../topics/linked-lists.md#copying-values-in-order)
and follows the call to `Maximum`. Each completed entry holds the sum at
indices `i` and `n - 1 - i`. The result bounds every sum and equals at least
one of them. The proof covers lengths 2 through 100,000 and values 1 through
100,000. It also works for odd lengths, leaving the middle node unpaired.

## Binary trees

### Maximum Depth of Binary Tree

[104](https://leetcode.com/problems/maximum-depth-of-binary-tree/) · **Proved** · [C# solution](../../examples/algorithms/MaxDepth/Solution.cs) · [C# proof](../../examples/algorithms/MaxDepth/Proof.cs) · [F# solution](../../examples/algorithms/MaxDepth/Solution.fs) · [F# proof](../../examples/algorithms/MaxDepth/Proof.fs) · [Tests](../../examples/algorithms/MaxDepth/Program.cs)

An empty tree contributes zero. A nonempty path visits the current node and continues into at most one child. By induction, one of those children supplies a path as long as its computed height. Adding one to the larger height therefore gives an attainable upper bound. A leaf has height one. The recursive code needs enough call stack for the tree height.

`LongestExtension` checks the arithmetic on two child heights. [`DepthMatchesLongestPath`](../topics/binary-trees.md#comparing-two-recursive-tree-queries) checks the public method, including which child each call visits. Its separate reference extends each path by one before comparing the two lengths. The spec allows every finite binary tree with at most 10,000 levels. This covers the problem's limit of 10,000 nodes.

For a root with only a right leaf, reading the left child twice returns one instead of two. The arithmetic check still passes. The public method check catches the mistake.

### Leaf-Similar Trees

[872](https://leetcode.com/problems/leaf-similar-trees/) · **Proved** · [C# solution](../../examples/algorithms/LeafSimilar/Solution.cs) · [C# proof](../../examples/algorithms/LeafSimilar/Proof.cs) · [F# solution](../../examples/algorithms/LeafSimilar/Solution.fs) · [F# proof](../../examples/algorithms/LeafSimilar/Proof.fs) · [Tests](../../examples/algorithms/LeafSimilar/Program.cs)

A single internal node inserted above a leaf can change the shape without changing the leaf sequence. Traverse left before right and emit a value only when neither child exists. Pushing right first on a stack achieves the same order. The comparison checks every position, including duplicates, and rejects a shorter matching prefix.

The traversal argument uses induction on the number of unvisited nodes. The stack represents the leaf sequences still to emit, from top to bottom. Popping a leaf emits its value once. Popping an internal node replaces its sequence with the left and right sequences in that order. The total number of unvisited nodes drops by one.

[`CompareTraversals`](../topics/binary-trees.md#comparing-traversal-values) checks the public method on two trees of 1 to 200 nodes each. They may share nodes. The verifier checks the size function, both traversals and the comparison loop. The proof assumes successful allocation and enough stack for recursion. `LeafOrder` also checks the comparison on arbitrary arrays of up to 200 elements.

### Count Good Nodes in Binary Tree

[1448](https://leetcode.com/problems/count-good-nodes-in-binary-tree/) · **Proved** · [C# solution](../../examples/algorithms/GoodNodes/Solution.cs) · [C# proof](../../examples/algorithms/GoodNodes/Proof.cs) · [F# solution](../../examples/algorithms/GoodNodes/Solution.fs) · [F# proof](../../examples/algorithms/GoodNodes/Proof.fs) · [Tests](../../examples/algorithms/GoodNodes/Program.cs)

On a path `3 → 1 → 3`, both 3s count. Pass the maximum of the current value and all ancestors to each child. The current value equals that maximum exactly when it qualifies. Giving each pending branch its own maximum prevents a large value on the left from hiding good nodes on the right.

`AncestorThreshold` checks how equality affects the path maximum.
[`CountMatchesPaths`](../topics/binary-trees.md#comparing-a-stack-traversal-with-recursion)
compares the public method with a recursive count on every nonempty binary
tree of up to 100,000 nodes. Values may be any signed 32-bit integers.
The root counts even if its value is the smallest integer. If the left child
of 3 is 1, passing the old maximum to that child would count both nodes.
The verifier finds that error on a two-node tree.

### Path Sum III

[437](https://leetcode.com/problems/path-sum-iii/) · **Proved** · [C# solution](../../examples/algorithms/PathSum/Solution.cs) · [C# proof](../../examples/algorithms/PathSum/Proof.cs) · [F# solution](../../examples/algorithms/PathSum/Solution.fs) · [F# proof](../../examples/algorithms/PathSum/Proof.fs) · [Tests](../../examples/algorithms/PathSum/Program.cs)

A three-node chain of zeroes has six paths of sum zero. To keep equal sums at different depths distinct, count their occurrences. At entry to a node each dictionary lookup equals the number of matching prefixes strictly above the node, including the empty prefix seeded once at zero. An absent key and a stored zero have the same meaning.

`PathDifference` checks the subtraction that identifies a matching start. Look up the required prefix before adding this node, so the empty path is excluded. `BranchScope` checks the actual dictionary updates at an arbitrary key, including the key being updated. Entering adds one occurrence of the current prefix. Leaving removes it and restores every lookup.

[`CountPaths`](../topics/binary-trees.md#counting-matches-along-a-branch) compares the public method with a recursive specification that counts matching starts in an immutable sequence. The verifier checks the zero seed, the lookup, the arguments and dictionary at each child call, the sum of the three counts and the restored frequencies. The induction covers the empty tree and trees of up to 1,000 nodes, with arbitrary signed 32-bit keys and targets. It assumes successful allocation and enough space for recursion.

### Longest ZigZag Path in a Binary Tree

[1372](https://leetcode.com/problems/longest-zigzag-path-in-a-binary-tree/) · **Proved** · [C# solution](../../examples/algorithms/LongestZigZag/Solution.cs) · [C# proof](../../examples/algorithms/LongestZigZag/Proof.cs) · [F# solution](../../examples/algorithms/LongestZigZag/Solution.fs) · [F# proof](../../examples/algorithms/LongestZigZag/Proof.fs) · [Tests](../../examples/algorithms/LongestZigZag/Program.cs)

For a path with directions left, left, right, the longest alternating
suffix has two edges. A left edge extends a path ending in a right edge
and resets the right-edge length to zero. A right edge does the reverse.
Zero lets a new path start at any node.

`AlternatingExtension` checks the one-edge bound.
[`LongestAlternatingPath`](../topics/binary-trees.md#comparing-a-stack-traversal-with-recursion)
compares the public method with a recursive maximum over all endpoints.
The proof covers every nonempty binary tree of up to 50,000 nodes. If a
left edge extends the previous left-edge length, two consecutive left
edges give 2 when the longest alternating path has only one edge.

### Lowest Common Ancestor of a Binary Tree

[236](https://leetcode.com/problems/lowest-common-ancestor-of-a-binary-tree/) · **Proved** · [C# solution](../../examples/algorithms/LowestCommonAncestor/Solution.cs) · [C# proof](../../examples/algorithms/LowestCommonAncestor/Proof.cs) · [F# solution](../../examples/algorithms/LowestCommonAncestor/Solution.fs) · [F# proof](../../examples/algorithms/LowestCommonAncestor/Proof.fs) · [Tests](../../examples/algorithms/LowestCommonAncestor/Program.cs)

[`FirstContainingSubtree`](../topics/binary-trees.md#finding-the-first-match-in-postorder) compares the returned node by identity with the first node in postorder whose subtree contains both targets. All common ancestors lie on one path. Descendants come first, so the first match is the lowest. A target can itself be that match.

`BothTargets` and `PostorderSplit` check the membership bits separately. The public proof checks the stack operations, child lookups, early exit and returned identity. It covers trees of up to 100,000 ordinary `TreeNode` instances with two distinct targets present. Values may repeat. The proof assumes successful allocation and ordinary framework collection behavior.

### Binary Tree Right Side View

[199](https://leetcode.com/problems/binary-tree-right-side-view/) · **Proved** · [C# solution](../../examples/algorithms/RightSideView/Solution.cs) · [C# proof](../../examples/algorithms/RightSideView/Proof.cs) · [F# solution](../../examples/algorithms/RightSideView/Solution.fs) · [F# proof](../../examples/algorithms/RightSideView/Proof.fs) · [Tests](../../examples/algorithms/RightSideView/Program.cs)

[`LastAtEachDepth`](../topics/binary-trees.md#reading-a-tree-by-level) compares the complete public result with the last value in each row of `TreeLevels`. The proof covers empty trees and all trees of up to 100 nodes, including repeated values.

At the start of a level the FIFO queue lists precisely its nodes in left-to-right order. This holds initially for a singleton root. A null root never enters the queue and yields an empty list.

Freeze the width. After *i* removals the queue contains the remaining parents followed by the children of the first *i* parents. `LevelBoundary` checks that a pop shifts every surviving position by one, preserves which segment it belongs to, and leaves only children exactly at the visible position. Enqueuing each nonnull left child before its right sibling preserves the order within a family. FIFO preserves the order between families. Thus the next iteration begins with precisely the next level. `RightmostPosition` checks that the last parent qualifies and none to its left can qualify. The sole appended value per level gives the view. Each node enters and leaves once.

### Maximum Level Sum of a Binary Tree

[1161](https://leetcode.com/problems/maximum-level-sum-of-a-binary-tree/) · **Proved** · [C# solution](../../examples/algorithms/MaxLevelSum/Solution.cs) · [C# proof](../../examples/algorithms/MaxLevelSum/Proof.cs) · [F# solution](../../examples/algorithms/MaxLevelSum/Solution.fs) · [F# proof](../../examples/algorithms/MaxLevelSum/Proof.fs) · [Tests](../../examples/algorithms/MaxLevelSum/Program.cs)

[`FirstHighestTotal`](../topics/binary-trees.md#reading-a-tree-by-level) checks the public method against the first index of the largest row sum plus one. It covers nonempty trees of up to 10,000 nodes with each value between −100,000 and 100,000 inclusive.

The queue starts with the root. Each inner loop takes exactly the width measured before any children were added. Its first *i* pops remove the first *i* parents of that level. Appended children wait behind all remaining parents, and every child has one parent. At the frozen width the queue is therefore exactly the next level. A finite tree eventually exhausts this queue.

`LevelTotal` checks that each addition agrees with wide arithmetic and preserves the bound of 100,000 times the number of nodes processed. The zero initial sum and 10,000-node limit keep every real total above the initial sentinel, even if every value is negative. The counter increments before the first comparison, so the root is level one. `WinnerIndex` checks initialization and the one-based replacement rule. `EarliestPeak` compares a replacement against an arbitrary earlier contender. Strict improvement replaces the winner, while equality keeps the smaller index. Induction over completed levels yields the earliest maximum.

### Search in a Binary Search Tree

[700](https://leetcode.com/problems/search-in-a-binary-search-tree/) · **Proved** · [C# solution](../../examples/algorithms/SearchBST/Solution.cs) · [C# proof](../../examples/algorithms/SearchBST/Proof.cs) · [F# solution](../../examples/algorithms/SearchBST/Solution.fs) · [F# proof](../../examples/algorithms/SearchBST/Proof.fs) · [Tests](../../examples/algorithms/SearchBST/Program.cs)

A search for 4 below a root of 7 can discard the entire right subtree. The prover checks that every continuing branch enters a strict child and preserves membership of the requested key. That descent terminates on a finite tree.

`FindsOriginalNode` snapshots the keys before the call. A null answer requires absence. A hit requires presence and the requested key on the returned object. Strict ordering gives uniqueness, and the traversal cannot allocate a replacement or change the tree. In the regression test, returning the original root on a hit fails on a root of −1 with a right child of 0.

## Graphs

### Keys and Rooms

[841](https://leetcode.com/problems/keys-and-rooms/) · **Proved** · [C# solution](../../examples/algorithms/KeysAndRooms/Solution.cs) · [C# proof](../../examples/algorithms/KeysAndRooms/Proof.cs) · [F# solution](../../examples/algorithms/KeysAndRooms/Solution.fs) · [F# proof](../../examples/algorithms/KeysAndRooms/Proof.fs) · [Tests](../../examples/algorithms/KeysAndRooms/Program.cs)

[`ReachAll`](../topics/prefix-sets-and-grids.md#searching-a-graph) compares the public method with whether the set reachable from room zero has as many members as there are rooms. The proof covers stable adjacency lists of 1 to 1,000 rooms with valid keys. It allows cycles, duplicate keys and keys to the current room.

Start with room zero marked and pending, and all other rooms locked. When a room is popped, count it as processed while inspecting its keys. `FirstKey` checks that a discovery changes just the selected mark and succeeds once. `WorkPartition` checks that the remaining count decreases exactly when a room is newly scheduled. Thus processed, pending and locked rooms still partition the building. Each push has a path from zero, obtained by extending the path to the key holder.

Every room is pushed at most once, so the finite stack eventually empties. If a reachable room were still locked, take the first locked room on a path from zero. Its predecessor was marked, hence processed, and its key would have unlocked that room. This contradiction proves completeness. At exhaustion `left == 0` therefore means every room is reachable.

### Number of Provinces

[547](https://leetcode.com/problems/number-of-provinces/) · **Proved** · [C# solution](../../examples/algorithms/Provinces/Solution.cs) · [C# proof](../../examples/algorithms/Provinces/Proof.cs) · [F# solution](../../examples/algorithms/Provinces/Solution.fs) · [F# proof](../../examples/algorithms/Provinces/Proof.fs) · [Tests](../../examples/algorithms/Provinces/Program.cs)

[`CountComponents`](../topics/prefix-sets-and-grids.md#searching-a-graph) checks the public result against the number of connected components of a symmetric binary adjacency matrix. It covers 1 to 200 cities, with either value on the diagonal.

Start a flood only at an unmarked city. The seed is marked before it is pushed. Every pop scans its complete matrix row. `FrontierEdge` checks the old and new marks and `FloodClosure` checks that every neighbor is included without crossing components. New cities are marked before insertion. Even a self-loop cannot schedule a duplicate. The stack empties after at most one pop per city.

On a path from the seed, a first unmarked vertex would have a marked predecessor whose row had already been scanned. Hence the flood covers its whole component. Symmetry makes these components disjoint. Before the outer scan reaches city *i*, exactly those components whose least city is smaller than *i* have been flooded. `ComponentMinimum` checks the resulting count update. Each component contributes once, at its minimum city.

### Reorder Routes to Make All Paths Lead to the City Zero

[1466](https://leetcode.com/problems/reorder-routes-to-make-all-paths-lead-to-the-city-zero/) · **Proved** · [C# solution](../../examples/algorithms/ReorderRoutes/Solution.cs) · [C# proof](../../examples/algorithms/ReorderRoutes/Proof.cs) · [F# solution](../../examples/algorithms/ReorderRoutes/Solution.fs) · [F# proof](../../examples/algorithms/ReorderRoutes/Proof.fs) · [Tests](../../examples/algorithms/ReorderRoutes/Program.cs)

[`CountOutwardEdges`](../topics/prefix-sets-and-grids.md#counting-edges-in-a-rooted-tree) checks the public result against the number of roads whose destination has the source as its parent. The proof covers trees of up to 50,000 cities, in any edge order, assuming ordinary collection behavior and successful allocation.

Both adjacency entries for a road store the same original source. Root the undirected tree at city zero. When a city is popped with its parent, each other neighbor lies in a different child subtree. Otherwise the edges back to the root would form a cycle. The root's parent sentinel cannot equal a city. Induction on depth now gives exactly one push per city, with its unique parent. Connectivity ensures no city is omitted.

`EdgeAccounting` checks the two scans of one road. The parent scan charges its forced cost and the return scan adds nothing. `ForcedDirection` checks that a charge of one means the source must switch to the child. Cutting the road separates the child subtree from zero, so every feasible solution needs that direction. Orienting all edges accordingly lets every city follow parent links to zero. The total is therefore achievable and necessary, with at most 49,999 charges.

### Evaluate Division

[399](https://leetcode.com/problems/evaluate-division/) · **Composed** · [C# solution](../../examples/algorithms/EvaluateDivision/Solution.cs) · [C# proof](../../examples/algorithms/EvaluateDivision/Proof.cs) · [F# solution](../../examples/algorithms/EvaluateDivision/Solution.fs) · [F# proof](../../examples/algorithms/EvaluateDivision/Proof.fs) · [Tests](../../examples/algorithms/EvaluateDivision/Program.cs)

`MissingBeforeIdentity` checks the order of the two initial decisions. Each equation installs both endpoints, with the numerator and denominator exchanged for the reverse direction. Start a known distinct query with ratio 1 at its source. If a queue entry represents source divided by *u*, extending it by *u* divided by *v* gives source divided by *v*. The intermediate variable cancels. Consistent equations give the same mathematical answer along every path.

`FirstPath` checks that the visited set accepts exactly new endpoints and preserves all other memberships. Each accepted endpoint either answers the query or enters the queue. With at most 40 names, the queue terminates. If the destination were reachable after exhaustion, the first unseen vertex on a path would have been found while scanning its predecessor. This proves the −1 case as well.

**Rounding the path product.** Interpret each positive binary64 input as its exact stored value. For value *v* at most 20, shifting by 52 minus its base-two exponent gives an exact integer in [2⁵², 2⁵³). Use that integer over the corresponding power of two. The shift is between 48 and 1,126, including subnormals. Products use `BigInteger`, so no reciprocal or intermediate product rounds. A simple path uses at most 20 edges. Both integer bit lengths are at most 22,521, inside the exponent bounds of `BinaryRounding`.

The difference of the bit lengths gives the floor exponent of the quotient or one more. Comparing the integers after aligning them corrects that one-bit ambiguity. `BinaryRounding` checks the spacing exponent and tie rule. Divide in units of that spacing, with 2⁻¹⁰⁷⁴ the smallest unit. Twice the remainder compared with the divisor distinguishes below, at and above half a unit. At equality choose the even integer. The rounded significand is at most 2⁵³, so its conversion to double is exact. Scaling by the unit produces the nearest binary64 result, including zero or positive infinity at the range limits. This argument relies on the .NET integer and floating-point operations. Independently rounded, inconsistent cycles only have a guarantee for the path chosen. The tests include equal tiny ratios whose reciprocals would overflow before cancellation.

## Grid searches

### Nearest Exit from Entrance in Maze

[1926](https://leetcode.com/problems/nearest-exit-from-entrance-in-maze/) · **Proved** · [C# solution](../../examples/algorithms/NearestExit/Solution.cs) · [C# proof](../../examples/algorithms/NearestExit/Proof.cs) · [F# solution](../../examples/algorithms/NearestExit/Solution.fs) · [F# proof](../../examples/algorithms/NearestExit/Proof.fs) · [Tests](../../examples/algorithms/NearestExit/Program.cs)

[`MinimumDistance`](../topics/prefix-sets-and-grids.md#shortest-distances-on-a-grid) checks the public method on every nonempty rectangular maze up to 100 by 100 with an open entrance. It compares the result with the least positive distance to a boundary position, using −1 if none qualifies.

Start at the open entrance with distance zero. For each removed cell try exactly the four cells obtained by adding or subtracting one from one coordinate. The row check precedes indexing. `OpenOnce` checks the column bounds, wall test, and the mark update at an arbitrary position. Each row owns a separate mark array. Only a new open cell is enqueued, and each entry has a concrete path by extending its parent's path.

At a pop of distance *d*, the remaining FIFO entries have distance *d* or *d* + 1 in that order. `ShortestLayer` checks that appending *d* + 1 preserves the order and beats or ties any other still-pending predecessor. A shorter route would have reached a predecessor in an earlier layer. Induction from the entrance shows the recorded distances are shortest. A simple path has at most 9,999 moves.

`BoundaryAfterMove` excludes the entrance and recognizes each other border cell. The first accepted pop is consequently a nearest exit. If the queue empties, a first unseen cell on any open path would have been discovered by its predecessor, so no reachable exit remains.

### Rotting Oranges

[994](https://leetcode.com/problems/rotting-oranges/) · **Proved** · [C# solution](../../examples/algorithms/RottingOranges/Solution.cs) · [C# proof](../../examples/algorithms/RottingOranges/Proof.cs) · [F# solution](../../examples/algorithms/RottingOranges/Solution.fs) · [F# proof](../../examples/algorithms/RottingOranges/Proof.fs) · [Tests](../../examples/algorithms/RottingOranges/Program.cs)

[`MaximumDistance`](../topics/prefix-sets-and-grids.md#shortest-distances-on-a-grid) checks the public return value on nonempty rectangular grids up to 10 by 10. The rows must be distinct arrays so that changing a cell changes only that position. The reference takes its snapshot before the solution changes the grid. It returns −1 for any unreachable fresh cell and zero for an empty set of fresh cells.

The initial scan counts each fresh cell and enqueues every rotten cell once at time zero. A wave can cross exactly one horizontal or vertical edge per minute. Each pop tries those four neighbors after bounds checks. `InfectOnce` checks the fresh-to-rotten transition, preservation of other positions and rejection of a second attempt. Immediate marking prevents two simultaneous sources from scheduling the same fruit.

The queue initially has only time zero. With head time *t*, every later entry has time *t* or *t* + 1. `EarliestMinute` checks the new tail at *t* + 1. No pending parent could offer an earlier time, and any parent from an earlier minute already tried this neighbor. Induction on the waves gives the earliest infection time for each reached cell. At most 100 cells enter the queue.

`RemainingFruit` checks conservation of the initial count and the final decision. Successful times never decrease, so assigning the last one keeps their maximum, initially zero. At exhaustion every path from an initial source through fresh cells has been explored. Otherwise the first unreached cell on that path would have been infected by its predecessor. A positive remaining count means completion is impossible. With none left, the maximum time is both necessary and sufficient.

## Selection and priority queues

### Kth Largest Element in an Array

[215](https://leetcode.com/problems/kth-largest-element-in-an-array/) · **Proved** · [C# solution](../../examples/algorithms/KthLargest/Solution.cs) · [C# proof](../../examples/algorithms/KthLargest/Proof.cs) · [F# solution](../../examples/algorithms/KthLargest/Solution.fs) · [F# proof](../../examples/algorithms/KthLargest/Proof.fs) · [Tests](../../examples/algorithms/KthLargest/Program.cs)

For `[5, 5, 1]` and rank 2, two entries reach 5 but none reaches 6. Count entries strictly above `mid - 1`. A threshold with at least k hits is feasible, as is every lower threshold. Maintain a feasible low and an infeasible high until adjacent. This takes at most 15 passes over the allowed value range and leaves the input unchanged.

**Checked by `ThresholdRank`** — Suppose the result is `v`. Fewer than k entries exceed `v`, but at least k exceed `v - 1`. This also forces `v` to occur in the input. The prover checks the count loop against the number of matching positions. It checks both bounds after either update and proves that the distance between them decreases.

### Smallest Number in Infinite Set

[2336](https://leetcode.com/problems/smallest-number-in-infinite-set/) · **Proved** · [C# solution](../../examples/algorithms/SmallestInfiniteSet/Solution.cs) · [C# proof](../../examples/algorithms/SmallestInfiniteSet/Proof.cs) · [F# solution](../../examples/algorithms/SmallestInfiniteSet/Solution.fs) · [F# proof](../../examples/algorithms/SmallestInfiniteSet/Proof.fs) · [Tests](../../examples/algorithms/SmallestInfiniteSet/Program.cs)

Start with every positive number present. Popping twice, restoring 1 twice and popping again yields 1, 2, 1. A Boolean slot records absence, so repeated restorations cannot create extra copies.

`InitiallyPresent` checks all 1,001 slots. `FirstPresent` checks the returned rank, every earlier position and the effect on any chosen slot. `RestoreOne` checks the public add operation on an arbitrary represented set. Each pop removes one number and each restoration can only increase availability. Before any of the 1,000 permitted calls, at least one of the first 1,001 numbers remains. All legal restorations also fit that range, so no operation can observe the omitted infinite tail.

### Maximum Subsequence Score

[2542](https://leetcode.com/problems/maximum-subsequence-score/) · **Composed** · [C# solution](../../examples/algorithms/MaxScore/Solution.cs) · [C# proof](../../examples/algorithms/MaxScore/Proof.cs) · [F# solution](../../examples/algorithms/MaxScore/Solution.fs) · [F# proof](../../examples/algorithms/MaxScore/Proof.fs) · [Tests](../../examples/algorithms/MaxScore/Program.cs)

`PrefixScores` verifies the actual `Sweep` loop in both languages for every input order. For each prefix with at least *k* entries, multiply the sum of its *k* largest first values by its last second value. The returned result bounds every such product and equals one of them. The check includes queue operations, the running sum and overflow safety.

The remaining argument connects that result to the original selection problem. The public method sorts paired copies together, then reverses both arrays. This preserves every pair and gives descending order of the second value. Until the heap fills, it contains every first value seen. Thereafter, enqueue the new value with itself as priority and dequeue one minimum. `OptimalEviction` compares that removal with an arbitrary alternative. `TopPartition` checks that old discards cannot outrank a retained old value or a retained newcomer, and that the removed minimum is no larger than the surviving old values. If the newcomer survives, it is at least the old minimum. Ties can use either copy. Thus each full heap contains the largest *k* first values of its prefix, and its running sum is exact.

`ThresholdRecord` checks that scoring keeps the greater of the previous best and the new product, including products up to 10¹⁵. At threshold *t* the heap's actual minimum second value is at least *t*. Nonnegative first values make the recorded product no greater than that feasible selection's score. Conversely, consider the last index of an optimal selection in sweep order. Its second value is the selection's minimum, even within a tie. The heap is full and its sum is at least that selection's sum. Since the threshold is nonnegative, this product is at least the optimum. Together the bounds force equality.

### Total Cost to Hire K Workers

[2462](https://leetcode.com/problems/total-cost-to-hire-k-workers/) · **Composed** · [C# solution](../../examples/algorithms/TotalCost/Solution.cs) · [C# proof](../../examples/algorithms/TotalCost/Proof.cs) · [F# solution](../../examples/algorithms/TotalCost/Solution.fs) · [F# proof](../../examples/algorithms/TotalCost/Proof.fs) · [Tests](../../examples/algorithms/TotalCost/Program.cs)

At every round the remaining workers in original order consist of the left heap's indices, the unseen interval and the right heap's indices. `DisjointWindows` checks the transfer of an arbitrary index when filling either side, including an empty interval. The two initial fills therefore admit each worker at most once. While any unseen worker remains, both windows are full. Once the interval empties the two heaps together contain every remaining worker, exactly the union required when candidate windows meet or overlap.

Each priority is the pair (cost, original index). The default tuple comparison is lexicographic, and the priority queue exposes a minimum. Removing workers preserves the relative order of original indices. `EarlierWorker` checks cross-window ties. `GlobalMinimum` compares the selected head with an arbitrary candidate from either side. With just one nonempty side its head wins directly. At least one side is nonempty before each requested hire.

The chosen heap loses one worker. Filling that same side restores its window if unseen workers remain and otherwise leaves every remaining worker eligible. This proves the partition for the next round. Adding the selected cost once per round gives the specified total, at most 10¹⁰.

## Binary search

### Guess Number Higher or Lower

[374](https://leetcode.com/problems/guess-number-higher-or-lower/) · **Proved** · [C# solution](../../examples/algorithms/GuessNumber/Solution.cs) · [C# proof](../../examples/algorithms/GuessNumber/Proof.cs) · [F# solution](../../examples/algorithms/GuessNumber/Solution.fs) · [F# proof](../../examples/algorithms/GuessNumber/Proof.fs) · [Tests](../../examples/algorithms/GuessNumber/Program.cs)

For a hidden 6 in 1 through 10, a guess of 5 rules out 1 through 5. A guess of 8 then keeps 6 through 8. The midpoint uses the distance between the bounds so their sum cannot overflow. The local `Pick` and `guess` members simulate the judge. The verifier checks that the hidden number stays between the two bounds and their distance decreases on every iteration. On LeetCode, inherit the provided game class and use its feedback method.

**Checked by `FindsHiddenNumber`** — Every legal hidden number is found, even when the upper bound is Int32.MaxValue.

### Successful Pairs of Spells and Potions

[2300](https://leetcode.com/problems/successful-pairs-of-spells-and-potions/) · **Proved** · [C# solution](../../examples/algorithms/SuccessfulPairs/Solution.cs) · [C# proof](../../examples/algorithms/SuccessfulPairs/Proof.cs) · [F# solution](../../examples/algorithms/SuccessfulPairs/Solution.fs) · [F# proof](../../examples/algorithms/SuccessfulPairs/Proof.fs) · [Tests](../../examples/algorithms/SuccessfulPairs/Program.cs)

Take spell 3, potions [2, 4, 1, 2] and target 6. In the sorted array [1, 2, 2, 4] the two original twos occupy positions 1 and 2. The last three positions qualify. Counting distinct values would miss a pair.

`EveryPair` calls the public method on the original arrays. Each length is between 1 and 100,000 and the target is between 1 and 10,000,000,000. Pick any spell index j and potion index k. Only the observed spell needs the problem's bound of 1 to 100,000. The proof allows every signed 32-bit potion value.

Before the call, the spec records [the sorted position](../reference/arrays-and-spans.md#tracking-an-occurrence-through-sorting) of potion k and computes whether its product reaches the target. After the call it checks the result length and the count at j. The original pair must qualify exactly when its position belongs to the last `count` slots. Each occurrence has its own slot, so this proves the count even when all or none qualify.

The verifier checks the copy, the output loop and the [binary search boundary](../topics/loops.md#checking-a-binary-search-boundary) using the framework sorting contract. It considers both distinct and shared input arrays. `SharedInputs` checks a small example with the same array [2, 1] in both roles and target 2. Returning [1, 2] would lose the spell order. `SuffixBoundary` and `IncreasingProducts` check the search and arithmetic separately.

### Find Peak Element

[162](https://leetcode.com/problems/find-peak-element/) · **Proved** · [C# solution](../../examples/algorithms/FindPeak/Solution.cs) · [C# proof](../../examples/algorithms/FindPeak/Proof.cs) · [F# solution](../../examples/algorithms/FindPeak/Solution.fs) · [F# proof](../../examples/algorithms/FindPeak/Proof.fs) · [Tests](../../examples/algorithms/FindPeak/Program.cs)

A rising edge guarantees a peak on the right, possibly at the last index. A falling edge gives the symmetric guarantee on the left. Adjacent values differ, so a flat edge never occurs. The tests try every pattern of rises and falls on fourteen positions.

**Checked by `StrictPeak`** — Compare only real neighbors. A singleton is a peak even at the minimum representable integer.

### Koko Eating Bananas

[875](https://leetcode.com/problems/koko-eating-bananas/) · **Proved** · [C# solution](../../examples/algorithms/EatingSpeed/Solution.cs) · [C# proof](../../examples/algorithms/EatingSpeed/Proof.cs) · [F# solution](../../examples/algorithms/EatingSpeed/Solution.fs) · [F# proof](../../examples/algorithms/EatingSpeed/Proof.fs) · [Tests](../../examples/algorithms/EatingSpeed/Program.cs)

A pile of 7 at speed 3 takes three hours. Reserve the first banana, divide the remaining 6 by 3, then add one hour. Even an exact multiple works because reserving that banana removes the extra hour. A long accumulator handles the slowest speed across 10,000 large piles.

`WholeHours` checks rounding for one pile. `DeadlineBoundary` covers totals up to ten trillion hours and includes equality. `FirstFeasibleRate` compares the public result with an arbitrary legal rate. A proof-only array records the cumulative hours at that rate, starting at zero. It exists for every input because each of at most 10,000 piles costs at most a billion hours.

For each prefix of piles, a faster midpoint takes at most the reference time and a slower one takes at least that time. The outer search keeps every feasible candidate at or above the lower bound and every infeasible candidate below the upper bound. A loop in the spec checks that at a billion bananas per hour the first `j` piles take exactly `j` hours. The deadline allows at least that many hours for all the piles. This proves feasibility at the upper endpoint as well. When the bounds meet, the returned speed is at most a candidate exactly when the candidate meets the deadline. See [how the two sums are compared](../topics/loops.md#searching-with-a-running-total).

## Backtracking

### Letter Combinations of a Phone Number

[17](https://leetcode.com/problems/letter-combinations-of-a-phone-number/) · **Exhaustive** · [C# solution](../../examples/algorithms/LetterCombinations/Solution.cs) · [C# proof](../../examples/algorithms/LetterCombinations/Proof.cs) · [F# solution](../../examples/algorithms/LetterCombinations/Solution.fs) · [F# proof](../../examples/algorithms/LetterCombinations/Proof.fs) · [Tests](../../examples/algorithms/LetterCombinations/Program.cs)

`KeyWidth` checks each loop bound. `KeyMapping` checks the character at every legal choice against each key's first printed letter. At depth *i* the first *i* slots specify a prefix. Each child extends it by a distinct permitted letter, and later calls write only later slots. Consequently every valid spelling follows one unique path. The leaf constructs a string that copies all slots before any subsequent writes. Empty input skips the traversal.

The shared runtime harness builds the Cartesian product from an independent literal keypad and compares the entire ordered output for each input. Recursively appending every digit from 2 through 9 covers all lengths through four, including the empty input. It requires 4,681 inputs and 475,254 spellings, the sum of 26 to powers one through four. Both implementations run against this oracle.

### Combination Sum III

[216](https://leetcode.com/problems/combination-sum-iii/) · **Exhaustive** · [C# solution](../../examples/algorithms/CombinationSum/Solution.cs) · [C# proof](../../examples/algorithms/CombinationSum/Proof.cs) · [F# solution](../../examples/algorithms/CombinationSum/Solution.fs) · [F# proof](../../examples/algorithms/CombinationSum/Proof.fs) · [Tests](../../examples/algorithms/CombinationSum/Program.cs)

At a call the chosen prefix is strictly increasing, the unused suffix starts at `first`, and the two budgets are the remaining length and sum. `SafePruning` checks the stop condition. For any feasible next digit, `FeasibleChoice` checks that every loop index through that digit passes the guard. Choosing the digit reduces both budgets and requires a strictly larger successor. Induction on the remaining length therefore covers every feasible subset once, in increasing order. Only leaves with both budgets zero are emitted. `IndependentRow` checks that the returned snapshot keeps each original position even after an arbitrary slot is overwritten.

The shared runtime harness crosses lengths 2 through 9 with targets 1 through 60. It enumerates all 512 masks over nine digits for each input, removes each returned row from the reference set exactly once, and requires that set to end empty. It also requires 480 inputs and 502 expected rows, all subsets except the empty set and nine singletons.

## One-dimensional dynamic programming

### Reading a reference table

In the next three examples the specification supplies a reference table. The implementation receives only its ordinary inputs.
The spec describes its starting values and how each later value follows from earlier ones.
The verifier compares the compiled loop with the table. For example, changing
`a + b + c` to `a + c` in Tribonacci breaks the correspondence between the registers
and the table.

Why is it safe to assume the table follows the recurrence? For a fixed input, the starting
values and the rule determine every entry. The bounds also have to admit that sequence.
For Tribonacci, the runtime test constructs all 38 entries in wider arithmetic. For the
staircase, even paying for every stair fits the bound. For tilings, taking the remainder
keeps each entry below the modulus.

### N-th Tribonacci Number

[1137](https://leetcode.com/problems/n-th-tribonacci-number/) · **Proved** · [C# solution](../../examples/algorithms/Tribonacci/Solution.cs) · [C# proof](../../examples/algorithms/Tribonacci/Proof.cs) · [F# solution](../../examples/algorithms/Tribonacci/Solution.fs) · [F# proof](../../examples/algorithms/Tribonacci/Proof.fs) · [Tests](../../examples/algorithms/Tribonacci/Program.cs)

The sequence begins 0, 1, 1, 2, 4, 7. At step 5 the registers contain 1, 2, 4. The spec builds all 38 entries from the three seeds using 64-bit sums and compares the result at an arbitrary legal index. The tests independently build every entry through 37 and check the last value is 2,082,876,103.

**Checked by `ThreeTerms`** — The three starting values and the recurrence uniquely determine every legal answer.

### Min Cost Climbing Stairs

[746](https://leetcode.com/problems/min-cost-climbing-stairs/) · **Proved** · [C# solution](../../examples/algorithms/ClimbingCost/Solution.cs) · [C# proof](../../examples/algorithms/ClimbingCost/Proof.cs) · [F# solution](../../examples/algorithms/ClimbingCost/Solution.fs) · [F# proof](../../examples/algorithms/ClimbingCost/Proof.fs) · [Tests](../../examples/algorithms/ClimbingCost/Program.cs)

For [10, 15, 20], start at index 1 and jump to the top for 15. Each path ends with a one-step or two-step jump, so taking the cheaper predecessor gives an attainable optimum. A path pays at most 1,000 charges of at most 999. The proof compares the two registers with all landings in a table satisfying that rule.

**Checked by `LastJump`** — The optimum at each landing is the cheaper of its two possible last jumps.

### Domino and Tromino Tiling

[790](https://leetcode.com/problems/domino-and-tromino-tiling/) · **Proved** · [C# solution](../../examples/algorithms/Tilings/Solution.cs) · [C# proof](../../examples/algorithms/Tilings/Proof.cs) · [F# solution](../../examples/algorithms/Tilings/Solution.fs) · [F# proof](../../examples/algorithms/Tilings/Proof.fs) · [Tests](../../examples/algorithms/Tilings/Program.cs)

Let F count full boards and G count boards missing one specified corner. Inspecting the last tiles gives F(n) = F(n−1) + F(n−2) + 2G(n−1) and G(n) = G(n−1) + F(n−2). Subtracting consecutive full-board equations gives F(n) = 2F(n−1) + F(n−3). The test uses both states for every legal width. The proof uses the shorter recurrence modulo 1,000,000,007.

`TilingFrontier` derives the shorter recurrence from tile placements. At the boundary between columns, either neither cell of the next column is occupied, just the top, just the bottom, or both. Use bits 1 and 2 for these cells and bits 4 and 8 for the following column. For each incoming mask, cover the first vacant cell with one of three domino placements or four L shapes. If another cell remains, only the second horizontal domino can fit. Always choosing the first vacancy avoids counting the same tiles in two orders.

For each of the four masks, the number of ways to finish after three more columns equals twice the number after two more columns, plus one if the incoming mask was empty. Sum this identity over all partial tilings at the boundary three columns from the end. The extra one counts precisely the complete tilings of that shorter board. The identity holds modulo 1,000,000,007 as well. The specification requires widths one and two from an empty mask. `BoardRecurrence` checks the rolling implementation against that sequence for widths 1 through 1,000.

## Multidimensional dynamic programming

### Unique Paths

[62](https://leetcode.com/problems/unique-paths/) · **Proved** · [C# solution](../../examples/algorithms/UniquePaths/Solution.cs) · [C# proof](../../examples/algorithms/UniquePaths/Proof.cs) · [F# solution](../../examples/algorithms/UniquePaths/Solution.fs) · [F# proof](../../examples/algorithms/UniquePaths/Proof.fs) · [Tests](../../examples/algorithms/UniquePaths/Program.cs)

On a 3 by 3 board, the rows evolve from [1, 1, 1] to [1, 2, 3] to [1, 3, 6]. Before writing column j, the entry to the left is current and the entry at j still belongs to the row above. The tests count choices of down moves with arbitrary-precision arithmetic for every legal pair of dimensions.

`GridPaths` checks the public method for dimensions 1 through 100. The reference table has ones along both edges. Every other entry is the sum from above and from the left, checked in 64-bit arithmetic. Each row starts 128 entries after the preceding row, so the low seven bits select a column. Padding between rows has no constraints.

The table exists for every permitted answer. Any route to an intermediate cell extends to a distinct route to the destination by a fixed suffix, so no intermediate count exceeds the final count. The [rolling row walkthrough](../topics/loops.md#reusing-one-row-in-nested-loops) shows how the verifier connects the buffer to two consecutive rows of the specification.

### Longest Common Subsequence

[1143](https://leetcode.com/problems/longest-common-subsequence/) · **Proved** · [C# solution](../../examples/algorithms/LongestSubsequence/Solution.cs) · [C# proof](../../examples/algorithms/LongestSubsequence/Proof.cs) · [F# solution](../../examples/algorithms/LongestSubsequence/Solution.fs) · [F# proof](../../examples/algorithms/LongestSubsequence/Proof.fs) · [Tests](../../examples/algorithms/LongestSubsequence/Program.cs)

For `abcde` and `ace`, the matching final e extends a common subsequence of the shorter prefixes. With unequal final characters at least one must be dropped. Save the old diagonal before updating the row. A separate recursive search checks every pair of binary strings through length five.

`BestSubsequence` checks the choice at a cell. `LongestSubsequenceTable` compares the public method with a table over every pair of prefixes through length 1,000, including empty prefixes. Both edges start at zero. Each cell is bounded by the shorter prefix length, so the reference bound of 1,000 covers every input.

Before each update the overwritten columns agree with the new row, the untouched columns agree with the previous row and the saved diagonal is the previous value one column to the left. The specification requires that the final result is the entry for both complete strings.

### Best Time to Buy and Sell Stock with Transaction Fee

[714](https://leetcode.com/problems/best-time-to-buy-and-sell-stock-with-transaction-fee/) · **Proved** · [C# solution](../../examples/algorithms/StockFee/Solution.cs) · [C# proof](../../examples/algorithms/StockFee/Proof.cs) · [F# solution](../../examples/algorithms/StockFee/Solution.fs) · [F# proof](../../examples/algorithms/StockFee/Proof.fs) · [Tests](../../examples/algorithms/StockFee/Program.cs)

After day zero, holding no share is worth zero and holding one is worth the negative purchase price. Each later state either persists or comes from the other state via one trade. A sale pays the fee once. At most 25,000 completed sales at 50,000 per sale bound both balances from above. Tests enumerate all buy, sell and skip choices on eight-day histories over three prices.

**Checked by `CashChoice` and `TradingHistory`** — Each balance matches the optimum over legal choices for its holding state. The final result uses the cash state.

### Edit Distance

[72](https://leetcode.com/problems/edit-distance/) · **Proved** · [C# solution](../../examples/algorithms/EditDistance/Solution.cs) · [C# proof](../../examples/algorithms/EditDistance/Proof.cs) · [F# solution](../../examples/algorithms/EditDistance/Solution.fs) · [F# proof](../../examples/algorithms/EditDistance/Proof.fs) · [Tests](../../examples/algorithms/EditDistance/Program.cs)

Changing `cat` to `cut` costs one replacement. The diagonal represents a match or replacement, the cell to the left an insertion and the cell above a deletion. The first row and column charge one operation per character. Tests compare all short binary strings against a direct recursive search.

`CheapestEdit` checks the local minimum. `EditDistanceTable` checks the complete method against a table of prefix distances. An empty prefix costs the length of the other prefix. Each distance fits within 500 because substitutions followed by insertions or deletions cost at most the longer length.

The verifier checks the saved diagonal against the previous row and tracks which cells have already changed. After the last update the returned cell equals the distance between the full strings.

## Bit manipulation

### Counting Bits

[338](https://leetcode.com/problems/counting-bits/) · **Proved** · [C# solution](../../examples/algorithms/CountingBits/Solution.cs) · [C# proof](../../examples/algorithms/CountingBits/Proof.cs) · [F# solution](../../examples/algorithms/CountingBits/Solution.fs) · [F# proof](../../examples/algorithms/CountingBits/Proof.fs) · [Tests](../../examples/algorithms/CountingBits/Program.cs)

For 13, binary 1101, the answer is the count for 6 plus one. Division by two always points to a smaller completed entry. The proof relates shifts and masks to integer quotient and remainder. A runtime check compares all entries through 100,000 with `BitOperations.PopCount`.

**Checked by `EveryBitCount`** — The zero entry and the quotient and remainder rule uniquely determine the population count of every entry.

### Single Number

[136](https://leetcode.com/problems/single-number/) · **Proved** · [C# solution](../../examples/algorithms/SingleNumber/Solution.cs) · [C# proof](../../examples/algorithms/SingleNumber/Proof.cs) · [F# solution](../../examples/algorithms/SingleNumber/Solution.fs) · [F# proof](../../examples/algorithms/SingleNumber/Proof.fs) · [Tests](../../examples/algorithms/SingleNumber/Program.cs)

The proof packs all 32 parities into one integer per prefix. The first mask is zero. Each new mask keeps the bits set in exactly one of the previous mask and the next number. This determines a unique table for every input, including negative numbers. Each bit, including bit 31, toggles whenever it appears. Two occurrences cancel even when far apart, so only the unpaired number contributes to the final parity. The specification requires that stronger per-bit rule for arbitrary arrays without assuming a particular arrangement of the pairs.

**Checked by `OddMultiplicityBit`** — Each bit of the returned integer equals the parity of that input bit. On the promised inputs this identifies the unique value.

### Minimum Flips to Make a OR b Equal to c

[1318](https://leetcode.com/problems/minimum-flips-to-make-a-or-b-equal-to-c/) · **Proved** · [C# solution](../../examples/algorithms/MinimumFlips/Solution.cs) · [C# proof](../../examples/algorithms/MinimumFlips/Proof.cs) · [F# solution](../../examples/algorithms/MinimumFlips/Solution.fs) · [F# proof](../../examples/algorithms/MinimumFlips/Proof.fs) · [Tests](../../examples/algorithms/MinimumFlips/Program.cs)

For input bits 1 and 1 with target 0, both ones must clear. Counting mismatching columns alone misses one flip. A second mask counts these double repairs. The proof constructs an attainable minimum for a single column, then compares the running total with the two masks for all thirty possible columns.

**Checked by `CheapestRepair` and `AllColumns`** — The per-column minimum is attainable and the total agrees with the mismatch count plus the second flips.

## Prefix search

### Search Suggestions System

[1268](https://leetcode.com/problems/search-suggestions-system/) · **Composed** · [C# solution](../../examples/algorithms/SearchSuggestions/Solution.cs) · [C# proof](../../examples/algorithms/SearchSuggestions/Proof.cs) · [F# solution](../../examples/algorithms/SearchSuggestions/Solution.fs) · [F# proof](../../examples/algorithms/SearchSuggestions/Proof.fs) · [Tests](../../examples/algorithms/SearchSuggestions/Program.cs)

After the ordinal sort the full half-open interval matches the empty prefix. Inside the interval for the previous prefix, compare the next characters, assigning an ended product a value below any letter. This sequence is nondecreasing because the earlier characters are identical. `ExtendPrefix` checks that the single-character comparison decides membership in the extended prefix, including products that just ended.

`TrimRange` checks that removing either mismatching endpoint decreases the width without removing a match. Both loops guard against an empty interval. If any interval remains, the two endpoints now match. `FirstThree` checks that every intervening character also matches by order, and that the exclusive slice end includes exactly the available first three positions. A discarded product cannot match any longer prefix. The copied slice thus answers this prefix, and the entire surviving interval, including matches beyond the first three, is available for the next character.

## Intervals

Both specs use one array of endpoint pairs. The public methods sort
the rows and copy each column into its own array. A single scan then
counts selected intervals and covering points together. The two
problems differ in what happens when endpoints touch.

### Non-overlapping Intervals

[435](https://leetcode.com/problems/non-overlapping-intervals/) · **Proved** · [C# solution](../../examples/algorithms/EraseOverlap/Solution.cs) · [C# proof](../../examples/algorithms/EraseOverlap/Proof.cs) · [F# solution](../../examples/algorithms/EraseOverlap/Solution.fs) · [F# proof](../../examples/algorithms/EraseOverlap/Proof.fs) · [Tests](../../examples/algorithms/EraseOverlap/Program.cs)

After choosing [1, 2], the interval [2, 3] still fits. Replacing a chosen interval by a compatible one that finishes earlier leaves every later choice available. Tests enumerate all subsets on short inputs, including duplicates.

`FewestRemovals` calls the public method on 1 to 100,000 unsorted rows with `start < end`. Subtracting the result from the original length gives the number kept. The [packing and cover proof](../reference/arrays-and-spans.md#interval-packing-and-covering) interprets each row as (start, end]. At a shared endpoint only the earlier interval contains the point, so both can be kept.

The verifier checks the sort key and both column projections. It uses the framework guarantee that sorting permutes whole rows, including duplicates. For each prefix the scan has selected as many disjoint intervals as it has points covering the prefix. Any disjoint selection needs a different point for each member. The scan therefore keeps the maximum possible number. `EarlierFinish` also checks the local exchange rule.

### Minimum Number of Arrows to Burst Balloons

[452](https://leetcode.com/problems/minimum-number-of-arrows-to-burst-balloons/) · **Proved** · [C# solution](../../examples/algorithms/MinimumArrows/Solution.cs) · [C# proof](../../examples/algorithms/MinimumArrows/Proof.cs) · [F# solution](../../examples/algorithms/MinimumArrows/Solution.fs) · [F# proof](../../examples/algorithms/MinimumArrows/Proof.fs) · [Tests](../../examples/algorithms/MinimumArrows/Program.cs)

The closed intervals [1, 2] and [2, 3] share a shot at 2. Move a shot hitting the earliest ending balloon to that endpoint. Any balloon it already hit starts no later than the old position and ends no earlier than the chosen endpoint. Tests try all subsets of right endpoints.

`MinimumShots` calls the public method on 1 to 100,000 unsorted rows with `start < end`. The [same certificate](../reference/arrays-and-spans.md#interval-packing-and-covering) now uses closed intervals. A balloon that starts exactly at the previous shot is already hit.

The verifier checks that sorting uses the right endpoint and both projected columns follow that same order. It relies on the framework sort preserving every row. A new shot adds a balloon disjoint from all previously selected balloons. Every balloon contains a shot, and no shot can hit two of the selected balloons. The reported count is therefore minimal. `RightmostShot` also checks the local exchange rule.

## Monotonic stacks

### Daily Temperatures

[739](https://leetcode.com/problems/daily-temperatures/) · **Proved** · [C# solution](../../examples/algorithms/DailyTemperatures/Solution.cs) · [C# proof](../../examples/algorithms/DailyTemperatures/Proof.cs) · [F# solution](../../examples/algorithms/DailyTemperatures/Solution.fs) · [F# proof](../../examples/algorithms/DailyTemperatures/Proof.fs) · [Tests](../../examples/algorithms/DailyTemperatures/Program.cs)

For [70, 69, 69, 72], a jump from either 69 lands on 72. If today is at least as warm as a later day, every position its jump bypasses is also too cold for today. The invariant follows one arbitrary challenger through the entire backwards scan. A zero answer must rule out every later day.

The solution receives only the temperature array. The spec picks an arbitrary day `k`. For example, when day 0 jumps from day 1 to day 3, choosing `k = 2` asks whether the skipped day could have been warmer. The verifier checks this for every jump, including a jump to the end when the later day has no warmer successor.

**Checked by `FirstWarmer`** — The output length matches the input. Each positive wait reaches a warmer day without passing an earlier warmer one. Each zero excludes all warmer successors.

### Online Stock Span

[901](https://leetcode.com/problems/online-stock-span/) · **Proved** · [C# solution](../../examples/algorithms/StockSpan/Solution.cs) · [C# proof](../../examples/algorithms/StockSpan/Proof.cs) · [F# solution](../../examples/algorithms/StockSpan/Solution.fs) · [F# proof](../../examples/algorithms/StockSpan/Proof.fs) · [Tests](../../examples/algorithms/StockSpan/Program.cs)

After prices [100, 80, 60, 70, 60, 75], the span for 75 is four. The search jumps over the block ending at 70 because every price in it is at most 70. The constructor creates distinct storage for 10,000 calls. Each update preserves an arbitrary earlier entry and records the exact new span. This establishes the same block property for the next call.

**Checked by `EmptySpans` and `LongestSuffix`** — The initial history is empty. The update preserves old entries and returns the longest qualifying suffix, including ties.
