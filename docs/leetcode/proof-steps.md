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

- **Inputs** — 1–100,000 characters. Each star must have a surviving character to its left. The proof treats every non-star as a letter.
- **Checked** — The result has the expected length and every surviving character occupies its expected position.
- **Model** — A prefix balance starts at zero and rises for letters or falls for stars. Nonnegative balances encode legal pops.
- **Limit** — An unmatched star violates the input condition. The proof says nothing about error handling.
- **Mutation** — No case in [check-steps.py](../../examples/algorithms/check-steps.py).

Read `ab*c` from left to right. The stack depths are 0, 1, 2, 1, 2. Both `b` and `c` occupy slot 1, but only `c` survives. Returning to depth 1 after reading `b` identifies exactly when that letter was erased.

`SurvivingPrefix` accepts a proof-only table of prefix balances. Its initial zero and unit steps determine it uniquely. Nonnegative balances express the problem's guarantee that each pop is legal. For each slot below the final height, take the last upward step from that slot. It exists because the depth starts at zero and moves by one. The prover checks the final length and the character at every such surviving position. Only the [spec](../../examples/algorithms/RemoveStars/Proof.fs) receives the table and the observed index. See [how the loop keeps a surviving entry](../topics/loops.md#tracking-a-surviving-entry).

### Asteroid Collision

[735](https://leetcode.com/problems/asteroid-collision/) · **Proved** · [C# solution](../../examples/algorithms/AsteroidCollision/Solution.cs) · [C# proof](../../examples/algorithms/AsteroidCollision/Proof.cs) · [F# solution](../../examples/algorithms/AsteroidCollision/Solution.fs) · [F# proof](../../examples/algorithms/AsteroidCollision/Proof.fs) · [Tests](../../examples/algorithms/AsteroidCollision/Program.cs)

- **Inputs** — Up to 10,000 nonzero integers in −1,000…1,000. Empty and singleton inputs are also covered.
- **Checked** — The result has the same length and entries as the survivors after all arrivals.
- **Model** — Separate reference rows record the surviving prefix and the boundary of each destroyed suffix.
- **Limit** — The walkthrough explains why disjoint collisions commute. The proof compares against one reduction order.
- **Mutation** — Reverse the sign test for an incoming asteroid. [Automated](../../examples/algorithms/check-steps.py) in `ExposedPair`.

In `[8, 2, -5]`, the incoming asteroid destroys 2 and then meets 8. Why is it safe to settle the prefix first? Two possible collisions cannot share an asteroid. The shared asteroid would have to move in both directions. Disjoint collisions commute, and each collision shortens the list. Inducting on length therefore gives the same final survivors for every order of reductions.

`CollisionOutcome` checks the magnitude comparison. `ExposedPair` checks when the top disappears, when the incoming asteroid survives and when its predecessor must fight next. The predecessor can have either sign.

Start with an empty, settled stack. Only the new last pair can violate that property. On a loss or tie the newcomer is gone, leaving either the old stack or its prefix. On a win, the loop removes just the top and retests the same newcomer against the shorter stack. With zero or one old entry, a pop leaves no predecessor to check. At a safe boundary the single append preserves order. Thus each iteration ends with the settled prefix, and every retry consumes an old entry. Both implementations copy the occupied slice.

`Survivors` specifies the row of survivors after each arrival. An incoming left mover removes the maximal suffix of smaller right movers. The boundary then decides whether to append, cancel a tie or keep the remaining row. Each row depends only on the previous one and the arrival. The spec compares the returned length and an arbitrary output position with the last row. The reference arrays are separate from the input and are never passed to the solution.

For each legal input, start row zero empty. Scan each previous row backwards until the first entry that can stay, then apply the boundary rule. This constructs a unique length and occupied prefix for every row. Row `i` has at most `i` entries, so the 16,384 slots between row starts fit even the longest input of 10,000. The verifier checks the [two loops](../topics/loops.md#checking-a-buffer-that-shrinks-before-a-write) against these rows. The argument that all collision orders agree is given above.

### Decode String

[394](https://leetcode.com/problems/decode-string/) · **Proved** · [C# solution](../../examples/algorithms/DecodeString/Solution.cs) · [C# proof](../../examples/algorithms/DecodeString/Proof.cs) · [F# solution](../../examples/algorithms/DecodeString/Solution.fs) · [F# proof](../../examples/algorithms/DecodeString/Proof.fs) · [Tests](../../examples/algorithms/DecodeString/Program.cs)

- **Inputs** — Valid encodings of 1–30 characters with counts 1–300 and output up to 100,000 characters.
- **Checked** — `EveryEncoding` checks the public scan and its transition for every legal character and frame.
- **Model** — A saved frame holds a parent and count. Closing it appends that many copies of the child.
- **Limit** — The input grammar guarantees balanced brackets, positive counts and complete decimal prefixes. Malformed input is outside the claim.
- **Mutation** — Return the original write offset after copying. [Automated](../../examples/algorithms/check-steps.py) in `AppendBlock`, `ExpandFrame`, `NestedBlocks` and `EveryEncoding`.

In `2[x3[ab]]`, the inner close produces `xababab` before the outer
close doubles it. Each unmatched opening bracket corresponds to a
stack entry containing the parent text and the pending repeat count.

Two checks call the public decoder directly.

- `DecimalBlock` writes each integer from 1 to 300 as decimal digits,
  attaches `[ab]` and compares the result with that many copies of `ab`.
  `DecimalPlace` checks the digit update separately.
- `NestedBlocks` checks `2[x3[y]]2[z]` for arbitrary lowercase letters
  `x` and `y`. The expected result is two copies of `xyyy` followed by
  `zz`. The nested block tests restoration of the saved parent. The
  adjacent block tests reuse of the stack after it becomes empty.

`ExpandFrame` checks the complete closing operation on arbitrary parent
and child strings with a repeat count from 1 to 300 and combined output
length at most 100,000. It compares the string made from the buffer
with the parent followed by [repeated text](../reference/text-and-numbers.md#repeating-text).
`FrameCapacity` checks the length calculation and `AppendBlock` checks
one copy, including preservation of every position outside the write.

**Induction over the scan.** `Prove.FrameStep` reads the compiled public
method named in `EveryEncoding`. It checks the empty initial state, the
index and loop test, and the returned text. For each character it checks
that only an opening bracket saves the current pair and only a closing
bracket retrieves one. A balanced prefix has a saved pair at every close.
The stack depth cannot exceed the input length.

The verifier then executes the transition that the loop actually calls.
The spec compares both fields of the result with the rule for a literal,
a decimal digit, an opening bracket or a closing bracket. The active
frame starts empty at each opening. A close uses the complete child
and clears the pending count. Positive counts keep every intermediate
text within the final size bound. At the end of a valid input the stack
is empty and the active text is the decoded output.

## Queues

### Number of Recent Calls

[933](https://leetcode.com/problems/number-of-recent-calls/) · **Proved** · [C# solution](../../examples/algorithms/RecentCounter/Solution.cs) · [C# proof](../../examples/algorithms/RecentCounter/Proof.cs) · [F# solution](../../examples/algorithms/RecentCounter/Solution.fs) · [F# proof](../../examples/algorithms/RecentCounter/Proof.fs) · [Tests](../../examples/algorithms/RecentCounter/Program.cs)

- **Inputs** — Up to 10,000 strictly increasing timestamps from 1 to 1,000,000,000.
- **Checked** — Construction starts empty. A call appends its time, preserves earlier entries and counts the suffix starting at the first live call.
- **Model** — The stored prefix before the cursor has expired. Time order keeps the remaining suffix inside the inclusive 3,000 ms window.
- **Limit** — The call budget supplies an unused slot. Out-of-order calls can invalidate the cursor.
- **Mutation** — No case in [check-steps.py](../../examples/algorithms/check-steps.py).

With calls at 1, 100, 3001 and 3002 the answers are 1, 2, 3 and 3. At 3001 the first call is exactly 3,000 milliseconds old and still counts. The next call removes it.

`EmptyHistory` checks the initial cursors and capacity. `InclusiveWindow` checks a whole `Ping` with any previously expired prefix, any available append slot and any old position. Appending preserves the earlier timestamps. The first retained time is in range, every preceding time has expired and the returned count equals the suffix length. Increasing timestamps ensure all later entries qualify and an expired entry stays expired at the next call. The 10,000-call limit supplies the free slot.

### Dota2 Senate

[649](https://leetcode.com/problems/dota2-senate/) · **Proved** · [C# solution](../../examples/algorithms/Dota2Senate/Solution.cs) · [C# proof](../../examples/algorithms/Dota2Senate/Proof.cs) · [F# solution](../../examples/algorithms/Dota2Senate/Solution.fs) · [F# proof](../../examples/algorithms/Dota2Senate/Proof.fs) · [Tests](../../examples/algorithms/Dota2Senate/Program.cs)

- **Inputs** — 1–10,000 seats, each Radiant or Dire.
- **Checked** — The predicted party can force a win against every legal sequence of opposing bans.
- **Model** — A turn removes one opponent and moves the actor to the back. Queue tickets and a recursive game describe the same order.
- **Limit** — The winning strategy assumes each actor follows the game’s turn and ban rules.
- **Mutation** — Reverse which queue head acts first. [Automated](../../examples/algorithms/check-steps.py) in `LiveWindow`, `SmallSenate`, `OpeningBloc`, `TurnOrder`.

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

- **Inputs** — Any finite acyclic chain, including the empty chain and repeated values.
- **Checked** — All original nodes except the one at zero-based index ⌊n/2⌋ remain in order.
- **Model** — The reference takes two slices of the original node identities. For even lengths it omits the later middle.
- **Limit** — The comparison concerns the returned chain. It imposes no cleanup requirement on the detached node.
- **Mutation** — Cut the entire suffix after the predecessor. [C# example](#try-breaking-a-proof).

For five nodes, removing position 2 requires editing position 1. Give the fast pointer a lead of two nodes. The slow pointer advances once per complete pair in the remaining suffix. For every length of at least two, this is exactly one position before the later middle. A singleton has no predecessor and returns null. The tests compare original objects, including repeated values.

**Checked by `RemovesExactlyMiddle`** — Split the original snapshot at `n / 2`. Keep the prefix, skip the first node of the suffix, then join the two pieces. Comparing objects catches a solution that deletes the wrong copy of a repeated value.

### Odd Even Linked List

[328](https://leetcode.com/problems/odd-even-linked-list/) · **Proved** · [C# solution](../../examples/algorithms/OddEvenList/Solution.cs) · [C# proof](../../examples/algorithms/OddEvenList/Proof.cs) · [F# solution](../../examples/algorithms/OddEvenList/Solution.fs) · [F# proof](../../examples/algorithms/OddEvenList/Proof.fs) · [Tests](../../examples/algorithms/OddEvenList/Program.cs)

- **Inputs** — Any finite acyclic chain, including null. Values are unrestricted.
- **Checked** — Odd positions come first, then even positions. Both groups retain their original nodes and order.
- **Model** — The head has position one. A snapshot identifies each node independently of its value.
- **Limit** — The claim concerns links and identity. It does not compare payloads separately.
- **Mutation** — Drop the even chain after the last odd node. [C# example](#try-breaking-a-proof).

Label the nodes A through E. After the first two edits A points to C and B points to D. Keep B separately so the final odd node can reconnect to the start of the even list. The two partial lists grow in original order. The final join produces A, C, E, B, D.

**Checked by `StablePositions`** — Filter the snapshot twice. Zero-based indices 0, 2, 4 give the odd positions and 1, 3 give the even positions. Concatenating the filters fixes every link, including the join at E and the null tail at D.

### Maximum Twin Sum of a Linked List

[2130](https://leetcode.com/problems/maximum-twin-sum-of-a-linked-list/) · **Proved** · [C# solution](../../examples/algorithms/PairSum/Solution.cs) · [C# proof](../../examples/algorithms/PairSum/Proof.cs) · [F# solution](../../examples/algorithms/PairSum/Solution.fs) · [F# proof](../../examples/algorithms/PairSum/Proof.fs) · [Tests](../../examples/algorithms/PairSum/Program.cs)

- **Inputs** — Lists of 2–100,000 values in 1–100,000. The proof also accepts odd lengths.
- **Checked** — The result bounds every twin sum and at least one pair attains it.
- **Model** — The proof builds a chain from its values and pairs positions equally far from the ends.
- **Limit** — For an odd length the center is unpaired. The result claim does not require preserving the links.
- **Mutation** — Subtract the opposite value instead of adding it. [Automated](../../examples/algorithms/check-steps.py) in `TwinMaximum`.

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

- **Inputs** — Finite binary trees of depth at most 10,000, including null. This covers the 10,000-node limit.
- **Checked** — The result equals the longest root-to-leaf path in nodes, with zero for the empty tree.
- **Model** — The reference compares both child paths after accounting for the root.
- **Limit** — Recursive calls require sufficient stack even for a one-sided tree.
- **Mutation** — Measure the left subtree twice. [Automated](../../examples/algorithms/check-steps.py) in `DepthMatchesLongestPath`.

An empty tree contributes zero. A nonempty path visits the current node and continues into at most one child. By induction, one of those children supplies a path as long as its computed height. Adding one to the larger height therefore gives an attainable upper bound. A leaf has height one. The recursive code needs enough call stack for the tree height.

`LongestExtension` checks the arithmetic on two child heights. [`DepthMatchesLongestPath`](../topics/binary-trees.md#comparing-two-recursive-tree-queries) checks the public method, including which child each call visits. Its separate reference extends each path by one before comparing the two lengths. The spec allows every finite binary tree with at most 10,000 levels. This covers the problem's limit of 10,000 nodes.

For a root with only a right leaf, reading the left child twice returns one instead of two. The arithmetic check still passes. The public method check catches the mistake.

### Leaf-Similar Trees

[872](https://leetcode.com/problems/leaf-similar-trees/) · **Proved** · [C# solution](../../examples/algorithms/LeafSimilar/Solution.cs) · [C# proof](../../examples/algorithms/LeafSimilar/Proof.cs) · [F# solution](../../examples/algorithms/LeafSimilar/Solution.fs) · [F# proof](../../examples/algorithms/LeafSimilar/Proof.fs) · [Tests](../../examples/algorithms/LeafSimilar/Program.cs)

- **Inputs** — Two trees of 1–200 nodes each. Leaf values can be any signed integers.
- **Checked** — The decision compares the complete leaf sequences, including order, multiplicity and length.
- **Model** — A left-to-right traversal supplies the reference leaf values.
- **Limit** — Interior values and differences in tree shape do not affect the comparison.
- **Mutation** — Skip the left traversal or visit the right subtree twice. [Automated](../../examples/algorithms/check-steps.py) in `CompareTraversals`.

A single internal node inserted above a leaf can change the shape without changing the leaf sequence. Traverse left before right and emit a value only when neither child exists. Pushing right first on a stack achieves the same order. The comparison checks every position, including duplicates, and rejects a shorter matching prefix.

The traversal argument uses induction on the number of unvisited nodes. The stack represents the leaf sequences still to emit, from top to bottom. Popping a leaf emits its value once. Popping an internal node replaces its sequence with the left and right sequences in that order. The total number of unvisited nodes drops by one.

[`CompareTraversals`](../topics/binary-trees.md#comparing-traversal-values) checks the public method on two trees of 1 to 200 nodes each. They may share nodes. The verifier checks the size function, both traversals and the comparison loop. The proof assumes successful allocation and enough stack for recursion. `LeafOrder` also checks the comparison on arbitrary arrays of up to 200 elements.

### Count Good Nodes in Binary Tree

[1448](https://leetcode.com/problems/count-good-nodes-in-binary-tree/) · **Proved** · [C# solution](../../examples/algorithms/GoodNodes/Solution.cs) · [C# proof](../../examples/algorithms/GoodNodes/Proof.cs) · [F# solution](../../examples/algorithms/GoodNodes/Solution.fs) · [F# proof](../../examples/algorithms/GoodNodes/Proof.fs) · [Tests](../../examples/algorithms/GoodNodes/Program.cs)

- **Inputs** — A binary tree of 1–100,000 nodes with unrestricted signed values.
- **Checked** — The count includes exactly the nodes at least as large as every ancestor.
- **Model** — The reference tracks the path to each node. A tie with the path maximum qualifies.
- **Limit** — The comparison requires a unique root path and sufficient traversal storage.
- **Mutation** — Pass the old maximum to the left child. [Automated](../../examples/algorithms/check-steps.py) in `CountMatchesPaths`.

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

- **Inputs** — A binary tree with up to 1,000 nodes, including null. Values and target may be signed integers.
- **Checked** — The answer counts every nonempty downward path whose sum equals the target.
- **Model** — A 64-bit prefix sum and the earlier sums on the current branch distinguish different starts, even when sums repeat.
- **Limit** — Paths may start below the root but cannot cross from one branch to another.
- **Mutation** — Increment a prefix count when leaving a branch. [Automated](../../examples/algorithms/check-steps.py) in `CountPaths`.

A three-node chain of zeroes has six paths of sum zero. To keep equal sums at different depths distinct, count their occurrences. At entry to a node each dictionary lookup equals the number of matching prefixes strictly above the node, including the empty prefix seeded once at zero. An absent key and a stored zero have the same meaning.

`PathDifference` checks the subtraction that identifies a matching start. Look up the required prefix before adding this node, so the empty path is excluded. `BranchScope` checks the actual dictionary updates at an arbitrary key, including the key being updated. Entering adds one occurrence of the current prefix. Leaving removes it and restores every lookup.

[`CountPaths`](../topics/binary-trees.md#counting-matches-along-a-branch) compares the public method with a recursive specification that counts matching starts in an immutable sequence. The verifier checks the zero seed, the lookup, the arguments and dictionary at each child call, the sum of the three counts and the restored frequencies. The induction covers the empty tree and trees of up to 1,000 nodes, with arbitrary signed 32-bit keys and targets. It assumes successful allocation and enough space for recursion.

### Longest ZigZag Path in a Binary Tree

[1372](https://leetcode.com/problems/longest-zigzag-path-in-a-binary-tree/) · **Proved** · [C# solution](../../examples/algorithms/LongestZigZag/Solution.cs) · [C# proof](../../examples/algorithms/LongestZigZag/Proof.cs) · [F# solution](../../examples/algorithms/LongestZigZag/Solution.fs) · [F# proof](../../examples/algorithms/LongestZigZag/Proof.fs) · [Tests](../../examples/algorithms/LongestZigZag/Program.cs)

- **Inputs** — A binary tree of 1–50,000 nodes. Values do not affect the answer.
- **Checked** — The result is the maximum number of edges in a path that alternates child directions.
- **Model** — A path may start at any node and take either direction first.
- **Limit** — A single node contributes zero edges. The claim gives a length without selecting a path.
- **Mutation** — Use the left continuation for both directions. [Automated](../../examples/algorithms/check-steps.py) in `LongestAlternatingPath`.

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

- **Inputs** — Up to 100,000 nodes of the concrete tree type. Both distinct target objects occur in the tree. Values may repeat.
- **Checked** — The returned object is the lowest subtree root containing both targets, including a target that contains the other.
- **Model** — Postorder identifies the first qualifying subtree. The two membership flags refer to object identity.
- **Limit** — Missing targets, identical references and derived node types are excluded.
- **Mutation** — Give both targets the same membership bit. [Automated](../../examples/algorithms/check-steps.py) in `FirstContainingSubtree`.

[`FirstContainingSubtree`](../topics/binary-trees.md#finding-the-first-match-in-postorder) compares the returned node by identity with the first node in postorder whose subtree contains both targets. All common ancestors lie on one path. Descendants come first, so the first match is the lowest. A target can itself be that match.

`BothTargets` and `PostorderSplit` check the membership bits separately. The public proof checks the stack operations, child lookups, early exit and returned identity. It covers trees of up to 100,000 ordinary `TreeNode` instances with two distinct targets present. Values may repeat. The proof assumes successful allocation and ordinary framework collection behavior.

### Binary Tree Right Side View

[199](https://leetcode.com/problems/binary-tree-right-side-view/) · **Proved** · [C# solution](../../examples/algorithms/RightSideView/Solution.cs) · [C# proof](../../examples/algorithms/RightSideView/Proof.cs) · [F# solution](../../examples/algorithms/RightSideView/Solution.fs) · [F# proof](../../examples/algorithms/RightSideView/Proof.fs) · [Tests](../../examples/algorithms/RightSideView/Program.cs)

- **Inputs** — A binary tree of at most 100 nodes, possibly empty, with arbitrary signed values.
- **Checked** — The output contains the last value on every level in top-to-bottom order.
- **Model** — The reference groups nodes by depth and orders each level from left to right.
- **Limit** — The output compares values only. Equal-valued nodes cannot be distinguished by the result.
- **Mutation** — Enqueue the right child first. [Automated](../../examples/algorithms/check-steps.py) in `LastAtEachDepth`.

[`LastAtEachDepth`](../topics/binary-trees.md#reading-a-tree-by-level) compares the complete public result with the last value in each row of `TreeLevels`. The proof covers empty trees and all trees of up to 100 nodes, including repeated values.

At the start of a level the FIFO queue lists precisely its nodes in left-to-right order. This holds initially for a singleton root. A null root never enters the queue and yields an empty list.

Freeze the width. After *i* removals the queue contains the remaining parents followed by the children of the first *i* parents. `LevelBoundary` checks that a pop shifts every surviving position by one, preserves which segment it belongs to, and leaves only children exactly at the visible position. Enqueuing each nonnull left child before its right sibling preserves the order within a family. FIFO preserves the order between families. Thus the next iteration begins with precisely the next level. `RightmostPosition` checks that the last parent qualifies and none to its left can qualify. The sole appended value per level gives the view. Each node enters and leaves once.

### Maximum Level Sum of a Binary Tree

[1161](https://leetcode.com/problems/maximum-level-sum-of-a-binary-tree/) · **Proved** · [C# solution](../../examples/algorithms/MaxLevelSum/Solution.cs) · [C# proof](../../examples/algorithms/MaxLevelSum/Proof.cs) · [F# solution](../../examples/algorithms/MaxLevelSum/Solution.fs) · [F# proof](../../examples/algorithms/MaxLevelSum/Proof.fs) · [Tests](../../examples/algorithms/MaxLevelSum/Program.cs)

- **Inputs** — 1–10,000 nodes with values in −100,000…100,000.
- **Checked** — The answer is the smallest one-based level number attaining the maximum level sum.
- **Model** — The reference groups values by depth. The node and magnitude bounds keep each sum within a signed integer.
- **Limit** — An empty tree has no winning level and is excluded.
- **Mutation** — Replace the winner on a tie. [Automated](../../examples/algorithms/check-steps.py) in `FirstHighestTotal`.

[`FirstHighestTotal`](../topics/binary-trees.md#reading-a-tree-by-level) checks the public method against the first index of the largest row sum plus one. It covers nonempty trees of up to 10,000 nodes with each value between −100,000 and 100,000 inclusive.

The queue starts with the root. Each inner loop takes exactly the width measured before any children were added. Its first *i* pops remove the first *i* parents of that level. Appended children wait behind all remaining parents, and every child has one parent. At the frozen width the queue is therefore exactly the next level. A finite tree eventually exhausts this queue.

`LevelTotal` checks that each addition agrees with wide arithmetic and preserves the bound of 100,000 times the number of nodes processed. The zero initial sum and 10,000-node limit keep every real total above the initial sentinel, even if every value is negative. The counter increments before the first comparison, so the root is level one. `WinnerIndex` checks initialization and the one-based replacement rule. `EarliestPeak` compares a replacement against an arbitrary earlier contender. Strict improvement replaces the winner, while equality keeps the smaller index. Induction over completed levels yields the earliest maximum.

### Search in a Binary Search Tree

[700](https://leetcode.com/problems/search-in-a-binary-search-tree/) · **Proved** · [C# solution](../../examples/algorithms/SearchBST/Solution.cs) · [C# proof](../../examples/algorithms/SearchBST/Proof.cs) · [F# solution](../../examples/algorithms/SearchBST/Solution.fs) · [F# proof](../../examples/algorithms/SearchBST/Proof.fs) · [Tests](../../examples/algorithms/SearchBST/Program.cs)

- **Inputs** — Any finite binary search tree with strictly increasing in-order keys, including null. Keys may be any signed integers.
- **Checked** — A miss means the key was absent. A hit returns the node bearing the requested key.
- **Model** — The key snapshot establishes membership. Read-only descent through original children and unique keys identify the node.
- **Limit** — Duplicate keys or shared children invalidate the tree model.
- **Mutation** — Return the original root on every hit. [C# regression](../../tests/csharp/TreeLookups.cs).

A search for 4 below a root of 7 can discard the entire right subtree. The prover checks that every continuing branch enters a strict child and preserves membership of the requested key. That descent terminates on a finite tree.

`FindsOriginalNode` snapshots the keys before the call. A null answer requires absence. A hit requires presence and the requested key on the returned object. Strict ordering gives uniqueness, and the traversal cannot allocate a replacement or change the tree. In the regression test, returning the original root on a hit fails on a root of −1 with a right child of 0.

## Graphs

### Keys and Rooms

[841](https://leetcode.com/problems/keys-and-rooms/) · **Proved** · [C# solution](../../examples/algorithms/KeysAndRooms/Solution.cs) · [C# proof](../../examples/algorithms/KeysAndRooms/Proof.cs) · [F# solution](../../examples/algorithms/KeysAndRooms/Solution.fs) · [F# proof](../../examples/algorithms/KeysAndRooms/Proof.fs) · [Tests](../../examples/algorithms/KeysAndRooms/Program.cs)

- **Inputs** — 1–1,000 rooms with stable key lists and valid zero-based destinations. Duplicate keys are allowed.
- **Checked** — The answer is true exactly when all rooms are reachable from room zero.
- **Model** — The reference follows directed edges. The starting room counts as reached without a key.
- **Limit** — Lists must keep their sizes and contents during the traversal.
- **Mutation** — Invert the test for discovering a room. [Automated](../../examples/algorithms/check-steps.py) in `ReachAll`.

[`ReachAll`](../topics/prefix-sets-and-grids.md#searching-a-graph) compares the public method with whether the set reachable from room zero has as many members as there are rooms. The proof covers stable adjacency lists of 1 to 1,000 rooms with valid keys. It allows cycles, duplicate keys and keys to the current room.

Start with room zero marked and pending, and all other rooms locked. When a room is popped, count it as processed while inspecting its keys. `FirstKey` checks that a discovery changes just the selected mark and succeeds once. `WorkPartition` checks that the remaining count decreases exactly when a room is newly scheduled. Thus processed, pending and locked rooms still partition the building. Each push has a path from zero, obtained by extending the path to the key holder.

Every room is pushed at most once, so the finite stack eventually empties. If a reachable room were still locked, take the first locked room on a path from zero. Its predecessor was marked, hence processed, and its key would have unlocked that room. This contradiction proves completeness. At exhaustion `left == 0` therefore means every room is reachable.

### Number of Provinces

[547](https://leetcode.com/problems/number-of-provinces/) · **Proved** · [C# solution](../../examples/algorithms/Provinces/Solution.cs) · [C# proof](../../examples/algorithms/Provinces/Proof.cs) · [F# solution](../../examples/algorithms/Provinces/Solution.fs) · [F# proof](../../examples/algorithms/Provinces/Proof.fs) · [Tests](../../examples/algorithms/Provinces/Program.cs)

- **Inputs** — A symmetric binary square matrix of side 1–200. The proof also allows zeroes on the diagonal.
- **Checked** — The result equals the number of connected components, including isolated cities.
- **Model** — The reference interprets a one as an undirected edge. Each vertex belongs to its own reachable set.
- **Limit** — An asymmetric matrix would require a different connectivity definition.
- **Mutation** — Follow zero entries instead of ones. [Automated](../../examples/algorithms/check-steps.py) in `CountComponents`.

[`CountComponents`](../topics/prefix-sets-and-grids.md#searching-a-graph) checks the public result against the number of connected components of a symmetric binary adjacency matrix. It covers 1 to 200 cities, with either value on the diagonal.

Start a flood only at an unmarked city. The seed is marked before it is pushed. Every pop scans its complete matrix row. `FrontierEdge` checks the old and new marks and `FloodClosure` checks that every neighbor is included without crossing components. New cities are marked before insertion. Even a self-loop cannot schedule a duplicate. The stack empties after at most one pop per city.

On a path from the seed, a first unmarked vertex would have a marked predecessor whose row had already been scanned. Hence the flood covers its whole component. Symmetry makes these components disjoint. Before the outer scan reaches city *i*, exactly those components whose least city is smaller than *i* have been flooded. `ComponentMinimum` checks the resulting count update. Each component contributes once, at its minimum city.

### Reorder Routes to Make All Paths Lead to the City Zero

[1466](https://leetcode.com/problems/reorder-routes-to-make-all-paths-lead-to-the-city-zero/) · **Proved** · [C# solution](../../examples/algorithms/ReorderRoutes/Solution.cs) · [C# proof](../../examples/algorithms/ReorderRoutes/Proof.cs) · [F# solution](../../examples/algorithms/ReorderRoutes/Solution.fs) · [F# proof](../../examples/algorithms/ReorderRoutes/Proof.fs) · [Tests](../../examples/algorithms/ReorderRoutes/Program.cs)

- **Inputs** — 1–50,000 cities with one directed road per edge of a connected undirected tree rooted at zero.
- **Checked** — The result counts exactly the roads pointing away from zero, the minimum number to reverse.
- **Model** — Every non-root city has one parent. Removing a road separates its entire subtree from zero.
- **Limit** — Cycles or alternative routes can make a reversal unnecessary and fall outside the tree assumption.
- **Mutation** — Charge a second reversal when scanning the parent. [Automated](../../examples/algorithms/check-steps.py) in `CountOutwardEdges`.

[`CountOutwardEdges`](../topics/prefix-sets-and-grids.md#counting-edges-in-a-rooted-tree) checks the public result against the number of roads whose destination has the source as its parent. The proof covers trees of up to 50,000 cities, in any edge order, assuming ordinary collection behavior and successful allocation.

Both adjacency entries for a road store the same original source. Root the undirected tree at city zero. When a city is popped with its parent, each other neighbor lies in a different child subtree. Otherwise the edges back to the root would form a cycle. The root's parent sentinel cannot equal a city. Induction on depth now gives exactly one push per city, with its unique parent. Connectivity ensures no city is omitted.

`EdgeAccounting` checks the two scans of one road. The parent scan charges its forced cost and the return scan adds nothing. `ForcedDirection` checks that a charge of one means the source must switch to the child. Cutting the road separates the child subtree from zero, so every feasible solution needs that direction. Orienting all edges accordingly lets every city follow parent links to zero. The total is therefore achievable and necessary, with at most 49,999 charges.

### Evaluate Division

[399](https://leetcode.com/problems/evaluate-division/) · **Proved** · [C# solution](../../examples/algorithms/EvaluateDivision/Solution.cs) · [C# proof](../../examples/algorithms/EvaluateDivision/Proof.cs) · [F# solution](../../examples/algorithms/EvaluateDivision/Solution.fs) · [F# proof](../../examples/algorithms/EvaluateDivision/Proof.fs) · [Tests](../../examples/algorithms/EvaluateDivision/Program.cs)

- **Inputs** — 1–20 equations with consistent stored binary64 weights in (0, 20] and 1–20 queries. The problem uses names of 1–5 lowercase letters or digits. Any non-null strings work.
- **Checked** — `AllRatios` compares the full result array with `Prove.RelativeWeights`, including disconnected endpoints, missing self-queries and final rounding.
- **Model** — Ordinary, stable lists of pairs and one weight per equation. Each stored value denotes its exact binary fraction. Products along every path between the same endpoints must agree.
- **Limit** — Independently rounded inputs can violate consistency. The guarantee assumes the modeled .NET collection, `BigInteger` and binary64 operations and sufficient memory.
- **Mutation** — Round every halfway case upward. [Automated](../../examples/algorithms/check-steps.py) in `BinaryRounding`.

The separate `--traversals` tests change three parts of the public calculation
while leaving the rounding helper alone. Dropping a significand bit changes
the next representable value above 1. Misaligning the numerator changes 1/3.
Increasing the final exponent doubles 1. Each test runs the faulty method
in both languages and checks that `AllRatios` rejects the changed arithmetic
at both widths. The runtime result supplies the counterexample. The verifier
reports an unsupported calculation.

**Reachability.** The solution makes one pass per equation for each query.
With *E* equations and *Q* queries this costs O(*Q E*²) visits to edges
and O(*E*) labels. The input limits give at most 8,000 edge visits.
The table starts empty. An edge incident on the source introduces its
identity label. A first discovery extends a known path by multiplying
its numerator and denominator by the edge factors, swapping the factors
in the reverse direction. The verifier executes the compiled edge update
for every equality and membership pattern of the source and endpoints.
It checks that each write has the correct factors and that both directions
propagate reachability. No other vertex can lose its label.

After pass *k*, every endpoint within *k* edges of a known source has a
label. A shortest path uses at most the number of equations. A missing
source never acquires a label, even for a self-query. `MissingBeforeIdentity`
checks the distinction between a missing answer (−1), a known identity (1)
and a ratio to convert. The verifier also checks the output length,
query indices, argument order and final lookup.

**Rounding the path product.** Interpret each positive binary64 input as its exact stored value. For value *v* at most 20, shifting by 52 minus its base-two exponent gives an exact integer in [2⁵², 2⁵³). Use that integer over the corresponding power of two. The shift is between 48 and 1,126, including subnormals. Products use `BigInteger`, so no reciprocal or intermediate product rounds. A simple path uses at most 20 edges. Both integer bit lengths are at most 22,521, inside the exponent bounds of `BinaryRounding`.

The checker keeps the exact powers of two on the compiled arithmetic operands. It checks every possible input exponent and every possible bit-length difference, both alignment outcomes, all three comparisons with halfway and both quotient parities.

The difference of the bit lengths gives the floor exponent of the quotient or one more. Comparing the integers after aligning them corrects that one-bit ambiguity. `BinaryRounding` checks the spacing exponent and tie rule. Divide in units of that spacing, with 2⁻¹⁰⁷⁴ the smallest unit. Twice the remainder compared with the divisor distinguishes below, at and above half a unit. At equality choose the even integer. The rounded significand is at most 2⁵³, so its conversion to double is exact. Scaling by the unit produces the nearest binary64 result, including zero or positive infinity at the range limits. This argument relies on the .NET integer and floating-point operations. An inconsistent cycle lies outside the proof domain and can make the answer depend on the first path found. The tests include equal tiny ratios whose reciprocals would overflow before cancellation.

## Grid searches

### Nearest Exit from Entrance in Maze

[1926](https://leetcode.com/problems/nearest-exit-from-entrance-in-maze/) · **Proved** · [C# solution](../../examples/algorithms/NearestExit/Solution.cs) · [C# proof](../../examples/algorithms/NearestExit/Proof.cs) · [F# solution](../../examples/algorithms/NearestExit/Solution.fs) · [F# proof](../../examples/algorithms/NearestExit/Proof.fs) · [Tests](../../examples/algorithms/NearestExit/Program.cs)

- **Inputs** — A rectangular maze with 1–100 rows and 1–100 columns with an open entrance. Only dots are traversable.
- **Checked** — The return value is the shortest distance to another open boundary cell, or −1 if none is reachable.
- **Model** — Each horizontal or vertical move costs one. The distance reference excludes the entrance even on the boundary.
- **Limit** — Diagonal moves and walls with a traversal cost are outside the model.
- **Mutation** — Visit the left neighbor twice and omit the right. [Automated](../../examples/algorithms/check-steps.py) in `MinimumDistance`.

[`MinimumDistance`](../topics/prefix-sets-and-grids.md#shortest-distances-on-a-grid) checks the public method on every nonempty rectangular maze up to 100 by 100 with an open entrance. It compares the result with the least positive distance to a boundary position, using −1 if none qualifies.

Start at the open entrance with distance zero. For each removed cell try exactly the four cells obtained by adding or subtracting one from one coordinate. The row check precedes indexing. `OpenOnce` checks the column bounds, wall test, and the mark update at an arbitrary position. Each row owns a separate mark array. Only a new open cell is enqueued, and each entry has a concrete path by extending its parent's path.

At a pop of distance *d*, the remaining FIFO entries have distance *d* or *d* + 1 in that order. `ShortestLayer` checks that appending *d* + 1 preserves the order and beats or ties any other still-pending predecessor. A shorter route would have reached a predecessor in an earlier layer. Induction from the entrance shows the recorded distances are shortest. A simple path has at most 9,999 moves.

`BoundaryAfterMove` excludes the entrance and recognizes each other border cell. The first accepted pop is consequently a nearest exit. If the queue empties, a first unseen cell on any open path would have been discovered by its predecessor, so no reachable exit remains.

### Rotting Oranges

[994](https://leetcode.com/problems/rotting-oranges/) · **Proved** · [C# solution](../../examples/algorithms/RottingOranges/Solution.cs) · [C# proof](../../examples/algorithms/RottingOranges/Proof.cs) · [F# solution](../../examples/algorithms/RottingOranges/Solution.fs) · [F# proof](../../examples/algorithms/RottingOranges/Proof.fs) · [Tests](../../examples/algorithms/RottingOranges/Program.cs)

- **Inputs** — A rectangular grid with 1–10 rows and 1–10 columns. Empty, fresh and rotten cells use 0, 1 and 2. Rows must be distinct arrays.
- **Checked** — The result is the last infection time, zero with no fresh fruit, or −1 for any unreachable fresh cell.
- **Model** — The reference starts at every rotten cell simultaneously. Each minute crosses one shared side.
- **Limit** — The in-place updates require independent rows. Two indices referring to the same row violate that assumption.
- **Mutation** — Advance two minutes per layer. [Automated](../../examples/algorithms/check-steps.py) in `MaximumDistance`.

[`MaximumDistance`](../topics/prefix-sets-and-grids.md#shortest-distances-on-a-grid) checks the public return value on nonempty rectangular grids up to 10 by 10. The rows must be distinct arrays so that changing a cell changes only that position. The reference takes its snapshot before the solution changes the grid. It returns −1 for any unreachable fresh cell and zero for an empty set of fresh cells.

The initial scan counts each fresh cell and enqueues every rotten cell once at time zero. A wave can cross exactly one horizontal or vertical edge per minute. Each pop tries those four neighbors after bounds checks. `InfectOnce` checks the fresh-to-rotten transition, preservation of other positions and rejection of a second attempt. Immediate marking prevents two simultaneous sources from scheduling the same fruit.

The queue initially has only time zero. With head time *t*, every later entry has time *t* or *t* + 1. `EarliestMinute` checks the new tail at *t* + 1. No pending parent could offer an earlier time, and any parent from an earlier minute already tried this neighbor. Induction on the waves gives the earliest infection time for each reached cell. At most 100 cells enter the queue.

`RemainingFruit` checks conservation of the initial count and the final decision. Successful times never decrease, so assigning the last one keeps their maximum, initially zero. At exhaustion every path from an initial source through fresh cells has been explored. Otherwise the first unreached cell on that path would have been infected by its predecessor. A positive remaining count means completion is impossible. With none left, the maximum time is both necessary and sufficient.

## Selection and priority queues

### Kth Largest Element in an Array

[215](https://leetcode.com/problems/kth-largest-element-in-an-array/) · **Proved** · [C# solution](../../examples/algorithms/KthLargest/Solution.cs) · [C# proof](../../examples/algorithms/KthLargest/Proof.cs) · [F# solution](../../examples/algorithms/KthLargest/Solution.fs) · [F# proof](../../examples/algorithms/KthLargest/Proof.fs) · [Tests](../../examples/algorithms/KthLargest/Program.cs)

- **Inputs** — 1–100,000 entries in −10,000…10,000 and a rank k from one through the length.
- **Checked** — Fewer than k entries exceed the answer and at least k reach it.
- **Model** — Counting positions gives duplicate values separate ranks.
- **Limit** — The claim concerns the value at that rank. It does not select a particular occurrence.
- **Mutation** — No case in [check-steps.py](../../examples/algorithms/check-steps.py).

For `[5, 5, 1]` and rank 2, two entries reach 5 but none reaches 6. Count entries strictly above `mid - 1`. A threshold with at least k hits is feasible, as is every lower threshold. Maintain a feasible low and an infeasible high until adjacent. This takes at most 15 passes over the allowed value range and leaves the input unchanged.

**Checked by `ThresholdRank`** — Suppose the result is `v`. Fewer than k entries exceed `v`, but at least k exceed `v - 1`. This also forces `v` to occur in the input. The prover checks the count loop against the number of matching positions. It checks both bounds after either update and proves that the distance between them decreases.

### Smallest Number in Infinite Set

[2336](https://leetcode.com/problems/smallest-number-in-infinite-set/) · **Proved** · [C# solution](../../examples/algorithms/SmallestInfiniteSet/Solution.cs) · [C# proof](../../examples/algorithms/SmallestInfiniteSet/Proof.cs) · [F# solution](../../examples/algorithms/SmallestInfiniteSet/Solution.fs) · [F# proof](../../examples/algorithms/SmallestInfiniteSet/Proof.fs) · [Tests](../../examples/algorithms/SmallestInfiniteSet/Program.cs)

- **Inputs** — At most 1,000 operations on a fresh set. Restored numbers range from 1 through 1,000.
- **Checked** — Initially all represented values are present. A pop removes only the least available value and a restore affects only its argument.
- **Model** — The proof tracks the first 1,001 positive integers. The call limit guarantees an available slot before every pop.
- **Limit** — The finite representation does not justify unlimited pops.
- **Mutation** — No case in [check-steps.py](../../examples/algorithms/check-steps.py).

Start with every positive number present. Popping twice, restoring 1 twice and popping again yields 1, 2, 1. A Boolean slot records absence, so repeated restorations cannot create extra copies.

`InitiallyPresent` checks all 1,001 slots. `FirstPresent` checks the returned rank, every earlier position and the effect on any chosen slot. `RestoreOne` checks the public add operation on an arbitrary represented set. Each pop removes one number and each restoration can only increase availability. Before any of the 1,000 permitted calls, at least one of the first 1,001 numbers remains. All legal restorations also fit that range, so no operation can observe the omitted infinite tail.

### Maximum Subsequence Score

[2542](https://leetcode.com/problems/maximum-subsequence-score/) · **Proved** · [C# solution](../../examples/algorithms/MaxScore/Solution.cs) · [C# proof](../../examples/algorithms/MaxScore/Proof.cs) · [F# solution](../../examples/algorithms/MaxScore/Solution.fs) · [F# proof](../../examples/algorithms/MaxScore/Proof.fs) · [Tests](../../examples/algorithms/MaxScore/Program.cs)

- **Inputs** — Two arrays of the same length 1–100,000, values 0–100,000, and a selection size k from one through that length.
- **Checked** — The result maximizes the sum from the first array times the minimum from the second over the same k distinct indices.
- **Model** — The proof trusts paired sorting, reversal, copying and priority order. Tied keys keep their paired values.
- **Limit** — Nonnegative sums and thresholds are essential to the comparison with every selection.
- **Mutation** — Add the threshold instead of multiplying by it. [Automated](../../examples/algorithms/check-steps.py) in `ThresholdRecord`, `PrefixScores`, `BestSelection`.

`BestSelection` calls the public method and compares its result with
`Prove.MaxOverSubsets` on the original arrays. The same *k* distinct
indices supply the sum of the first values and the minimum of the second
values. Both arrays have the same length from 1 to 100,000, every value
is between 0 and 100,000 inclusive, and *k* ranges from 1 to the length.

The proof uses the framework contracts for copying, paired sorting and
reversal. Each pair stays together, even for tied keys or aliased inputs.
In descending order of the second value, the last member of any selection
determines its minimum. At that position the heap holds the *k* largest
first values seen so far. Their sum is at least the chosen sum. Multiplying
by the nonnegative minimum shows that the scan covers every selection.

Conversely, take a prefix where the scan attained its best product.
The *k* largest first values in that prefix give a feasible selection.
Its minimum second value is at least the prefix threshold. Since the sum
is nonnegative, that selection scores at least the reported product.
Together the bounds prove equality. `PrefixScores` also checks the sweep
independently for any input order, including the running sum and overflow.

### Total Cost to Hire K Workers

[2462](https://leetcode.com/problems/total-cost-to-hire-k-workers/) · **Proved** · [C# solution](../../examples/algorithms/TotalCost/Solution.cs) · [C# proof](../../examples/algorithms/TotalCost/Proof.cs) · [F# solution](../../examples/algorithms/TotalCost/Solution.fs) · [F# proof](../../examples/algorithms/TotalCost/Proof.fs) · [Tests](../../examples/algorithms/TotalCost/Program.cs)

- **Inputs** — 1–100,000 costs in 1–100,000. The hire count and candidate width each range from one through the length.
- **Checked** — The total matches repeated selection of the cheapest eligible worker, breaking ties by earlier position.
- **Model** — Priority queues order by cost then original index. Overlapping windows count each worker once.
- **Limit** — Equal totals can hide different hiring orders. The separate queue checks examine the choice of worker.
- **Mutation** — Skip the last unseen worker when the cursors meet. [Automated](../../examples/algorithms/check-steps.py) in `DisjointWindows`, `HiringCost`.

`HiringCost` calls the public method for every legal hire count and
window size. The array has 1 to 100,000 entries and each cost is between
1 and 100,000 inclusive. The proof compares the total with
[repeated minimum selection](../reference/collections.md#repeated-minimum-selection)
on the original array. A worker is eligible if fewer than `candidates`
workers remain before or after that worker. The earlier position wins a tie.

The initial queues cover the first and last groups without duplicating
workers where they overlap. At each round the remaining workers in
original order consist of the left group, the unseen interval and the
right group. Removing an entry preserves the relative order of survivors.
The framework priority queue orders each group by cost and original
index. The proof checks that the selected worker beats both heads.

The loop removes exactly that worker, leaves the other entries intact
and adds the worker's cost once. If the unseen interval is nonempty,
the winning side gains exactly its nearest unseen worker. Otherwise
all remaining workers are already eligible. The number of rounds left
decreases by one. The final sum fits in `long` even at 10¹⁰.

`FirstHire` checks the first price independently against all eligible
costs. `WindowWinner` checks the actual removal and refill with an
arbitrary competing index, including cases where one queue is empty.

## Binary search

### Guess Number Higher or Lower

[374](https://leetcode.com/problems/guess-number-higher-or-lower/) · **Proved** · [C# solution](../../examples/algorithms/GuessNumber/Solution.cs) · [C# proof](../../examples/algorithms/GuessNumber/Proof.cs) · [F# solution](../../examples/algorithms/GuessNumber/Solution.fs) · [F# proof](../../examples/algorithms/GuessNumber/Proof.fs) · [Tests](../../examples/algorithms/GuessNumber/Program.cs)

- **Inputs** — Any hidden integer from one through the upper bound, which can reach 2,147,483,647.
- **Checked** — The search returns the hidden integer for every legal pair of bounds and pick.
- **Model** — A local judge compares each guess with the same fixed pick.
- **Limit** — The external judge must use the same feedback convention and keep its pick fixed.
- **Mutation** — No case in [check-steps.py](../../examples/algorithms/check-steps.py).

For a hidden 6 in 1 through 10, a guess of 5 rules out 1 through 5. A guess of 8 then keeps 6 through 8. The midpoint uses the distance between the bounds so their sum cannot overflow. The local `Pick` and `guess` members simulate the judge. The verifier checks that the hidden number stays between the two bounds and their distance decreases on every iteration. On LeetCode, inherit the provided game class and use its feedback method.

**Checked by `FindsHiddenNumber`** — Every legal hidden number is found, even when the upper bound is Int32.MaxValue.

### Successful Pairs of Spells and Potions

[2300](https://leetcode.com/problems/successful-pairs-of-spells-and-potions/) · **Proved** · [C# solution](../../examples/algorithms/SuccessfulPairs/Solution.cs) · [C# proof](../../examples/algorithms/SuccessfulPairs/Proof.cs) · [F# solution](../../examples/algorithms/SuccessfulPairs/Solution.fs) · [F# proof](../../examples/algorithms/SuccessfulPairs/Proof.fs) · [Tests](../../examples/algorithms/SuccessfulPairs/Program.cs)

- **Inputs** — Each array has 1–100,000 entries. The observed spell is 1–100,000 and the target is 1–10¹⁰. Even negative potions are allowed.
- **Checked** — Every output slot counts qualifying potion occurrences for that spell, including ties at the target.
- **Model** — The sort model tracks the rank of each occurrence. Products use 64-bit arithmetic. The arrays may coincide.
- **Limit** — A positive spell is needed for qualifying potions to occupy a sorted suffix.
- **Mutation** — Exclude products exactly equal to the target. [Automated](../../examples/algorithms/check-steps.py) in `SharedInputs`.

Take spell 3, potions [2, 4, 1, 2] and target 6. In the sorted array [1, 2, 2, 4] the two original twos occupy positions 1 and 2. The last three positions qualify. Counting distinct values would miss a pair.

`EveryPair` calls the public method on the original arrays. Each length is between 1 and 100,000 and the target is between 1 and 10,000,000,000. Pick any spell index j and potion index k. Only the observed spell needs the problem's bound of 1 to 100,000. The proof allows every signed 32-bit potion value.

Before the call, the spec records [the sorted position](../reference/arrays-and-spans.md#tracking-an-occurrence-through-sorting) of potion k and computes whether its product reaches the target. After the call it checks the result length and the count at j. The original pair must qualify exactly when its position belongs to the last `count` slots. Each occurrence has its own slot, so this proves the count even when all or none qualify.

The verifier checks the copy, the output loop and the [binary search boundary](../topics/loops.md#checking-a-binary-search-boundary) using the framework sorting contract. It considers both distinct and shared input arrays. `SharedInputs` checks a small example with the same array [2, 1] in both roles and target 2. Returning [1, 2] would lose the spell order. `SuffixBoundary` and `IncreasingProducts` check the search and arithmetic separately.

### Find Peak Element

[162](https://leetcode.com/problems/find-peak-element/) · **Proved** · [C# solution](../../examples/algorithms/FindPeak/Solution.cs) · [C# proof](../../examples/algorithms/FindPeak/Proof.cs) · [F# solution](../../examples/algorithms/FindPeak/Solution.fs) · [F# proof](../../examples/algorithms/FindPeak/Proof.fs) · [Tests](../../examples/algorithms/FindPeak/Program.cs)

- **Inputs** — 1–1,000 signed integers with unequal adjacent values.
- **Checked** — The returned index is in range and strictly higher than every existing neighbor.
- **Model** — Only real neighbors enter the comparison. A singleton qualifies even at the smallest integer.
- **Limit** — Any strict peak is valid. The proof does not demand the global maximum.
- **Mutation** — No case in [check-steps.py](../../examples/algorithms/check-steps.py).

A rising edge guarantees a peak on the right, possibly at the last index. A falling edge gives the symmetric guarantee on the left. Adjacent values differ, so a flat edge never occurs. The tests try every pattern of rises and falls on fourteen positions.

**Checked by `StrictPeak`** — Compare only real neighbors. A singleton is a peak even at the minimum representable integer.

### Koko Eating Bananas

[875](https://leetcode.com/problems/koko-eating-bananas/) · **Proved** · [C# solution](../../examples/algorithms/EatingSpeed/Solution.cs) · [C# proof](../../examples/algorithms/EatingSpeed/Proof.cs) · [F# solution](../../examples/algorithms/EatingSpeed/Solution.fs) · [F# proof](../../examples/algorithms/EatingSpeed/Proof.fs) · [Tests](../../examples/algorithms/EatingSpeed/Program.cs)

- **Inputs** — 1–10,000 piles of 1–10⁹ bananas. The deadline ranges from the pile count to 10⁹ hours.
- **Checked** — The returned speed meets the deadline and every slower positive speed misses it.
- **Model** — A reference table adds rounded-up hours for any candidate speed. One hour can serve only one pile.
- **Limit** — The lower bound on the deadline guarantees a feasible speed.
- **Mutation** — Reject finishing exactly at the deadline. [C# example](#try-breaking-a-proof).

A pile of 7 at speed 3 takes three hours. Reserve the first banana, divide the remaining 6 by 3, then add one hour. Even an exact multiple works because reserving that banana removes the extra hour. A long accumulator handles the slowest speed across 10,000 large piles.

`WholeHours` checks rounding for one pile. `DeadlineBoundary` covers totals up to ten trillion hours and includes equality. `FirstFeasibleRate` compares the public result with an arbitrary legal rate. A proof-only array records the cumulative hours at that rate, starting at zero. It exists for every input because each of at most 10,000 piles costs at most a billion hours.

For each prefix of piles, a faster midpoint takes at most the reference time and a slower one takes at least that time. The outer search keeps every feasible candidate at or above the lower bound and every infeasible candidate below the upper bound. A loop in the spec checks that at a billion bananas per hour the first `j` piles take exactly `j` hours. The deadline allows at least that many hours for all the piles. This proves feasibility at the upper endpoint as well. When the bounds meet, the returned speed is at most a candidate exactly when the candidate meets the deadline. See [how the two sums are compared](../topics/loops.md#searching-with-a-running-total).

## Backtracking

### Letter Combinations of a Phone Number

[17](https://leetcode.com/problems/letter-combinations-of-a-phone-number/) · **Proved** · [C# solution](../../examples/algorithms/LetterCombinations/Solution.cs) · [C# proof](../../examples/algorithms/LetterCombinations/Proof.cs) · [F# solution](../../examples/algorithms/LetterCombinations/Solution.fs) · [F# proof](../../examples/algorithms/LetterCombinations/Proof.fs) · [Tests](../../examples/algorithms/LetterCombinations/Program.cs)

- **Inputs** — 1–4 digits from 2 through 9, plus the empty string.
- **Checked** — `EverySpelling` checks the complete ordered public result on 4,681 inputs.
- **Model** — An independent literal keypad builds the Cartesian product, including 475,254 spellings across nonempty inputs.
- **Limit** — The finite domain ends at four digits. A larger alphabet or longer strings require a new check.
- **Mutation** — Shift the alphabet offset at digit seven. [Automated](../../examples/algorithms/check-steps.py) in `KeyMapping` and `EverySpelling`.

`KeyWidth` checks each loop bound. `KeyMapping` checks the character at every legal choice against each key's first printed letter. At depth *i* the first *i* slots specify a prefix. Each child extends it by a distinct permitted letter, and later calls write only later slots. Consequently every valid spelling follows one unique path. The leaf constructs a string that copies all slots before any subsequent writes. Empty input skips the traversal.

`EverySpelling` uses [finite model checking](../topics/recursion.md#check-a-small-finite-domain). It calls the compiled solution for each input, checks the product of the key widths and reads each row number as a mixed-radix number. Each remainder selects one letter from an independent keypad, starting at the last position. This checks ordering, completeness and uniqueness without duplicating the recursive traversal.

The shared runtime harness builds the Cartesian product from an independent literal keypad and compares the entire ordered output for each input. Recursively appending every digit from 2 through 9 covers all lengths through four, including the empty input. It requires 4,681 inputs and 475,254 spellings, the sum of 26 to powers one through four. Both implementations run against this oracle.

### Combination Sum III

[216](https://leetcode.com/problems/combination-sum-iii/) · **Proved** · [C# solution](../../examples/algorithms/CombinationSum/Solution.cs) · [C# proof](../../examples/algorithms/CombinationSum/Proof.cs) · [F# solution](../../examples/algorithms/CombinationSum/Solution.fs) · [F# proof](../../examples/algorithms/CombinationSum/Proof.fs) · [Tests](../../examples/algorithms/CombinationSum/Program.cs)

- **Inputs** — Choose 2–9 distinct digits from 1–9 with a target sum of 1–60.
- **Checked** — `EverySubset` checks all returned rows for each of the 480 inputs.
- **Model** — The spec marks the mask of each strictly increasing row, rejects duplicates and checks membership against the length and sum of each of the 512 masks.
- **Limit** — The proof leaves the order of the rows free. The digits within each row must increase.
- **Mutation** — Return the working buffer instead of a copy. [Automated](../../examples/algorithms/check-steps.py) in `IndependentRow` and `EverySubset`.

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

- **Inputs** — An index from zero through 37.
- **Checked** — The answer equals the entry of the sequence starting 0, 1, 1 with each later term the sum of the preceding three.
- **Model** — A separate 64-bit table provides the reference for the 32-bit return value.
- **Limit** — The next term exceeds the signed 32-bit result range.
- **Mutation** — No case in [check-steps.py](../../examples/algorithms/check-steps.py).

The sequence begins 0, 1, 1, 2, 4, 7. At step 5 the registers contain 1, 2, 4. The spec builds all 38 entries from the three seeds using 64-bit sums and compares the result at an arbitrary legal index. The tests independently build every entry through 37 and check the last value is 2,082,876,103.

**Checked by `ThreeTerms`** — The three starting values and the recurrence uniquely determine every legal answer.

### Min Cost Climbing Stairs

[746](https://leetcode.com/problems/min-cost-climbing-stairs/) · **Proved** · [C# solution](../../examples/algorithms/ClimbingCost/Solution.cs) · [C# proof](../../examples/algorithms/ClimbingCost/Proof.cs) · [F# solution](../../examples/algorithms/ClimbingCost/Solution.fs) · [F# proof](../../examples/algorithms/ClimbingCost/Proof.fs) · [Tests](../../examples/algorithms/ClimbingCost/Program.cs)

- **Inputs** — 2–1,000 stairs with costs from zero through 999.
- **Checked** — The result equals the minimum cost to reach the top starting at either of the first two steps.
- **Model** — The reference starts both positions at zero and pays the departure cost for each one- or two-step move.
- **Limit** — The stated bound on the table follows because paying for every stair costs at most 999,000.
- **Mutation** — Add one to each new minimum. [Automated](../../examples/algorithms/check-steps.py) in `LastJump`.

For [10, 15, 20], start at index 1 and jump to the top for 15. Each path ends with a one-step or two-step jump, so taking the cheaper predecessor gives an attainable optimum. A path pays at most 1,000 charges of at most 999. The proof compares the two registers with all landings in a table satisfying that rule.

**Checked by `LastJump`** — The optimum at each landing is the cheaper of its two possible last jumps.

### Domino and Tromino Tiling

[790](https://leetcode.com/problems/domino-and-tromino-tiling/) · **Proved** · [C# solution](../../examples/algorithms/Tilings/Solution.cs) · [C# proof](../../examples/algorithms/Tilings/Proof.cs) · [F# solution](../../examples/algorithms/Tilings/Solution.fs) · [F# proof](../../examples/algorithms/Tilings/Proof.fs) · [Tests](../../examples/algorithms/Tilings/Program.cs)

- **Inputs** — A two-row board of width 1–1,000.
- **Checked** — The rolling total agrees with the tiling recurrence. A separate check verifies the local placement identity for each boundary mask.
- **Model** — The model counts domino and L-shaped tromino placements modulo 1,000,000,007.
- **Limit** — The result is a residue. The walkthrough connects the four boundary cases to all complete boards.
- **Mutation** — No case in [check-steps.py](../../examples/algorithms/check-steps.py).

Let F count full boards and G count boards missing one specified corner. Inspecting the last tiles gives F(n) = F(n−1) + F(n−2) + 2G(n−1) and G(n) = G(n−1) + F(n−2). Subtracting consecutive full-board equations gives F(n) = 2F(n−1) + F(n−3). The test uses both states for every legal width. The proof uses the shorter recurrence modulo 1,000,000,007.

`TilingFrontier` derives the shorter recurrence from tile placements. At the boundary between columns, either neither cell of the next column is occupied, just the top, just the bottom, or both. Use bits 1 and 2 for these cells and bits 4 and 8 for the following column. For each incoming mask, cover the first vacant cell with one of three domino placements or four L shapes. If another cell remains, only the second horizontal domino can fit. Always choosing the first vacancy avoids counting the same tiles in two orders.

For each of the four masks, the number of ways to finish after three more columns equals twice the number after two more columns, plus one if the incoming mask was empty. Sum this identity over all partial tilings at the boundary three columns from the end. The extra one counts precisely the complete tilings of that shorter board. The identity holds modulo 1,000,000,007 as well. The specification requires widths one and two from an empty mask. `BoardRecurrence` checks the rolling implementation against that sequence for widths 1 through 1,000.

## Multidimensional dynamic programming

### Unique Paths

[62](https://leetcode.com/problems/unique-paths/) · **Proved** · [C# solution](../../examples/algorithms/UniquePaths/Solution.cs) · [C# proof](../../examples/algorithms/UniquePaths/Proof.cs) · [F# solution](../../examples/algorithms/UniquePaths/Solution.fs) · [F# proof](../../examples/algorithms/UniquePaths/Proof.fs) · [Tests](../../examples/algorithms/UniquePaths/Program.cs)

- **Inputs** — Both dimensions are 1–100 and the problem guarantees at most 2,000,000,000 paths.
- **Checked** — The result equals the destination entry in the table of rightward and downward path counts.
- **Model** — The first row and column contain ones. Every other cell sums its two predecessors. Every partial route extends to the destination.
- **Limit** — Dimensions alone do not suffice. A grid whose path count exceeds signed 32-bit range has no admissible reference table.
- **Mutation** — No case in [check-steps.py](../../examples/algorithms/check-steps.py).

On a 3 by 3 board, the rows evolve from [1, 1, 1] to [1, 2, 3] to [1, 3, 6]. Before writing column j, the entry to the left is current and the entry at j still belongs to the row above. The tests count choices of down moves with arbitrary-precision arithmetic for every legal pair of dimensions.

`GridPaths` checks the public method for dimensions 1 through 100. The reference table has ones along both edges. Every other entry is the sum from above and from the left, checked in 64-bit arithmetic. Each row starts 128 entries after the preceding row, so the low seven bits select a column. Padding between rows has no constraints.

The table exists for every permitted answer. Any route to an intermediate cell extends to a distinct route to the destination by a fixed suffix, so no intermediate count exceeds the final count. The [rolling row walkthrough](../topics/loops.md#reusing-one-row-in-nested-loops) shows how the verifier connects the buffer to two consecutive rows of the specification.

### Longest Common Subsequence

[1143](https://leetcode.com/problems/longest-common-subsequence/) · **Proved** · [C# solution](../../examples/algorithms/LongestSubsequence/Solution.cs) · [C# proof](../../examples/algorithms/LongestSubsequence/Proof.cs) · [F# solution](../../examples/algorithms/LongestSubsequence/Solution.fs) · [F# proof](../../examples/algorithms/LongestSubsequence/Proof.fs) · [Tests](../../examples/algorithms/LongestSubsequence/Program.cs)

- **Inputs** — Two strings of up to 1,000 characters each. Empty strings and arbitrary UTF-16 code units also work.
- **Checked** — The answer equals the longest common subsequence length for the two complete strings.
- **Model** — A table over prefix pairs matches equal final characters or takes the better single-prefix deletion.
- **Limit** — A subsequence can have gaps. The proof gives the length without reconstructing a sequence.
- **Mutation** — No case in [check-steps.py](../../examples/algorithms/check-steps.py).

For `abcde` and `ace`, the matching final e extends a common subsequence of the shorter prefixes. With unequal final characters at least one must be dropped. Save the old diagonal before updating the row. A separate recursive search checks every pair of binary strings through length five.

`BestSubsequence` checks the choice at a cell. `LongestSubsequenceTable` compares the public method with a table over every pair of prefixes through length 1,000, including empty prefixes. Both edges start at zero. Each cell is bounded by the shorter prefix length, so the reference bound of 1,000 covers every input.

Before each update the overwritten columns agree with the new row, the untouched columns agree with the previous row and the saved diagonal is the previous value one column to the left. The specification requires that the final result is the entry for both complete strings.

### Best Time to Buy and Sell Stock with Transaction Fee

[714](https://leetcode.com/problems/best-time-to-buy-and-sell-stock-with-transaction-fee/) · **Proved** · [C# solution](../../examples/algorithms/StockFee/Solution.cs) · [C# proof](../../examples/algorithms/StockFee/Proof.cs) · [F# solution](../../examples/algorithms/StockFee/Solution.fs) · [F# proof](../../examples/algorithms/StockFee/Proof.fs) · [Tests](../../examples/algorithms/StockFee/Program.cs)

- **Inputs** — 1–50,000 daily prices in 1–49,999 and a fixed fee in 0–49,999.
- **Checked** — The answer equals the best final profit without a share after paying one fee per completed trade.
- **Model** — Two reference histories track the best balance holding zero or one share. The initial purchase costs the first price.
- **Limit** — Multiple simultaneous holdings, short selling and variable fees change the recurrence.
- **Mutation** — No case in [check-steps.py](../../examples/algorithms/check-steps.py).

After day zero, holding no share is worth zero and holding one is worth the negative purchase price. Each later state either persists or comes from the other state via one trade. A sale pays the fee once. At most 25,000 completed sales at 50,000 per sale bound both balances from above. Tests enumerate all buy, sell and skip choices on eight-day histories over three prices.

**Checked by `CashChoice` and `TradingHistory`** — Each balance matches the optimum over legal choices for its holding state. The final result uses the cash state.

### Edit Distance

[72](https://leetcode.com/problems/edit-distance/) · **Proved** · [C# solution](../../examples/algorithms/EditDistance/Solution.cs) · [C# proof](../../examples/algorithms/EditDistance/Proof.cs) · [F# solution](../../examples/algorithms/EditDistance/Solution.fs) · [F# proof](../../examples/algorithms/EditDistance/Proof.fs) · [Tests](../../examples/algorithms/EditDistance/Program.cs)

- **Inputs** — Two strings of 0–500 characters each. The proof accepts arbitrary UTF-16 code units.
- **Checked** — The result equals the minimum number of single-character insertions, deletions and substitutions.
- **Model** — A prefix table charges one per edit and zero for matching characters.
- **Limit** — A transposition has no special one-step operation. A user-visible character can occupy multiple code units.
- **Mutation** — No case in [check-steps.py](../../examples/algorithms/check-steps.py).

Changing `cat` to `cut` costs one replacement. The diagonal represents a match or replacement, the cell to the left an insertion and the cell above a deletion. The first row and column charge one operation per character. Tests compare all short binary strings against a direct recursive search.

`CheapestEdit` checks the local minimum. `EditDistanceTable` checks the complete method against a table of prefix distances. An empty prefix costs the length of the other prefix. Each distance fits within 500 because substitutions followed by insertions or deletions cost at most the longer length.

The verifier checks the saved diagonal against the previous row and tracks which cells have already changed. After the last update the returned cell equals the distance between the full strings.

## Bit manipulation

### Counting Bits

[338](https://leetcode.com/problems/counting-bits/) · **Proved** · [C# solution](../../examples/algorithms/CountingBits/Solution.cs) · [C# proof](../../examples/algorithms/CountingBits/Proof.cs) · [F# solution](../../examples/algorithms/CountingBits/Solution.fs) · [F# proof](../../examples/algorithms/CountingBits/Proof.fs) · [Tests](../../examples/algorithms/CountingBits/Program.cs)

- **Inputs** — An upper bound from zero through 100,000.
- **Checked** — The returned array gives the number of set bits at every index from zero through the bound.
- **Model** — Zero has count zero. Each positive index contributes its low bit plus the count at half the index rounded down.
- **Limit** — The recurrence covers nonnegative indices only.
- **Mutation** — Ignore the low bit. [Automated](../../examples/algorithms/check-steps.py) in `EveryBitCount`.

For 13, binary 1101, the answer is the count for 6 plus one. Division by two always points to a smaller completed entry. The proof relates shifts and masks to integer quotient and remainder. A runtime check compares all entries through 100,000 with `BitOperations.PopCount`.

**Checked by `EveryBitCount`** — The zero entry and the quotient and remainder rule uniquely determine the population count of every entry.

### Single Number

[136](https://leetcode.com/problems/single-number/) · **Proved** · [C# solution](../../examples/algorithms/SingleNumber/Solution.cs) · [C# proof](../../examples/algorithms/SingleNumber/Proof.cs) · [F# solution](../../examples/algorithms/SingleNumber/Solution.fs) · [F# proof](../../examples/algorithms/SingleNumber/Proof.fs) · [Tests](../../examples/algorithms/SingleNumber/Program.cs)

- **Inputs** — 1–30,000 signed integers. The problem requires pairs except for one singleton. The bit claim accepts arbitrary multiplicities.
- **Checked** — Each result bit equals the parity of the number of inputs carrying that bit.
- **Model** — The prefix mask starts empty and cancels equal bits in pairs.
- **Limit** — Identifying a unique element requires the multiplicity rule. Multiple odd counts can produce a value absent from the array.
- **Mutation** — Replace exclusive OR with inclusive OR. [Automated](../../examples/algorithms/check-steps.py) in `OddMultiplicityBit`.

The proof packs all 32 parities into one integer per prefix. The first mask is zero. Each new mask keeps the bits set in exactly one of the previous mask and the next number. This determines a unique table for every input, including negative numbers. Each bit, including bit 31, toggles whenever it appears. Two occurrences cancel even when far apart, so only the unpaired number contributes to the final parity. The specification requires that stronger per-bit rule for arbitrary arrays without assuming a particular arrangement of the pairs.

**Checked by `OddMultiplicityBit`** — Each bit of the returned integer equals the parity of that input bit. On the promised inputs this identifies the unique value.

### Minimum Flips to Make a OR b Equal to c

[1318](https://leetcode.com/problems/minimum-flips-to-make-a-or-b-equal-to-c/) · **Proved** · [C# solution](../../examples/algorithms/MinimumFlips/Solution.cs) · [C# proof](../../examples/algorithms/MinimumFlips/Proof.cs) · [F# solution](../../examples/algorithms/MinimumFlips/Solution.fs) · [F# proof](../../examples/algorithms/MinimumFlips/Proof.fs) · [Tests](../../examples/algorithms/MinimumFlips/Program.cs)

- **Inputs** — Three integers from 1 through 1,000,000,000.
- **Checked** — The method returns the minimum number of flips in the two operands needed to obtain the target OR.
- **Model** — Each of the 30 relevant columns has an attainable minimum. Costs add because a flip changes one bit.
- **Limit** — The target stays fixed. Higher and sign bits are zero within the stated range.
- **Mutation** — No case in [check-steps.py](../../examples/algorithms/check-steps.py).

For input bits 1 and 1 with target 0, both ones must clear. Counting mismatching columns alone misses one flip. A second mask counts these double repairs. The proof constructs an attainable minimum for a single column, then compares the running total with the two masks for all thirty possible columns.

**Checked by `CheapestRepair` and `AllColumns`** — The per-column minimum is attainable and the total agrees with the mismatch count plus the second flips.

## Prefix search

### Search Suggestions System

[1268](https://leetcode.com/problems/search-suggestions-system/) · **Proved** · [C# solution](../../examples/algorithms/SearchSuggestions/Solution.cs) · [C# proof](../../examples/algorithms/SearchSuggestions/Proof.cs) · [F# solution](../../examples/algorithms/SearchSuggestions/Solution.fs) · [F# proof](../../examples/algorithms/SearchSuggestions/Proof.fs) · [Tests](../../examples/algorithms/SearchSuggestions/Program.cs)

- **Inputs** — 1–1,000 non-null products and a search word of 1–1,000 characters. Duplicate and empty products are allowed too.
- **Checked** — For each typed prefix the row contains up to the first three matching products in ordinal order.
- **Model** — A reference query sorts, filters by prefix and takes three. The proof relies on ordinal string comparison and array copying.
- **Limit** — Case folding, locale-aware sorting and ranking by popularity would give different suggestions.
- **Mutation** — Limit each result row to two products. [Automated](../../examples/algorithms/check-steps.py) in `FirstThree`, `PrefixResults`.

`PrefixResults` calls the public method and checks the number of rows and
the contents of an arbitrary row. For a prefix of length `depth`, the
reference query sorts the original products in ordinal order, keeps
strings starting with that prefix and takes the first three. The spec
allows 1 to 1,000 non-null products and 1 to 1,000 UTF-16 code units in
the search word. Duplicate products and empty product names are allowed.

The solution sorts a copy. Products sharing a prefix form a contiguous
[ordinal range](../reference/text-and-numbers.md#ordinal-prefix-queries).
The prover checks that the two scans discard exactly the nonmatches,
including names that ended at the previous character. When no match
remains, later rows stay empty. Each iteration copies at most three
entries into the result and retains the full range for the next scan.

For example, with `["ma", "mb", "mc", "md"]` the first row for `"md"` ends
at `"mc"`. The second row contains `"md"`, which would be lost if the limit
were applied to the next search range.

## Intervals

Both specs use one array of endpoint pairs. The public methods sort
the rows and copy each column into its own array. A single scan then
counts selected intervals and covering points together. The two
problems differ in what happens when endpoints touch.

### Non-overlapping Intervals

[435](https://leetcode.com/problems/non-overlapping-intervals/) · **Proved** · [C# solution](../../examples/algorithms/EraseOverlap/Solution.cs) · [C# proof](../../examples/algorithms/EraseOverlap/Proof.cs) · [F# solution](../../examples/algorithms/EraseOverlap/Solution.fs) · [F# proof](../../examples/algorithms/EraseOverlap/Proof.fs) · [Tests](../../examples/algorithms/EraseOverlap/Program.cs)

- **Inputs** — 1–100,000 endpoint pairs with start strictly below end. The proof accepts the full signed integer range.
- **Checked** — The answer is the minimum number of rows to remove so the rest are disjoint.
- **Model** — A packing and a covering of equal size certify optimality. Sorting must preserve whole rows, including duplicates.
- **Limit** — Touching endpoints are compatible because the intervals exclude their left endpoint.
- **Mutation** — Reject a start that equals the previous end. [Automated](../../examples/algorithms/check-steps.py) in `FewestRemovals`.

After choosing [1, 2], the interval [2, 3] still fits. Replacing a chosen interval by a compatible one that finishes earlier leaves every later choice available. Tests enumerate all subsets on short inputs, including duplicates.

`FewestRemovals` calls the public method on 1 to 100,000 unsorted rows with `start < end`. Subtracting the result from the original length gives the number kept. The [packing and cover proof](../reference/arrays-and-spans.md#interval-packing-and-covering) interprets each row as (start, end]. At a shared endpoint only the earlier interval contains the point, so both can be kept.

The verifier checks the sort key and both column projections. It uses the framework guarantee that sorting permutes whole rows, including duplicates. For each prefix the scan has selected as many disjoint intervals as it has points covering the prefix. Any disjoint selection needs a different point for each member. The scan therefore keeps the maximum possible number. `EarlierFinish` also checks the local exchange rule.

### Minimum Number of Arrows to Burst Balloons

[452](https://leetcode.com/problems/minimum-number-of-arrows-to-burst-balloons/) · **Proved** · [C# solution](../../examples/algorithms/MinimumArrows/Solution.cs) · [C# proof](../../examples/algorithms/MinimumArrows/Proof.cs) · [F# solution](../../examples/algorithms/MinimumArrows/Solution.fs) · [F# proof](../../examples/algorithms/MinimumArrows/Proof.fs) · [Tests](../../examples/algorithms/MinimumArrows/Program.cs)

- **Inputs** — 1–100,000 pairs of signed 32-bit endpoints with start strictly below end.
- **Checked** — The result is the minimum number of points hitting every closed interval.
- **Model** — The proof pairs a covering with equally many disjoint intervals and trusts sorting to preserve each row.
- **Limit** — Both endpoints belong to a balloon. A single arrow can hit two balloons that just touch.
- **Mutation** — Require a new shot when the next balloon starts at the last shot. [Automated](../../examples/algorithms/check-steps.py) in `MinimumShots`.

The closed intervals [1, 2] and [2, 3] share a shot at 2. Move a shot hitting the earliest ending balloon to that endpoint. Any balloon it already hit starts no later than the old position and ends no earlier than the chosen endpoint. Tests try all subsets of right endpoints.

`MinimumShots` calls the public method on 1 to 100,000 unsorted rows with `start < end`. The [same certificate](../reference/arrays-and-spans.md#interval-packing-and-covering) now uses closed intervals. A balloon that starts exactly at the previous shot is already hit.

The verifier checks that sorting uses the right endpoint and both projected columns follow that same order. It relies on the framework sort preserving every row. A new shot adds a balloon disjoint from all previously selected balloons. Every balloon contains a shot, and no shot can hit two of the selected balloons. The reported count is therefore minimal. `RightmostShot` also checks the local exchange rule.

## Monotonic stacks

### Daily Temperatures

[739](https://leetcode.com/problems/daily-temperatures/) · **Proved** · [C# solution](../../examples/algorithms/DailyTemperatures/Solution.cs) · [C# proof](../../examples/algorithms/DailyTemperatures/Proof.cs) · [F# solution](../../examples/algorithms/DailyTemperatures/Solution.fs) · [F# proof](../../examples/algorithms/DailyTemperatures/Proof.fs) · [Tests](../../examples/algorithms/DailyTemperatures/Program.cs)

- **Inputs** — 1–100,000 daily temperatures. The proof allows signed integers beyond 30–100.
- **Checked** — Each slot gives the wait until the first strictly warmer day or zero if no warmer day follows.
- **Model** — A comparison with every intervening position rules out an earlier qualifying day.
- **Limit** — Equal temperatures must be skipped even when they repeat through the final day.
- **Mutation** — Stop at an equal temperature. [Automated](../../examples/algorithms/check-steps.py) in `FirstWarmer`.

For [70, 69, 69, 72], a jump from either 69 lands on 72. If today is at least as warm as a later day, every position its jump bypasses is also too cold for today. The invariant follows one arbitrary challenger through the entire backwards scan. A zero answer must rule out every later day.

The solution receives only the temperature array. The spec picks an arbitrary day `k`. For example, when day 0 jumps from day 1 to day 3, choosing `k = 2` asks whether the skipped day could have been warmer. The verifier checks this for every jump, including a jump to the end when the later day has no warmer successor.

**Checked by `FirstWarmer`** — The output length matches the input. Each positive wait reaches a warmer day without passing an earlier warmer one. Each zero excludes all warmer successors.

### Online Stock Span

[901](https://leetcode.com/problems/online-stock-span/) · **Proved** · [C# solution](../../examples/algorithms/StockSpan/Solution.cs) · [C# proof](../../examples/algorithms/StockSpan/Proof.cs) · [F# solution](../../examples/algorithms/StockSpan/Solution.fs) · [F# proof](../../examples/algorithms/StockSpan/Proof.fs) · [Tests](../../examples/algorithms/StockSpan/Program.cs)

- **Inputs** — Up to 10,000 sequential calls from a fresh instance. Prices can be any signed integers.
- **Checked** — The constructor initializes separate histories. Each call appends the price and the longest suffix length with prices at most today’s.
- **Model** — Earlier spans must describe valid blocks. A strictly higher price before the block stops the search.
- **Limit** — The two history arrays must remain distinct and have an unused slot before each call.
- **Mutation** — No case in [check-steps.py](../../examples/algorithms/check-steps.py).

After prices [100, 80, 60, 70, 60, 75], the span for 75 is four. The search jumps over the block ending at 70 because every price in it is at most 70. The constructor creates distinct storage for 10,000 calls. Each update preserves an arbitrary earlier entry and records the exact new span. This establishes the same block property for the next call.

**Checked by `EmptySpans` and `LongestSuffix`** — The initial history is empty. The update preserves old entries and returns the longest qualifying suffix, including ties.
