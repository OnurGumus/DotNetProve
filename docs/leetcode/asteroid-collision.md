# 735. Asteroid Collision

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/asteroid-collision/)

In `[5, 10, -5]`, the incoming −5 meets 10 first. The two positive asteroids survive.

[C# solution](../../examples/algorithms/AsteroidCollision/Solution.cs) · [C# proof](../../examples/algorithms/AsteroidCollision/Proof.cs) · [F# solution](../../examples/algorithms/AsteroidCollision/Solution.fs) · [F# proof](../../examples/algorithms/AsteroidCollision/Proof.fs) · [Runtime tests](../../examples/algorithms/AsteroidCollision/Program.cs)

- **Inputs** — Up to 10,000 nonzero integers in −1,000…1,000. Empty and singleton inputs are also covered.
- **Checked by** `Survivors` — The result has the same length and entries as the survivors after all arrivals.
- **Model** — Separate reference rows record the surviving prefix and the boundary of each destroyed suffix.
- **Limit** — The walkthrough explains why disjoint collisions commute. The proof compares against one reduction order.
- **Mutation** — Reverse the direction test. A negative arrival no longer collides with a positive top.

<!-- paired source -->

## How the proof works

In `[8, 2, -5]`, the incoming asteroid destroys 2 and then meets 8. Why is it safe to settle the prefix first? Two possible collisions cannot share an asteroid. The shared asteroid would have to move in both directions. Disjoint collisions commute, and each collision shortens the list. Inducting on length therefore gives the same final survivors for every order of reductions.

`CollisionOutcome` checks the magnitude comparison. `ExposedPair` checks when the top disappears, when the incoming asteroid survives and when its predecessor must fight next. The predecessor can have either sign.

Start with an empty, settled stack. Only the new last pair can violate that property. On a loss or tie the newcomer is gone, leaving either the old stack or its prefix. On a win, the loop removes just the top and retests the same newcomer against the shorter stack. With zero or one old entry, a pop leaves no predecessor to check. At a safe boundary the single append preserves order. Thus each iteration ends with the settled prefix, and every retry consumes an old entry. Both implementations copy the occupied slice.

`Survivors` specifies the row of survivors after each arrival. An incoming left mover removes the maximal suffix of smaller right movers. The boundary then decides whether to append, cancel a tie or keep the remaining row. Each row depends only on the previous one and the arrival. The spec compares the returned length and an arbitrary output position with the last row. The reference arrays are separate from the input and are never passed to the solution.

For each legal input, start row zero empty. Scan each previous row backwards until the first entry that can stay, then apply the boundary rule. This constructs a unique length and occupied prefix for every row. Row `i` has at most `i` entries, so the 16,384 slots between row starts fit even the longest input of 10,000. The verifier checks the [two loops](../topics/loops.md#checking-a-buffer-that-shrinks-before-a-write) against these rows. The argument that all collision orders agree is given above.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `ExposedPair` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py AsteroidCollision
python3 examples/algorithms/check.py --fsharp AsteroidCollision
python3 -B examples/algorithms/check-steps.py --only AsteroidCollision
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
