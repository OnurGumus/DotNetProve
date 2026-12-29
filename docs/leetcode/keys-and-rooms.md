# 841. Keys and Rooms

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/keys-and-rooms/)

If room 0 holds the key to 1 and room 1 holds the key to 2, all three rooms are reachable.

[C# solution](../../examples/algorithms/KeysAndRooms/Solution.cs) · [C# proof](../../examples/algorithms/KeysAndRooms/Proof.cs) · [F# solution](../../examples/algorithms/KeysAndRooms/Solution.fs) · [F# proof](../../examples/algorithms/KeysAndRooms/Proof.fs) · [Runtime tests](../../examples/algorithms/KeysAndRooms/Program.cs)

- **Inputs** — 1–1,000 rooms with stable key lists and valid zero-based destinations. Duplicate keys are allowed.
- **Checked by** `ReachAll` — The answer is true exactly when all rooms are reachable from room zero.
- **Model** — The reference follows directed edges. The starting room counts as reached without a key.
- **Limit** — Lists must keep their sizes and contents during the traversal.
- **Mutation** — Reverse the test for discovering a room. Trace what happens when you see the first new key.

<!-- paired source -->

## How the proof works

[`ReachAll`](../topics/prefix-sets-and-grids.md#searching-a-graph) compares the public method with whether the set reachable from room zero has as many members as there are rooms. The proof covers stable adjacency lists of 1 to 1,000 rooms with valid keys. It allows cycles, duplicate keys and keys to the current room.

Start with room zero marked and pending, and all other rooms locked. When a room is popped, count it as processed while inspecting its keys. `FirstKey` checks that a discovery changes just the selected mark and succeeds once. `WorkPartition` checks that the remaining count decreases exactly when a room is newly scheduled. Thus processed, pending and locked rooms still partition the building. Each push has a path from zero, obtained by extending the path to the key holder.

Every room is pushed at most once, so the finite stack eventually empties. If a reachable room were still locked, take the first locked room on a path from zero. Its predecessor was marked, hence processed, and its key would have unlocked that room. This contradiction proves completeness. At exhaustion `left == 0` therefore means every room is reachable.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `ReachAll` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py KeysAndRooms
python3 examples/algorithms/check.py --fsharp KeysAndRooms
python3 -B examples/algorithms/check-steps.py --only KeysAndRooms
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
