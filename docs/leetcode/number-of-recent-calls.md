# 933. Number of Recent Calls

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · [Problem](https://leetcode.com/problems/number-of-recent-calls/)

Ping at 1, 3001 and 3002. The counts are 1, 2 and 2. At 3001 the first call is exactly 3,000 ms old and still counts. At 3002 it expires.

[C# solution](../../examples/algorithms/RecentCounter/Solution.cs) · [C# proof](../../examples/algorithms/RecentCounter/Proof.cs) · [F# solution](../../examples/algorithms/RecentCounter/Solution.fs) · [F# proof](../../examples/algorithms/RecentCounter/Proof.fs) · [Runtime tests](../../examples/algorithms/RecentCounter/Program.cs)

- **Inputs** — Up to 10,000 strictly increasing timestamps from 1 to 1,000,000,000.
- **Checked by** `EmptyHistory` and `InclusiveWindow` — Construction starts empty. A call appends its time, preserves earlier entries and counts the suffix starting at the first live call.
- **Model** — The stored prefix before the cursor has expired. Time order keeps the remaining suffix inside the inclusive 3,000 ms window.
- **Limit** — The call budget supplies an unused slot. Out-of-order calls can invalidate the cursor.
- **Mutation** — Expire the left boundary as well. The answer at 3001 drops from 2 to 1.

<!-- paired source -->

## How the proof works

`EmptyHistory` checks the initial cursors and capacity. `InclusiveWindow` checks a whole `Ping` with any previously expired prefix, any available append slot and any old position. Appending preserves the earlier timestamps. The first retained time is in range, every preceding time has expired and the returned count equals the suffix length. Increasing timestamps ensure all later entries qualify and an expired entry stays expired at the next call. The 10,000-call limit supplies the free slot.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The runtime exercise checks both languages. The original must return `2` and the edited copy must return `1`.

```sh
python3 examples/algorithms/check.py RecentCounter
python3 examples/algorithms/check.py --fsharp RecentCounter
python3 -B examples/algorithms/check-steps.py --only RecentCounter
```

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
