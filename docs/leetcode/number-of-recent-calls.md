# 933. Number of Recent Calls

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · [Problem](https://leetcode.com/problems/number-of-recent-calls/)

Ping at 1, 3001 and 3002. The counts are 1, 2 and 2. At 3001 the first call is exactly 3,000 ms old and still counts. At 3002 it expires.

<!-- paired source -->

[C# solution](../../examples/algorithms/RecentCounter/Solution.cs) · [C# proof](../../examples/algorithms/RecentCounter/Proof.cs) · [F# solution](../../examples/algorithms/RecentCounter/Solution.fs) · [F# proof](../../examples/algorithms/RecentCounter/Proof.fs) · [Runtime tests](../../examples/algorithms/RecentCounter/Program.cs)

## What the proof covers

- **Claim** (`EmptyHistory` and `InclusiveWindow`): Construction starts empty. A call appends its time, preserves earlier entries and counts the suffix starting at the first live call.
- **Inputs**: Up to 10,000 strictly increasing timestamps from 1 to 1,000,000,000.
- **How it checks**: The stored prefix before the cursor has expired. Time order keeps the remaining suffix inside the inclusive 3,000 ms window.
- **Keep in mind**: The call budget supplies an unused slot. Out-of-order calls can invalidate the cursor.

## How the proof works

`EmptyHistory` checks the initial cursors and capacity. `InclusiveWindow` checks a whole `Ping` with any previously expired prefix, any available append slot and any old position. Appending preserves the earlier timestamps. The first retained time is in range, every preceding time has expired and the returned count equals the suffix length. Increasing timestamps ensure all later entries qualify and an expired entry stays expired at the next call. The 10,000-call limit supplies the free slot.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example RecentCounter
```

## Try a mistake

Expire the left boundary as well. The answer at 3001 drops from 2 to 1.

The runtime exercise checks both languages. The original must return `2` and the edited copy must return `1`.

```sh
dotnet prove example RecentCounter --mistake
```

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
