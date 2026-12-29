# 11. Container With Most Water

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · Two pointers · [Problem](https://leetcode.com/problems/container-with-most-water/)

If the two outside lines have heights 1 and 3, which one can we discard?
In `[1, 3, 3]` the outer pair holds 2 units of water, but the last two lines
hold 3. Discarding the taller line would lose the best answer.

[C# solution](../../examples/algorithms/MaxArea/Solution.cs) · [C# proof](../../examples/algorithms/MaxArea/Proof.cs) · [F# solution](../../examples/algorithms/MaxArea/Solution.fs) · [F# proof](../../examples/algorithms/MaxArea/Proof.fs) · [Runtime tests](../../examples/algorithms/MaxArea/Program.cs)

- **Inputs** — 2–100,000 heights, each 0–10,000.
- **Checked by** `BestContainer` — The returned area equals the largest area over all distinct pairs of positions.
- **Model** — The reference uses index distance times the smaller height. The maximum fits a signed integer.
- **Limit** — The method need not report which pair attained the area.
- **Mutation** — Start the best area at 1. Two zero-height walls expose the error.

<!-- paired source -->

## Define the score of one pair

The spec gives the prover a formula for a pair of distinct walls. It
says nothing about which pointer to move.

```csharp
static int Area(int[] height, int a, int b) =>
    (b - a) * Math.Min(height[a], height[b]);
```

## Describe the answer with two loops

The proof uses the simplest exhaustive search as a reference. The outer
loop picks a left wall. The inner loop starts one position to its right,
so it visits every distinct pair exactly once.

```csharp
static int AllPairs(int[] height)
{
    int best = 0;
    for (int a = 0; a < height.Length; a++)
        for (int b = a + 1; b < height.Length; b++)
            best = Math.Max(best, Area(height, a, b));
    return best;
}
```

For `[1, 3, 3]`, the pairs `(0, 1)`, `(0, 2)` and `(1, 2)` score 1,
2 and 3. The answer is 3. Zero is a safe starting value because every
area is nonnegative and there are at least two walls.

The empty write range protects the input. The proof compares the result
of the reference loops with the result of the two-pointer scan.

```csharp
Prove.ReadOnly(height);
int expected = AllPairs(height);
return new Solution().MaxArea(height) == expected;
```

The reference loops live in `Proof.cs` and are omitted from the submission.
The prover checks the loop updates by induction. It can therefore cover
100,000 walls without enumerating nearly five billion pairs.

## Why the shorter wall can go

Initially every pair lies inside the search interval. Each step computes
the area of its endpoints and updates `best` before moving either pointer.

| Remaining indices | End heights | Area | Best | Discard |
| --- | --- | --- | --- | --- |
| 0 through 2 | 1 and 3 | 2 | 2 | 0 |
| 1 through 2 | 3 and 3 | 3 | 3 | 1 |

Suppose the left wall is shorter or tied. Every remaining pair that
uses this wall has width at most `right - left` and water depth at most
`height[left]`. The current pair attains both bounds. Discarding that
wall can therefore exclude only pairs already covered by `best`. The
argument for the right wall is symmetric.

The solution takes linear time and constant extra space. It never
enumerates all pairs or records which pair won.

## How the prover checks both directions

Pick a pair that attains the true maximum. One exists because there are
at least two walls and finitely many pairs. In `AllPairs`, the running
best cannot exceed this maximum. Once the loops pass the winning pair,
the running best must equal the maximum. The prover checks these facts
across each inner step and each transition to a new left wall.

For the faster solution, the [loop rule](../topics/loops.md#maximum-score-over-pairs)
checks two facts at the start and after each iteration.

1. `best` never exceeds the score of that pair. Initially it is zero
   and all areas are nonnegative. Each update must respect this bound.
2. Either both walls of that pair remain between the pointers, or
   `best` already equals the maximum. If the scan discards one of those
   walls, the width and depth argument above forces equality.

Every step decreases `right - left`. When the pointers meet, two distinct
walls cannot both remain in the interval. The second fact gives equality,
even when every wall has height zero. The first fact rules out an answer
too large for any container.

With at most 100,000 walls of height 0 through 10,000, the largest area is
`99,999 × 10,000 = 999,990,000`. The proof checks the arithmetic as well.
[How the prover orders products](prover-gaps.md#comparing-areas) explains
why the sign and overflow checks matter.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py MaxArea
python3 examples/algorithms/check.py --fsharp MaxArea
```

```text
97653 tests passed.
MaxArea proved at 32, 64 bits — BestContainer
```

The proof covers every legal array, including two walls and all-zero
heights. The tests compare with every possible pair for all arrays of
lengths 2 through 7 over 0 through 4, plus three examples and boundary cases.

## Try a mistake

Start `best` at 1. For two walls of height zero the only pair holds
zero water. The initial record already exceeds every possible area.

The edit must refute `BestContainer` in both languages at 32 and 64 bits.

```sh
python3 -B examples/algorithms/check-steps.py --only MaxArea
```

### Another experiment

Replace `height[left] <= height[right]` with `height[left] >= height[right]`.
The scan returns 2 on `[1, 3, 3]` and misses the pair that holds 3.
For a different mistake, change `best = area;` to `best = area + 1;`.
On `[2, 1, 0]` that returns 2 even though the best pair holds only 1.
The checkout prover finds counterexamples to both edits at both widths.

The reference loops also need checking. Starting at `b = a + 2`
skips adjacent walls. On `[4, 5]` this misses the only pair and gives
zero instead of four.

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
