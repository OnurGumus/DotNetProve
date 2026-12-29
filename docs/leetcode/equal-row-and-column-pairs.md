# 2352. Equal Row and Column Pairs

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · Hash map / set · [Problem](https://leetcode.com/problems/equal-row-and-column-pairs/)

In a two-by-two grid filled with sevens, each row matches both columns.
The answer is four. Counting distinct sequences would give only one.

[C# solution](../../examples/algorithms/EqualPairs/Solution.cs) · [C# proof](../../examples/algorithms/EqualPairs/Proof.cs) · [F# solution](../../examples/algorithms/EqualPairs/Solution.fs) · [F# proof](../../examples/algorithms/EqualPairs/Proof.fs) · [Runtime tests](../../examples/algorithms/EqualPairs/Program.cs)

- **Inputs** — A square grid of side 1–200. Any signed integer entries and shared rows are allowed.
- **Checked by** `CountsExactlyEqualPairs` — The count includes every ordered row and column pair that matches at every position.
- **Model** — Read-only comparisons use the same index along a row and down a column.
- **Limit** — Equal rows at different indices count separately. Rectangular non-square grids are outside the domain.
- **Mutation** — Start the count at one. Even a one-cell grid would have two matching pairs.

<!-- paired source -->

## State what counts

An `int[][]` can have null rows or rows of different lengths. Start by
[stating the shape](../reference/arrays-and-spans.md#read-only-square-grids).
The first assumption bounds the number of rows. The second checks that
each row exists and has exactly that many entries. Only equality matters,
so the proof allows all signed integers.

```csharp
static bool Equal(int[][] grid, int row, int col) =>
    Contract.ForAll(0, grid.Length, k => grid[row][k] == grid[k][col]);

/// <summary>Sum one contribution per ordered pair. Equal rows at different
/// positions each contribute, even when they share the same array.</summary>
static int Expected(int[][] grid)
{
    int count = 0;
    for (int row = 0; row < grid.Length; row++)
        for (int col = 0; col < grid.Length; col++)
            count += Equal(grid, row, col) ? 1 : 0;
    return count;
}

[Prove, NoThrow, NoOverflow]
static bool CountsExactlyEqualPairs(int[][] grid)
{
    Prove.Assume(1 <= grid.Length && grid.Length <= 200);
    Prove.Assume(Contract.ForAll(0, grid.Length, r => grid[r] != null && grid[r].Length == grid.Length));
    int expected = Expected(grid);
    return new Solution().EqualPairs(grid) == expected;
}
```

For a square of side two, the candidates are `(0,0)`, `(0,1)`, `(1,0)`
and `(1,1)`. Each pair contributes one or zero, regardless of whether
we have seen the same values before. The definition of `Equal` requires
agreement at every position. The implementation can stop as soon as
it finds a difference.

## Count every pair exactly once

The proof and release builds compile the same solution. All proof markers
live in `Proof.cs`.

```csharp
public int EqualPairs(int[][] grid)
{
    int n = grid.Length;
    int pairs = 0;
    for (int row = 0; row < n; row++)
        for (int col = 0; col < n; col++)
            if (Matches(grid, row, col)) pairs++;

    return pairs;
}
```

With side `n`, there are `n²` pairs and at most `n` comparisons per pair.
That gives cubic worst-case time and constant auxiliary space.

## What the prover infers

Imagine stopping just before column 2 of row 1. The counter must include
every match in row 0 plus the matches at columns 0 and 1 of row 1.
DotNetProve uses that same rule for an arbitrary row and column.

1. The empty prefix has zero matches.
2. Inside `Matches`, reaching index `k` means all earlier entries agreed.
   A difference refutes `Equal`. Reaching the end establishes it.
3. The next prefix includes one additional match exactly when `Equal` holds.
   The prover checks both the addition in `Expected` and the conditional
   increment in `EqualPairs` against that rule.
4. Finishing a row gives the starting count of the next row. Finishing
   the last row gives the count over the entire square.

The [loop checks](../topics/loops.md#counted-loops) also establish index
bounds and termination. At most 200 matches can occur in each of at most
200 rows, so the result fits in an `int`.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py EqualPairs
python3 examples/algorithms/check.py --fsharp EqualPairs
```

```text
533 tests passed.
EqualPairs proved at 32, 64 bits — CountsExactlyEqualPairs
```

The runtime tests group rows by their contents and look up each column.
They cover every grid of side one through three with values 1 and 2, two
examples and a 200-by-200 grid whose rows all share the same array.

## Try a mistake

Initialize `pairs` to 1. A one-cell grid has one row and one column,
and they match. The extra initial pair makes the count two.

For `EqualPairs([[1]])`, the runtime exercise requires `1` from the original and `2` from the edited copy in both languages.

```sh
python3 -B examples/algorithms/check-steps.py --only EqualPairs
```

### Another experiment

Change `grid[k][col]` to `grid[col][k]`. The method now compares two rows.
On `[[1,2],[3,4]]` each row matches itself and the method returns two.
Neither row equals either column. When the inferred count fails, the
prover tries small squares from the start of the method. It finds a
two-by-two counterexample at both widths. Changing `pairs++` to
`pairs += 2` needs only a single cell to expose the error.

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
