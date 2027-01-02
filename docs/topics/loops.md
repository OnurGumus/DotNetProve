# Prove a loop

Does a loop clear every slot of a buffer, or can it miss the last one? A test
answers that for the lengths you try. This page shows how to prove it for any
length, how to read a failure, and which loops the prover can handle without
your help.

For optimized C# loops that [count matching elements](#counting-matching-elements),
[search a dictionary](#dictionary-lookups-in-a-loop) or
[merge or compact sorted arrays](#merging-and-compacting-sorted-arrays),
try a separate spec first. The prover can often work out what stays true
on each iteration and check it against the loop.

For simple arithmetic, start with [a result spec](#counting-two-items-per-row).
For a walkthrough of a broken loop with a written invariant, see
[Prove a loop for every length](../how-to/prove-a-loop.md).

Use the tabs to compare the loop and its spec in C# and F#. The prover
recognizes patterns in compiled code. Where a section describes C# inference,
the F# tab illustrates the algorithm. Check the verdict for your build before
relying on the same inference. Enable `<Nullable>enable</Nullable>` in the
project for examples that take non-null arrays or strings. Define
`CONTRACTS_FULL` to keep the contract calls in the build.

The F# versions of `includesKnownHit`, `characterSlots`, `findsPair` and
`countsExactly` timed out in a 25-second check with DotNetProve 0.1.27.
Their proofs remain open. The inference results for those loops are for C#.

## Counting two items per row

Three rows with two items each should give six items.
The [app](../../examples/count/Program.fs) calls `Solution.countPairs 3`.
The [proof](../../examples/count/Proof.fs) calls the same function with
an arbitrary integer. Negative inputs give zero rows. Here are the two
modules together. Only [Solution.fs](../../examples/count/Solution.fs)
is needed by the app.

```csharp
static long CountPairs(int n)
{
    long total = 0;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < 2; j++)
            total++;
    return total;
}

[Prove, NoThrow, NoOverflow]
static bool TwoPerRow(int n) => CountPairs(n) == 2L * Math.Max(0, n);
```

<div class="fs-alt"></div>

```fsharp
module Solution =
    let countPairs (n: int) =
        let mutable total = 0L
        let mutable i = 0
        while i < n do
            let mutable j = 0
            while j < 2 do
                total <- total + 1L
                j <- j + 1
            i <- i + 1
        total

module Proof =
    [<Prove; NoThrow; NoOverflow>]
    let twoPerRow (n: int) =
        Solution.countPairs n = 2L * int64 (max 0 n)
```

The prover follows that call into the compiled solution. Each trip through
the inner loop adds one to both `j` and `total`. It proposes that the total
is the value at the start of the row plus `j`. At the end of the row,
`j = 2`. So after `i` complete rows, the expected total is `2 * i`. The prover checks both facts on entry and after each loop body.
It also checks that the number of steps left decreases.

| Point in the run | Complete rows `i` | Items in this row `j` | Total |
| --- | --- | --- | --- |
| Start of the second row | 1 | 0 | 2 |
| Halfway through it | 1 | 1 | 3 |
| End of the inner loop | 1 | 2 | 4 |
| Start of the third row | 2 | 0 | 4 |

Try the [example project](../../examples/count/Count.fsproj) from the
repository root with the .NET 10 SDK and Z3 on PATH or in `Z3`.

```sh
dotnet run --project examples/count -c Release
dotnet build examples/count -c Proof
dotnet run --project src/DotNetProve -c Release -- examples/count/bin/Proof/net10.0/Count.dll --widths 32,64 --require-unconditional
```

The app prints 3 and 6. The proof build checks `endsAtN` and `twoPerRow`.
Change `total + 1L` to `total + 2L` and rebuild. One row now gives four
items, breaking the claim. Renaming `j` to `column` leaves the proof intact.

This inference handles optimized zero-based signed 32-bit counters with a
strict upper bound and a unit increment. The body can add or subtract
constants from signed 32-bit or 64-bit locals. The bound can be a
literal or an integer argument.

### Counting rows of a caller-supplied width

If a caller chooses the number of columns, each completed row adds
`columns` cells when that number is positive. A zero or negative bound
means the corresponding loop makes no visits.

```csharp
static long Cells(int rows, int columns)
{
    long count = 0;
    for (int row = 0; row < rows; row++)
        for (int column = 0; column < columns; column++)
            count++;
    return count;
}

[Prove, NoThrow, NoOverflow]
static bool RectangleSize(int rows, int columns) =>
    Cells(rows, columns) == (rows <= 0 || columns <= 0 ? 0L : (long)rows * columns);
```

<div class="fs-alt"></div>

```fsharp
let cells (rows: int) (columns: int) =
    let mutable count = 0L
    let mutable row = 0
    while row < rows do
        let mutable column = 0
        while column < columns do
            count <- count + 1L
            column <- column + 1
        row <- row + 1
    count

[<Prove; NoThrow; NoOverflow>]
let rectangleSize (rows: int) (columns: int) =
    cells rows columns =
        (if rows <= 0 || columns <= 0 then 0L else int64 rows * int64 columns)
```

After two rows of three columns, the total is six. Change `count++`
to `count += 2` and the same input gives twelve. The proof checks the
actual increment and both loop bounds. The cast to `long` happens
before multiplication, so even the largest positive dimensions fit.

A Boolean argument can choose between two constant updates or determine
whether a whole inner loop runs. The [F# example](../../tests/fsharp/CounterComposition.fs)
counts each cell only when counting is enabled. The
[C# tests](../../tests/csharp/CounterComposition.cs) also put a nested
counter between a queue fill and a drain. These loops need no annotations
in the implementation. A condition that changes with the current cell
falls outside this counter inference.

For a data-dependent update, try a separate result spec first. If inference
needs help and you maintain the implementation, you can write a short
`Prove.Invariant` inside the loop. The [counted loop](#counted-loops)
below shows when the prover can supply the range and termination check.
The LeetCode examples keep all proof code in separate files.

## Compare a loop with a reference table

In [Min Cost Climbing Stairs](../leetcode/min-cost-climbing-stairs.md)
the [solution](../../examples/algorithms/ClimbingCost/Solution.fs) remembers
two costs. The [spec](../../examples/algorithms/ClimbingCost/Proof.fs)
describes the cheapest cost of reaching every landing. Only the spec
receives the table. Here are both files together. The last line calls
the ordinary method.

```csharp
using System.Diagnostics.Contracts;

public class Solution
{
    public int MinCostClimbingStairs(int[] cost)
    {
        int a = 0, b = 0;
        for (int i = 2; i <= cost.Length; i++)
        {
            int next = Math.Min(a + cost[i - 2], b + cost[i - 1]);
            a = b;
            b = next;
        }
        return b;
    }
}

static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool LastJump(int[] cost, int[] best)
    {
        Prove.Assume(2 <= cost.Length && cost.Length <= 1000);
        Prove.Assume(Contract.ForAll(0, cost.Length, i => 0 <= cost[i] && cost[i] <= 999));
        Prove.Assume(best.Length == cost.Length + 1 && best[0] == 0 && best[1] == 0);
        Prove.Assume(Contract.ForAll(0, best.Length, i => 0 <= best[i] && best[i] <= 999000));
        Prove.Assume(Contract.ForAll(2, best.Length, i =>
            best[i] == Math.Min(best[i - 1] + cost[i - 1], best[i - 2] + cost[i - 2])));
        return new Solution().MinCostClimbingStairs(cost) == best[cost.Length];
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

type Solution() =
    /// Only the two possible predecessors matter for the next landing.
    member _.MinCostClimbingStairs(cost: int[]) =
        let mutable a = 0
        let mutable b = 0
        let mutable i = 2
        while i <= cost.Length do
            let next = min (a + cost[i - 2]) (b + cost[i - 1])
            a <- b
            b <- next
            i <- i + 1
        b

[<Prove; NoThrow; NoOverflow>]
let LastJump (cost: int[]) (best: int[]) =
    Prove.Assume(2 <= cost.Length && cost.Length <= 1000)
    Prove.Assume(Contract.ForAll(0, cost.Length, fun i -> 0 <= cost[i] && cost[i] <= 999))
    Prove.Assume(best.Length = cost.Length + 1 && best[0] = 0 && best[1] = 0)
    Prove.Assume(Contract.ForAll(0, best.Length, fun i -> 0 <= best[i] && best[i] <= 999000))
    Prove.Assume(Contract.ForAll(2, best.Length, fun i ->
        best[i] = min (best[i - 1] + cost[i - 1]) (best[i - 2] + cost[i - 2])))
    Solution().MinCostClimbingStairs(cost) = best[cost.Length]
```

For costs of 10, 15 and 20, the two starting positions are free. Reaching
landing 2 costs the smaller of 10 and 15. Reaching landing 3 costs the
smaller of 15 and 10 + 20.

| Next landing | Two costs in the solution | Corresponding table entries |
| --- | --- | --- |
| 2 | 0, 0 | `best[0]`, `best[1]` |
| 3 | 0, 10 | `best[1]`, `best[2]` |
| Exit | 10, 15 | `best[2]`, `best[3]` |

The prover tries this correspondence for an arbitrary landing. It checks
the initial values, executes one iteration and checks that the two values
now match the next pair. That connects the final return to the last
table entry. The proof never needs to name either local.

The table must exist for every allowed input. Give it starting values
and a rule that determines every later entry. Justify any extra bounds.
For example, even paying for all 1,000 stairs costs at most 999,000.
An inconsistent table could exclude valid inputs.

For an optimized forward scan with a unit increment, the prover can try
one table for a sliding window or one per running value. It tries tables
in parameter order. It checks each proposed equality, including when
arrays share storage. A mismatch can leave the proof open. A short
replay from the start can also show a concrete wrong result.

## Tracking a surviving entry

Consider a log where a negative number undoes the last entry. After
`[7, -1, 9]`, the first slot holds 9. The log has used the same slot twice.
An assertion that the first value stays there would fail.

The [spec for this log](../../tests/csharp/Loops.cs) gives the live size
after each step in a separate array. It starts at zero, grows by one for
an entry and shrinks by one for an undo. The sizes are `[0, 1, 0, 1]`
in this example. Requiring nonnegative sizes rules out an undo on an
empty log. Every valid input determines exactly one such table.

Pick an arbitrary input position `p`. Its slot is `sizes[p]`, the size
just before the operation. Once the loop passes `p`, one of two things
must hold.

- Some later size is at most `sizes[p]`. The operation either removed
  an entry itself or its slot was later released.
- The slot is still live and contains the original value at `p`.

The prover checks the size and these alternatives against the actual
writes. When the size drops, the new size can serve as the witness
for the first alternative. The same reasoning applies to a string
copied into a character buffer in
[Removing Stars](../leetcode/removing-stars-from-a-string.md).

## Counted loops

Start with an optimized C# build. For a loop like this one, try the ordinary
implementation first.

```csharp
for (int i = 0; i < candies.Length; i++)
    result[i] = candies[i] + extraCandies >= most;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Loop body inside the candy example"
let mutable i = 0
while i < candies.Length do
    result[i] <- candies[i] + extraCandies >= most
    i <- i + 1
```

In [Kids With Candies](../leetcode/kids-with-the-greatest-number-of-candies.md),
the prover infers that every earlier flag equals the comparison at that
index. It checks the empty prefix, runs the actual assignment and proves
the prefix grows by one. The caller still needs a specification to say
which comparison is correct.

This works for simple straight-line assignments from an `int[]` argument
to an equal-length `bool[]` or `int[]`, including loads of the current input,
integer addition, subtraction and comparisons. It also covers filling a new or
existing `int[]` with a constant, an integer argument or an expression of the index. For a fresh integer array, the
loop can also use its own output length and read reflected input indices.
When a loop starts at one and reads an earlier result, the prover tries
to preserve slot zero and bound each completed value by its index.
[Counting Bits](../leetcode/counting-bits.md) uses this bound
to rule out overflow.

For a search such as `while i < flags.Length && flags[i] do`, the prover
can check that all earlier flags are set. A search may also store a
stopping value before entering the loop. In
[Number of Recent Calls](../leetcode/number-of-recent-calls.md)
the verifier checks that the new timestamp stops the search and every
earlier discarded timestamp lies outside the window.

For a local `char[]`, a loop over `output.Length` can choose which string
to read on each branch. Every path should assign `output[i]`. The prover
follows the alternatives for an earlier index and checks the resulting
prefix rule against the actual stores. See
[Merge Strings Alternately](../leetcode/merge-strings-alternately.md#infer-the-completed-prefix)
for an example that also checks the string built from the buffer.

For a loop with a written invariant, the prover can still derive the
routine facts. In a zero-based `int` loop with `i < limit` and `i++`, keep
the property specific to the algorithm. For example, the reference
table in [House Robber](../leetcode/house-robber.md#check-the-loop)
checks that each entry equals a legal choice.

- For a nonnegative bound the inferred range is `0 <= i && i <= limit`.
  At exit the index can equal the bound. A negative bound gives an empty
  loop with index zero.
- The remaining distance is calculated in 64 bits. Every path back to
  the test must decrease it. Adding `i--` inside the loop cancels the
  increment and fails this check.
- Simple limits include constants, scalar locals and arguments, array
  lengths and string lengths. A compound guard, a different stride or a
  counter lifted into a closure can require explicit annotations.
  An explicit `Prove.Decreases` selects the manual form below.

For a local `int` tested with `while (remaining > 0)`, the counter itself
can serve as the measure. DotNetProve also checks that it stays at or
below its value on entry. Each path back to the test must reduce it,
even when different branches choose different steps.

In [House Robber](../leetcode/house-robber.md#find-a-legal-winner), skipping
a house moves back one position and taking it moves back two. From one
remaining house the second choice reaches `-1`. The guard guarantees a
positive counter when the body runs. Supply the lower bound needed at
exit, in this case `Prove.Invariant(-1 <= left)`. A step of zero on any
reachable path fails the progress check.

### Adding up the index

A loop that adds the index, or a multiple of it plus a constant, needs no invariant.
The prover compares the running total with the closed formula. From
[SeriesLoops.cs](../../tests/csharp/SeriesLoops.cs) and
[Loops.fs](../../tests/fsharp/Loops.fs):

```csharp
[Prove] static bool UpTo(int n)
{
    Requires(n >= 0 && n <= 1000);
    int sum = 0;
    for (int i = 1; i <= n; i++) sum += i;
    return sum == n * (n + 1) / 2;
}
```

<div class="fs-alt"></div>

```fsharp
[<Prove>]
let indexSum (n: int) =
    Prove.Assume(n >= 0 && n <= 1000)
    let mutable sum = 0
    let mutable i = 1
    while i <= n do
        sum <- sum + i
        i <- i + 1
    sum = n * (n + 1) / 2
```

With `i < n` instead, the same claim fails. For `n` equal to 1 the sum is 0 and the
formula gives 1. The loop must start at a constant, advance by one and compare the
index with `<` or `<=`. With `i <= n`, rule out `int.MaxValue`. The index wraps there
and the loop never ends, so the check is skipped. In F#, use `while`. The code that
`for i in 1 .. n do` produces isn't recognized for these sums.

## Calling a helper for each element

Suppose a billing loop adds five cents to every amount. Extracting the
calculation into `ApplyFee` can leave both the loop and its proof unchanged
apart from the call. The loop builds the array. A separate spec checks
the length, each bill and the promise to leave the input alone.

```csharp
[NoThrow, NoOverflow]
static int ApplyFee(int amount)
{
    Contract.Requires(0 <= amount && amount <= 1_000_000);
    Contract.Ensures(Contract.Result<int>() == amount + 5);
    return amount + 5;
}

static int[] Bill(int[] amounts)
{
    var result = new int[amounts.Length];
    for (int i = 0; i < amounts.Length; i++)
        result[i] = ApplyFee(amounts[i]);
    return result;
}

[Prove, NoThrow, NoOverflow]
static bool EachBill(int[] amounts)
{
    Prove.Assume(amounts.Length <= 100_000);
    Prove.Assume(Contract.ForAll(0, amounts.Length, i => 0 <= amounts[i] && amounts[i] <= 1_000_000));
    Prove.Modifies(amounts, 0, 0);
    var result = Bill(amounts);
    return result.Length == amounts.Length &&
        Contract.ForAll(0, amounts.Length, i => result[i] == amounts[i] + 5);
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<NoThrow; NoOverflow>]
let applyFee (amount: int) =
    Contract.Requires(0 <= amount && amount <= 1000000)
    Contract.Ensures(Contract.Result<int>() = amount + 5)
    amount + 5

let bill (amounts: int[]) =
    let result = Array.zeroCreate<int> amounts.Length
    let mutable i = 0
    while i < amounts.Length do
        result[i] <- applyFee amounts[i]
        i <- i + 1
    result

[<Prove; NoThrow; NoOverflow>]
let eachBill (amounts: int[]) =
    Prove.Assume(amounts.Length <= 100000)
    Prove.Assume(Contract.ForAll(0, amounts.Length, fun i -> 0 <= amounts[i] && amounts[i] <= 1000000))
    Prove.Modifies(amounts, 0, 0)
    let result = bill amounts
    result.Length = amounts.Length &&
        Contract.ForAll(0, amounts.Length, fun i -> result[i] = amounts[i] + 5)
```

For example, after two iterations the prover needs to know that slots
zero and one each contain their own input plus five. It reads the
helper's `Ensures` with `Result` standing for the corresponding output
slot. It checks that the next call meets `Requires` and that storing its
result extends this rule by one slot. It also checks the helper separately.

Try changing just the helper body to `return amount + 6;`. Its
`Ensures` fails and the caller loses its proof. A different problem
arises if the helper promises only `Result >= amount`. That permits many
fees. A short replay can confirm a real failure, but a successful replay
cannot prove the exact fee. An inconclusive result leaves the claim open.

This inference covers direct calls to simple static helpers in the same
module with `int` parameters, arithmetic, comparisons and forward branches.
A helper without a contract can return an `int` or `bool`. For an `int`
helper with a result contract, store its return value directly. Avoid
helpers that access mutable state.

### When a lambda captures the arrays

You can also put the loop and the result check in the same method.
For example, this spec flags every value above a limit.

```csharp
[Prove, NoThrow]
static bool CapturedFlags(int[] values, int limit)
{
    Prove.Assume(values.Length <= 100_000);
    var flags = new bool[values.Length];
    for (int i = 0; i < values.Length; i++)
        flags[i] = values[i] > limit;
    return Contract.ForAll(0, values.Length, i => flags[i] == (values[i] > limit));
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<Prove; NoThrow>]
let capturedFlags (values: int[]) (limit: int) =
    Prove.Assume(values.Length <= 100_000)
    let flags = Array.zeroCreate<bool> values.Length
    let mutable i = 0
    while i < values.Length do
        flags[i] <- values[i] > limit
        i <- i + 1
    Contract.ForAll(0, values.Length, fun i -> flags[i] = (values[i] > limit))
```

The lambda uses `values`, `flags` and `limit` from the enclosing method.
C# can store all three in fields of a compiler-generated object. The
verifier follows those fields to the original values. If two variables
refer to the same array, a write through either one still has to respect
`Prove.Modifies`.

The loop can update array elements. Assigning a new array to the same
captured variable a second time is unsupported. Keep the counter local
to the loop. Compare the billing examples with and without a separate
loop method in [C#](../../tests/csharp/MapHelpers.cs) and
[F#](../../tests/fsharp/MapHelpers.fs).

## Rolling prefix totals

Some algorithms only need the last one or two values of a longer
calculation. You can check the constant-space implementation against a
reference table built in the spec. For example, imagine two lanes that
accumulate the bitwise XOR of alternating items.

```csharp
static int LastLane(int[] input)
{
    int older = 0, current = 0;
    for (int i = 0; i < input.Length; i++)
    {
        int next = older ^ input[i];
        older = current;
        current = next;
    }
    return current;
}
```

<div class="fs-alt"></div>

```fsharp
let lastLane (input: int[]) =
    let mutable older = 0
    let mutable current = 0
    for i = 0 to input.Length - 1 do
        let next = older ^^^ input[i]
        older <- current
        current <- next
    current
```

In the [complete example](../../tests/csharp/RollingPrefix.cs), a separate
helper returns a fresh table with two initial zeroes. Its loop proves
`lane[k + 2] == (lane[k] ^ input[k])` for every completed index. Build
that table first and compare the implementation with its final entry.

```csharp
var lane = Lanes(input);
return LastLane(input) == lane[input.Length + 1];
```

<div class="fs-alt"></div>

```fsharp no-check reason="Inside the lane comparison spec"
let lane = lanes input
lastLane input = lane[input.Length + 1]
```

The assignments suggest `older == lane[i]` and `current == lane[i + 1]`.
DotNetProve checks the initial values, every table index and the next
pair of values after executing the real update. A one-variable sum uses
just `total == prefix[i]` with one initial zero. The same reasoning
works for the two payouts in [House Robber](../leetcode/house-robber.md#check-the-loop).

Try this with an optimized C# helper taking one `int[]` and returning a
fresh `int[]` from a checked loop. Keep both arrays unchanged between
calls. The implementation should scan the same input from zero, shift
the integer locals and return the last one. If the update breaks the
proposed relation, DotNetProve can replay up to three iterations from
entry to look for a failing return or assertion. This retry can only
produce a counterexample. A proof still needs induction over the full
input domain.

A counter can also keep a Boolean recording whether the preceding
iteration increased it. With two leading zeroes, the checker tries
`count == table[i + 1]` and `previous == (table[i] < table[i + 1])`.
It checks both relationships and the bound `0 <= count && count <= i`
on entry and after every update. The method can return a comparison
with the final count. See [Can Place Flowers](../leetcode/can-place-flowers.md#can-we-actually-place-that-many)
and the [sample detector](../../tests/csharp/RollingPrefix.cs) that
ignores one sample after a detection.

## In-place run encoding

When a scan overwrites its input, compute the expected values **before**
calling it. For a `char[]`, choose the start and exclusive end of any
maximal run of equal characters. Choose a position in that run's output.
Call a C# helper of the form `char Expected(char[] text, int start, int end,
int position)` to predict the character at that position.

Count the output slots up to a boundary with a separate read-only loop.

```csharp
static int Size(char[] chars, int end)
{
    int used = 0, start = 0;
    for (int i = 0; i < end; i++)
    {
        if (i + 1 < chars.Length && chars[i] == chars[i + 1]) continue;
        used += Width(i - start + 1);
        start = i + 1;
    }
    return used;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the run width helper"
let size (chars: char[]) stop =
    let mutable used = 0
    let mutable start = 0
    for i = 0 to stop - 1 do
        if i + 1 >= chars.Length || chars[i] <> chars[i + 1] then
            used <- used + width (i - start + 1)
            start <- i + 1
    used
```

The prover recognizes a width helper that selects constant sizes by
comparing a run length with integer constants using `==` and `<`.
For example, `n == 1 ? 1 : 2` allows a symbol followed by a repeat marker.
At each input boundary, the scan remembers where the open run began and
how many slots the completed runs use. The proof checks both updates
against the C# loop.

A forward writer using the same input must keep the unread suffix intact,
agree with the count and preserve the selected character after writing it.
This works for encodings that never expand a run. See
[String Compression](../leetcode/string-compression.md) for decimal counts
and [the repeat marker tests](../../tests/csharp/RunScans.cs) for a
different encoding.

## Running products

To check a table where slot `k` holds the product **before** index `k`,
compute one expected value with a separate C# loop.

```csharp
static int Before(int[] values, int stop)
{
    int total = 1;
    for (int i = 0; i < stop; i++)
        total = unchecked(total * values[i]);
    return total;
}
```

<div class="fs-alt"></div>

```fsharp
let before (values: int[]) stop =
    let mutable total = 1
    for i = 0 to stop - 1 do
        total <- total * values[i]
    total
```

Choose any valid `k` in the proof. Call `Before(values, k)` first,
then compare it with the table at `k`. In an optimized build, the prover
can follow this slot through a forward scan that saves the running
product before multiplying. It checks the initial one, the update,
the write range and the distance to the end.

For a product from `start` onward, begin at `values.Length` and decrement
the cursor **before** reading each factor. The same slot can be checked
through a backward pass that multiplies it by the product to its right.
Changing the input between scans invalidates the connection.

See the [prefix table tests](../../tests/csharp/ProductScans.cs) and
[Product of Array Except Self](../leetcode/product-of-array-except-self.md).
These comparisons use 32-bit arithmetic. To justify an exact integer
answer, also check [when each product fits](integer-overflow.md#full-width-products).

## Signed prefix sums

A prefix table gives each boundary in a scan a name. Call
`Prove.PrefixSums(input)` before the solution in either language.
The helper checks the allocation length and each addition for overflow.
With older annotation files you can write an equivalent helper.

```csharp
static int[] PrefixSums(int[] input)
{
    var sums = new int[checked(input.Length + 1)];
    for (int i = 0; i < input.Length; i++)
        sums[i + 1] = checked(sums[i] + input[i]);
    return sums;
}
```

<div class="fs-alt"></div>

```fsharp
let prefixSums (input: int[]) =
    let sums = Array.zeroCreate<int> (Checked.(+) input.Length 1)
    for i = 0 to input.Length - 1 do
        sums[i + 1] <- Checked.(+) sums[i] input[i]
    sums
```

Slot zero is the empty sum. Slot `i` is the total before reading
`input[i]`, and the final slot holds the total of the whole input.
Keep both arrays unchanged while comparing the solution to this table.

For `[NoOverflow]`, give the real length and element bounds in the
spec. Integer literals in a `Contract.ForAll` over the input suggest
a bound on how fast the sum can grow. DotNetProve checks that bound
in both directions, along with the initial zero and every addition.
An unproved bound cannot establish safety. A custom helper with unchecked arithmetic can wrap if you omit the overflow check.

Two examples use the same helper in different ways.

- [Find the Highest Altitude](../leetcode/find-the-highest-altitude.md)
  checks that the result bounds every prefix sum and equals one of them. The guard
  `if (sum > best) best = sum;` suggests that the record covers every
  visited boundary and equals the sum at one of them. Reversing the
  comparison gives the corresponding minimum.
- [Find Pivot Index](../leetcode/find-pivot-index.md) starts with the
  total on the right. Removing item `i` leaves `sums[n] - sums[i + 1]`
  on the right and `sums[i]` on the left. Returning immediately on
  equality means that every earlier comparison failed. The prover checks
  this fact on the path that adds the item to the left and continues.

## Early returns in string searches

An early return tells you something about every iteration that reached
the next one. In an optimized C# loop over `text.Length` starting at zero,
try a read-only character comparison followed by an immediate return on
failure. The operands can choose between string reads. In
[Greatest Common Divisor of Strings](../leetcode/greatest-common-divisor-of-strings.md#recognize-a-repeating-block),
the first block reads from a prefix and later blocks read from the same
word. The prover follows the continuing branch for an arbitrary earlier
index and checks that all processed characters passed.

A descending search can use the caller's claim. Here `Find` returns
the position just after the last marker, or zero if the text has none.

```csharp
static int Find(string text)
{
    for (int end = text.Length; end > 0; end--)
        if (text[end - 1] == '#') return end;
    return 0;
}

[Prove, NoThrow, NoOverflow]
static bool IncludesKnownHit(string text, int d)
{
    Prove.Assume(0 < d && d <= text.Length && text[d - 1] == '#');
    return Find(text) >= d;
}
```

<div class="fs-alt"></div>

```fsharp
let find (text: string) =
    let mutable stop = text.Length
    while stop > 0 && text[stop - 1] <> '#' do
        stop <- stop - 1
    stop

[<Prove; NoThrow; NoOverflow>]
let includesKnownHit (text: string) d =
    Prove.Assume(0 < d && d <= text.Length && text[d - 1] = '#')
    find text >= d
```

The comparison suggests `end >= d`. The length bound proves it on entry.
At `end == d` the marker forces a return, so the loop can only decrement
when `end > d`. If you drop the marker assumption, `text = "x"` and
`d = 1` disprove the claim. To prove the full specification, also check
that every nonzero result points just past a real marker.

Try this for a read-only search with a single changing counter, a
positive guard and a step of minus one. The proof can compare a direct
integer result or the returned string's length with an integer input.
More complex comparisons, updates or exits may need a written invariant.

## Frequency tables

In optimized C#, try an ordinary helper that fills a fresh `int[]`.
For example, this loop gives each uppercase English letter its own slot.

```csharp
static void Tally(string text, int[] counts)
{
    for (int i = 0; i < text.Length; i++)
        counts[text[i] - 'A']++;
}
```

<div class="fs-alt"></div>

```fsharp
let tally (text: string) (counts: int[]) =
    for i = 0 to text.Length - 1 do
        let slot = int text[i] - int 'A'
        counts[slot] <- counts[slot] + 1
```

Describe what the table means in the caller's proof. The alphabet assumption
justifies every index. Without it, a lowercase letter could take the write
past the end of the array.

```csharp
static int[] ExpectedLetters(string input)
{
    var counts = new int[26];
    for (int i = 0; i < counts.Length; i++)
        counts[i] = input.AsSpan().Count((char)('A' + i));
    return counts;
}

[Prove, NoThrow, NoOverflow]
static bool CharacterSlots(string text)
{
    Prove.Assume(Contract.ForAll(0, text.Length, i => 'A' <= text[i] && text[i] <= 'Z'));
    var expected = ExpectedLetters(text);
    var counts = new int[26];
    Tally(text, counts);
    return Contract.ForAll(0, 26, k => counts[k] == expected[k]);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tally above"
open System
open System.Diagnostics.Contracts

let expectedLetters (input: string) =
    let counts = Array.zeroCreate<int> 26
    for i = 0 to counts.Length - 1 do
        counts[i] <- input.AsSpan().Count(char (int 'A' + i))
    counts

[<Prove; NoThrow; NoOverflow>]
let characterSlots (text: string) =
    Prove.Assume(Contract.ForAll(0, text.Length, fun i -> 'A' <= text[i] && text[i] <= 'Z'))
    let expected = expectedLetters text
    let counts = Array.zeroCreate<int> 26
    tally text counts
    Contract.ForAll(0, 26, fun k -> counts[k] = expected[k])
```

The reference loop visits each key and counts it over the whole input.
The solution visits each input element and increments one slot. Use a
constant first key and table size. For an `int[]` covering −1,000 through
1,000 allocate 2,001 slots and use `input.AsSpan().Count(-1000 + i)`.
DotNetProve checks that each completed reference slot holds its key's
count. The solution must also show that every input maps to a valid slot.

The inferred rule starts with an empty prefix and a zeroed table. Take
one arbitrary slot and process one more input. Its count must rise by
exactly one if the input belongs there and stay unchanged otherwise.
The prover checks the actual instructions against that rule, including
the index, the write and the progress of the loop.

- For a single value use `values.AsSpan().Count(value)` before calling a
  helper that increments an integer total on equality. In
  [Close Strings](../leetcode/determine-if-two-strings-are-close.md#check-both-answers)
  this counts how many letters occur a given number of times.
- [Unique Number of Occurrences](../leetcode/unique-number-of-occurrences.md#prove-both-possible-answers)
  checks whether all nonzero counts differ. An owner table stores the first
  slot plus one at each positive frequency. The prover checks that each
  claim points to a real slot and each earlier positive slot still owns its
  frequency.

Import `System` to use [span operations](../reference/arrays-and-spans.md#span-operations).
The automatic rules target zero-based unit steps, a separate zeroed table of constant
size, and direct indexing with an optional constant offset. Arbitrary
updates, prefilled tables and additional writes can need manual invariants.
The [regression checks](../../tests/csharp/Frequencies.cs) include a
double increment and an out-of-range write.

## Presence tables

When only membership matters, use a fresh Boolean array. In the proof,
choose an arbitrary key and compute `input.AsSpan().Count(key) > 0`
before the call. In the implementation, set the flag at the corresponding
slot. For keys from −1,000 through 1,000 the loop can look like this.

```csharp
var seen = new bool[2001];
for (int i = 0; i < input.Length; i++)
    seen[input[i] + 1000] = true;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Inside the presence table helper"
let seen = Array.zeroCreate<bool> 2001
for i = 0 to input.Length - 1 do
    seen[input[i] + 1000] <- true
```

The prover checks that a flag is set exactly when the corresponding key
has appeared in the processed prefix. Constrain the input values so every
write is in bounds. A count of two and a count of one both set the flag.

A second loop can filter positions through one or more flag arrays.
[Find the Difference of Two Arrays](../leetcode/find-the-difference-of-two-arrays.md)
uses two.

```csharp
var buffer = new int[2001];
int count = 0;
for (int i = 0; i < 2001; i++)
    if (include[i] && !exclude[i]) buffer[count++] = i - 1000;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the two presence tables"
let buffer = Array.zeroCreate<int> 2001
let mutable count = 0
for i = 0 to 2000 do
    if included[i] && not excluded[i] then
        buffer[count] <- i - 1000
        count <- count + 1
```

Before slot `i`, at most `i` entries have been emitted. A key occurs in
the populated prefix exactly when its slot has been visited and passes
every flag test. Each new key exceeds the previous one. Use
`Contract.Exists` to check membership and `Contract.ForAll` to check
neighboring entries in the returned row. These properties also hold when
no slot qualifies.

The [inference rules](../../src/DotNetProve/FlagScans.cs) recognize optimized
C# helpers with a zero-based unit step, constant translations and a local
destination array. For filtering, use a constant limit equal to the length
of each flag array and a direct append of the translated index. See the
[single-table tests](../../tests/array-limits/FlagScans.cs) for a scan without
an offset. Extra side effects or different control flow may need explicit
invariants.

## Ordered matches

When each available position may be used once, compare a greedy scan
with a dynamic program that records every reachable prefix. The
[Is Subsequence proof](../leetcode/is-subsequence.md#give-evidence-for-either-answer)
uses a slot for each prefix length, including zero. The same reasoning
applies to integer arrays. Suppose jobs must run in order and each slot
can hold one job up to its capacity.

```csharp
static bool[] Feasible(int[] jobs, int[] slots)
{
    var possible = new bool[jobs.Length];
    for (int j = 0; j < slots.Length; j++)
        for (int i = jobs.Length; i > 0; i--)
            if (jobs[i - 1] <= slots[j] && (i == 1 || possible[i - 2]))
                possible[i - 1] = true;
    return possible;
}

[Prove, NoThrow, NoOverflow]
static bool LongestJobPrefix(int[] jobs, int[] slots)
{
    var possible = Feasible(jobs, slots);
    int count = Schedule(jobs, slots);
    return (count == 0 || possible[count - 1]) &&
        (count == jobs.Length || !possible[count]);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the scheduling algorithm being checked"
let feasible (jobs: int[]) (slots: int[]) =
    let possible = Array.zeroCreate<bool> jobs.Length
    for j = 0 to slots.Length - 1 do
        for i = jobs.Length downto 1 do
            if jobs[i - 1] <= slots[j] && (i = 1 || possible[i - 2]) then
                possible[i - 1] <- true
    possible

[<Prove; NoThrow; NoOverflow>]
let longestJobPrefix (jobs: int[]) (slots: int[]) =
    let possible = feasible jobs slots
    let count = schedule jobs slots
    (count = 0 || possible[count - 1]) &&
    (count = jobs.Length || not possible[count])
```

Here slot `k` represents **k + 1 jobs**. Leaving the empty prefix implicit
avoids allocating an extra element even for a maximum-length input.
The first job needs only a slot that fits. Each later job also needs
the preceding jobs to fit in earlier slots. Counting down ensures that
we read the previous row when we test that condition.

With jobs `[4, 3, 1]` and slots `[2, 5, 1]`, the final table is
`[true, false, false]`. The last slot can hold the third job, but
skipping the second would break the prefix requirement. See the
[complete example](../../tests/csharp/PrefixMatches.cs) for the greedy scan.

For inference, compute the table first in a two-argument C# helper.
Use a zero-based outer loop over the available items and a descending
inner loop from the number of requirements to one. Compare the required
item directly with the available item before checking the previous flag.
Then scan the same inputs with a single matched counter, checking for
completion before indexing. Use one symbolic table per proof.

The [inference code](../../src/DotNetProve/PrefixMatches.cs) proposes a
boundary between true and false entries. In the middle of an update,
prefix lengths above the cursor already describe the new row. The rest
still describe the previous row. DotNetProve checks initialization,
preservation and progress against the compiled loops. A short retry
executes the actual table and greedy scan from entry to confirm a
counterexample.

## Stable in-place compaction

[Move Zeroes](../leetcode/move-zeroes.md#count-earlier-nonzero-values)
packs the entries other than a chosen value at the front of an integer
array and fills the rest with that value. Stability means a surviving
entry has exactly as many predecessors as there were earlier survivors.

Use `values.AsSpan(0, k).Count(skip)` in the spec to count entries
equal to `skip` at indices strictly below `k`. Zero gives an empty
prefix and `values.Length` gives the whole array. The prover checks
that the end lies between those bounds. The span views the original array.
Save the integer result before a write changes the data.

For any valid position `k`, save the original element and calculate
`rank = k - values.AsSpan(0, k).Count(skip)` before calling the
method. Check each surviving element at its rank. A separate check
must cover the suffix beginning at
`values.Length - values.AsSpan().Count(skip)`, also calculated
before the call.

The [inference rule](../../src/DotNetProve/FrequencyLoops.cs) targets
a zero-based, unit-step scan of an `int[]` argument with a second cursor
that advances after each retained value. It checks the cursor bounds,
the count of survivors, the gap, the selected destination and the
unchanged unread suffix. The remaining distance to the array end supplies
the termination measure. Extra cursors, calls inside the loop or more
general filters can still require explicit invariants.

## Annotate a simple loop

This loop sets every element of an array to zero:

```csharp
public static void ClearLoop(int[] a)
{
    Contract.Ensures(Contract.ForAll(0, a.Length, k => a[k] == 0));
    for (int i = 0; i < a.Length; i++)
    {
        Prove.Invariant(0 <= i && i <= a.Length);
        Prove.Invariant(Contract.ForAll(0, i, k => a[k] == 0));
        Prove.Decreases((long)a.Length - i);
        a[i] = 0;
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let clearLoop (a: int[]) =
    Contract.Ensures(Contract.ForAll(0, a.Length, fun k -> a.[k] = 0))
    let mutable i = 0
    while i < a.Length do
        Prove.Invariant(0 <= i && i <= a.Length)
        Prove.Invariant(Contract.ForAll(0, i, fun k -> a.[k] = 0))
        Prove.Decreases(int64 a.Length - int64 i)
        a.[i] <- 0
        i <- i + 1
```

`Contract.ForAll(0, a.Length, k => a[k] == 0)` means "for every index `k` from 0
up to, but not including, `a.Length`, the element `a[k]` is zero." The
[array page](arrays.md#quantifiers) covers it in more depth.

Two kinds of line are new:

- `Prove.Invariant` states a fact that is true **every time the loop condition is
  about to be tested**. Such a fact is called a **loop invariant**.
- `Prove.Decreases` names a whole number that gets smaller with each iteration.
  It's called the **measure**, and it shows that the loop ends.

Put them first in the body of a `while` or `for` loop, in C# or F#. In the
manual form, write one or more invariants followed by the measure.
Although they sit inside the body, the
invariants describe the state before the condition is tested, even for an empty
array whose body never runs.

A read-only test can use short-circuit alternatives, for example
`i < a.Length && (a[i] == 0 || a[i] == 1)`. Each successful branch must
enter at the first annotation.

### Follow one array through the loop

Take the array `[7, 8, 9]`. Each row shows the moment just before `i < a.Length`
is tested:

| `i` | Array | Second invariant: the first `i` elements are zero | Measure |
| --- | --- | --- | --- |
| 0 | `[7, 8, 9]` | True, because there are no elements to check yet | 3 |
| 1 | `[0, 8, 9]` | `a[0]` is zero | 2 |
| 2 | `[0, 0, 9]` | `a[0]` and `a[1]` are zero | 1 |
| 3 | `[0, 0, 0]` | All three are zero | 0 |

In the last row the condition `3 < 3` is false and the loop ends. That is why the
first invariant allows `i == a.Length`: the loop exits with that value. The second
invariant now covers the whole array, which is what `Ensures` promises.

### Why this covers every length

The prover doesn't run the loop three times or three thousand times. It uses
**induction**: show that the invariants hold at the start, then show that one more
iteration can't break them. If both are true, they hold after any number of
iterations.

### Run the examples

You need a clone of the repository, the .NET 10 SDK and the Z3 solver. See
[Run from source](../cli.md#run-from-source). From the repository root:

```sh
dotnet build tests/csharp -c Release
dotnet run -c Release --project src/DotNetProve -- \
  tests/csharp/bin/Release/net10.0/Specs.dll --only ClearLoop
```

`--only ClearLoop` checks the method with that name and leaves out the rest.
Times will vary.

```text
ok   ClearLoop (nint 64): proved [393 ms]
```

You can run the other examples from `tests/csharp` on this page the same way.
Those marked `ProveFails` print `ok` followed by `fails, as it must`, because a
failure is the expected result.

## What must hold after one iteration?

The prover makes four checks. Each has its own message when it fails:

| The check | Message when it fails |
| --- | --- |
| The invariants hold when the loop is first reached. | `loop invariant fails on entry` |
| After any iteration that starts with the invariants true, they're true again. | `loop invariant is not preserved` |
| When the condition holds, the measure is zero or more. | `negative loop measure` |
| Each iteration makes the measure strictly smaller. | `loop measure does not decrease` |

For the last three, the prover considers an arbitrary state in which the
invariants hold. It knows nothing else about how the loop got there, apart from
the [facts it works out itself](#what-the-prover-remembers-between-iterations).
The checks apply to every path back to the condition, including `continue`.

The measure is a signed 64-bit integer. If you leave it out and the prover
cannot [infer it](#counted-loops), the check is skipped with
`a loop invariant without Prove.Decreases`.

The code after the loop can use what is known at the exit it came from:

- When the condition became false, the invariants hold and the condition doesn't.
- After a `break` or `return`, the facts are those of the path that led there.

### When an invariant is too weak

A correct loop can still fail its check. This one counts to `n`, but its
invariant says nothing about `total`:

```csharp
[ProveFails("returns false")]
static bool WeakInvariant(int n)
{
    Prove.Assume(n == 5);
    int i = 0, total = 0;
    while (i < n)
    {
        Prove.Invariant(i >= 0 && i <= n);
        Prove.Decreases((long)n - i);
        total++;
        i++;
    }
    return total == n;
}
```

<div class="fs-alt"></div>

```fsharp
[<ProveFails("returns false")>]
let weakInvariant (n: int) =
    Prove.Assume((n = 5))
    let mutable i = 0
    let mutable total = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        total <- total + 1
        i <- i + 1
    total = n
```

```text
returns false at LoopExits::WeakInvariant when n = 5 (0x5),
loop IL_0034 local 1 = -6 (under invariant), loop IL_0034 local 0 = 5 (under invariant)
```

The report refers to local variables by number. Here `local 0` is `i` and
`local 1` is `total`. It says that the loop could end with `i = 5` and
`total = -6`. The real program never does that. But the prover knows only what
the invariant says, and the invariant allows any `total`.

So a failure marked `under invariant` can describe a state that never occurs,
allowed only because an invariant is too weak. The fix is to say how `total`
relates to `i`. The spec `Lockstep` has the same loop with one more line. It's
proved, for every `n` from zero up:

```csharp
Prove.Invariant(0 <= i && i <= n);
Prove.Invariant(total == i);
```

<div class="fs-alt"></div>

```fsharp no-check reason="Replacement invariants in weakInvariant"
Prove.Invariant(0 <= i && i <= n)
Prove.Invariant(total = i)
```

Compare `WeakInvariant` and `Lockstep` in the [C# tests](../../tests/csharp/Loops.cs).

If a report says `memory (under invariant)`, look at the array or object contents
with care. The contents shown are the original inputs. The loop may see different
contents, as long as its invariants allow them.

## F# loop annotations

An optimized F# `while` loop can use the same counted-loop inference as C#.
For example, [Kids With Candies](../../examples/algorithms/KidsWithCandies/Solution.fs)
fills one slot per iteration after computing the original maximum `most`.

```csharp
static bool[] Flags(int[] candies, int extra, int most)
{
    var result = new bool[candies.Length];
    int i = 0;
    while (i < candies.Length)
    {
        result[i] = candies[i] + extra >= most;
        i++;
    }
    return result;
}
```

<div class="fs-alt"></div>

```fsharp
let flags (candies: int[]) (extra: int) (most: int) =
    let result = Array.zeroCreate<bool> candies.Length
    let mutable i = 0
    while i < candies.Length do
        result[i] <- candies[i] + extra >= most
        i <- i + 1
    result
```

The [proof](../../examples/algorithms/KidsWithCandies/Proof.fs) describes the
whole output. The prover proposes the property for the prefix already written
and checks that each assignment preserves it. When a loop also has a search
flag, as in [Increasing Triplet](../../examples/algorithms/IncreasingTriplet/Solution.fs),
changing the flag must make the actual test exit. The result on that path
still has to satisfy the caller's claim.

For a zero-based unit increment or a countdown toward zero, try writing
only the algorithm-specific invariants. If the compiler emits an unsupported
test, supply `Prove.Decreases` explicitly and inspect the verdict.

You can also annotate loops over inclusive
integer ranges, with `to` and `downto`. This example counts the iterations,
including the case where `n` is zero:

```csharp
[Prove]
static bool CountDown(int n)
{
    Prove.Assume(n >= 0);
    int total = 0;
    for (int i = n; i >= 1; i--)
    {
        Prove.Invariant(0 <= i && i <= n && total == n - i);
        Prove.Decreases((long)i);
        total++;
    }
    return total == n;
}
```

<div class="fs-alt"></div>

```fsharp
[<Prove>]
let countDown (n: int) =
    Prove.Assume(n >= 0)
    let mutable total = 0
    for i = n downto 1 do
        Prove.Invariant(1 <= i && i <= n && total = n - i)
        Prove.Decreases(int64 i)
        total <- total + 1
    total = n
```

Take `n = 3`. The body runs with `i` equal to 3, 2 and 1, and `total` starts each
iteration at 0, 1 and 2. Each time, `total = n - i`.

Notice that the invariant says `1 <= i`, with no room for `i = 0`. That depends on
how F# compiles the loop, and there are two forms:

| Form | When the invariants must hold |
| --- | --- |
| F# emits a separate check for an empty range and a final equality test, as in the example above. | At each entry to the body. An empty range skips the body. |
| F# emits a test before each iteration, as in the C# example. Optimized ranges such as `for i in 0 .. a.Length - 1 do` can use this form. | Before each test, including the last one. Include the exit index in the invariant, as in `i <= a.Length`. |

In the first form, the last iteration can exit even if the index wraps around at
an integer limit, such as a range that ends at `Int32.MaxValue`.

The [F# tests](../../tests/fsharp/Loops.fs) include these ranges and the array
proof with a mutable index.

## Reusing one row in nested loops

[Unique Paths](../leetcode/unique-paths.md) counts routes across
a board. You can move right or down. Every cell gets the sum of its left
and upper neighbors. The [F# implementation](../../examples/algorithms/UniquePaths/Solution.fs)
keeps just one row. The [separate spec](../../examples/algorithms/UniquePaths/Proof.fs)
describes the whole board.

On a three-by-three board, the buffer contains `[1, 2, 3]` after the
second row. Here is how the last row replaces it.

| Next column, counting from zero | Buffer | Already on the last row | Still on the previous row |
| --- | --- | --- | --- |
| 1 | `[1, 2, 3]` | `[1]` | `[2, 3]` |
| 2 | `[1, 3, 3]` | `[1, 3]` | `[3]` |
| End | `[1, 3, 6]` | `[1, 3, 6]` | Empty |

At column 2, the two threes come from different rows. The left three
is the new value. The right three is the old value from above. The
verifier checks this split for an arbitrary column. When the inner loop
finishes, every cell belongs to the new row. That establishes the outer
loop's invariant for the next iteration. The verifier checks progress
in both loops and compares the returned value to the final table entry.

For this inference, use an optimized forward scan over a fresh `int[]`.
The outer and inner loops start at one and advance by one. A separate
loop can initialize the first row from index zero. The spec supplies
one flat integer table. Use a constant power of two as the distance
between row starts and leave padding outside the grid unconstrained.
For example, a distance of 128 accommodates all 100 permitted columns
of Unique Paths. The prover tries a scale found in the spec's arithmetic
and checks the bounds and correspondence. An ambiguous scale can leave
the check open.

[Edit Distance](../leetcode/edit-distance.md) also needs the
cell diagonally above and to the left. The verifier can track one saved
integer across columns and check that it still holds that old value.
The solution never receives the reference table.

## Checking a buffer that shrinks before a write

Consider prices of 5, 8, 7 and 5. Keep a price until a strictly cheaper
one arrives. The [solution and spec](../../tests/csharp/Loops.cs) in
`RecentLows` show how to check a buffer that can lose several entries
in one iteration.

| Arrival | Entries before the inner loop | Number kept | Entries after the write |
| --- | --- | --- | --- |
| 5 | Empty | 0 | 5 |
| 8 | 5 | 1 | 5, 8 |
| 7 | 5, 8 | 1 | 5, 7 |
| 5 | 5, 7 | 1 | 5, 5 |

The last arrival removes 7. It leaves the earlier 5 in place because
the prices are equal. The spec records the rows, their lengths and the
number kept before each write. It states which entries must disappear
and why the next entry can stay. The loop reads only the prices.

The verifier checks that the occupied part of the buffer matches the
current row. The inner loop can reduce the count down to the number
kept. Each pass must decrease the count and preserve that lower bound.
The actual exit test and write then have to establish the next row,
including its length. Unused slots can contain old values.

[Asteroid Collision](../leetcode/asteroid-collision.md)
uses the same checks. Its boundary step can also discard the incoming
item or remove one more entry in a tie.

## Nested loops

Each loop needs its own progress argument. This example counts every cell in a
rectangle, for any two `int` dimensions that aren't negative, including zero rows
or columns. The counters are 64-bit so that they can hold the product.

```csharp
public static long CountCells(int rows, int cols)
{
    Contract.Requires(rows >= 0 && cols >= 0);
    Contract.Ensures(Contract.Result<long>() == (long)rows * cols);
    long count = 0;
    for (long i = 0; i != rows; i++)
    {
        Prove.Invariant(0 <= i && i <= rows);
        Prove.Invariant(count == i * cols);
        Prove.Decreases(rows - i);
        for (long j = 0; j != cols; j++)
        {
            Prove.Invariant(0 <= j && j <= cols);
            Prove.Invariant(count == i * cols + j);
            Prove.Decreases(cols - j);
            count++;
        }
    }
    return count;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let countCells (rows: int) (cols: int) =
    Contract.Requires(rows >= 0 && cols >= 0)
    Contract.Ensures(Contract.Result<int64>() = int64 rows * int64 cols)
    let mutable count = 0L
    let mutable i = 0L
    while i <> int64 rows do
        Prove.Invariant(0L <= i && i <= int64 rows)
        Prove.Invariant((count = i * int64 cols))
        Prove.Decreases(int64 rows - i)
        for j = cols downto 1 do
            Prove.Invariant(1 <= j && j <= cols)
            Prove.Invariant((count = i * int64 cols + int64 cols - int64 j))
            Prove.Decreases(int64 j)
            count <- count + 1L
        i <- i + 1L
    count
```

Take 2 rows and 3 columns:

- **The outer invariant** counts completed rows. When `i` is 1, one row is done
  and `count` is `1 * 3 = 3`.
- **The inner invariant** adds the columns already visited in the current row. In
  C# the column index counts up from zero, so `j` columns are complete. With
  `i = 1` and `j = 2`, `count` is `3 + 2 = 5`.
- **In F#** the inner loop counts down from `cols`, so `cols - j` columns are
  complete. With `i = 1` and `j = 1`, `count` is `3 + 3 - 1 = 5`.

When the inner loop finishes, `count` covers one more row. Advancing `i` then makes
the outer invariant true again. Each loop proves separately that it ends.

The [C#](../../tests/csharp/NestedLoops.cs) and [F#](../../tests/fsharp/NestedLoops.fs)
tests also prove a nested array update with `Contract.ForAll` at both levels.

Some rules for nested loops:

- An outer loop must account for the variables its inner loops assign. If an inner
  loop changes `count`, the outer invariant has to say what is known about `count`.
- A write must satisfy every enclosing `Prove.Modifies` declaration.
  [`Prove.Modifies`](arrays.md#array-frame-conditions) limits which array elements
  a loop may write.
- An inner `break` continues in the enclosing body. A `return` leaves the method.
- Annotate every loop inside an annotated loop. If an inner loop has no
  annotations, the proof is skipped.

If none of the loops is annotated, the prover works through the iterations one at a
time instead. This is called **unrolling**, and its usual limit still applies.

### Swapping elements inside a loop

You can swap two array elements inside an annotated loop with
`(a[i], a[j]) = (a[j], a[i]);`. The [in-place quicksort](../../tests/csharp/QuickSort.cs)
does this:

```csharp
if (a[j] <= pivot)
{
    (a[i], a[j]) = (a[j], a[i]);
    i++;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Inside the partition loop"
if a[j] <= pivot then
    let temp = a[i]
    a[i] <- a[j]
    a[j] <- temp
    i <- i + 1
```

Both indices must be in bounds, and both writes must satisfy the loop's
`Prove.Modifies` declaration.

The compiler may use a temporary reference (a `ref` to an array element) for the
swap. Each read of that reference must follow an assignment to it in the same basic
block, which is a run of compiled instructions with no jumps into or out of the
middle. Carrying a reference from one iteration to the next can still cause a
skipped proof.

### Span temporaries

An annotated loop can copy a slice directly in its body.

```csharp
text.AsSpan(i, 1).CopyTo(copy.AsSpan(i));
```

<div class="fs-alt"></div>

```fsharp no-check reason="Inside the copy loop with System open"
text.AsSpan(i, 1).CopyTo(copy.AsSpan(i))
```

The compiler can save a `Span<T>` or `ReadOnlySpan<T>` in a local and take
its address to call a member. The prover treats the local as temporary
when every load, including an address load, follows an assignment in the
same basic block. It checks uses throughout the method, including after
the loop. It still checks slice bounds, destination capacity and any
`Prove.Modifies` limits on the underlying memory.

If a span changes in the loop and a later read can see the previous
iteration's span, the proof is skipped. Replacing a span by address with
`initobj` or an in-place constructor is also unsupported. See
[Reverse Words](../leetcode/reverse-words-in-a-string.md#scan-left-copy-forward)
for a variable-length copy.

### Reversing selected characters

To reverse only punctuation such as `#` and `?`, choose two arbitrary
valid positions in the spec. Count hits on opposite sides before calling
the implementation.

```csharp
const string marks = "#?";
int before = text.AsSpan(0, i).CountAny(marks.AsSpan());
int after = text.AsSpan(j + 1).CountAny(marks.AsSpan());
```

<div class="fs-alt"></div>

```fsharp no-check reason="Inside the reversal spec with System open"
let marks = "#?"
let before = text.AsSpan(0, i).CountAny(marks.AsSpan())
let after = text.AsSpan(j + 1).CountAny(marks.AsSpan())
```

Check the returned length and every unselected position. When both
positions are selected and the counts agree, require `result[i] == text[j]`.
Swapping the order of the characters in the set or repeating one of them
leaves the count unchanged.

For a C# `while (left < right)` scan over a local `char[]` copy, the
[checker](../../src/DotNetProve/FilteredReversal.cs) proposes that the
processed ends contain equally many hits. It checks the actual branches,
the writes to the copy, and that the remaining interval shrinks. A matched
pair must stay inside together or already have the right output. See
[Reverse Vowels](../leetcode/reverse-vowels-of-a-string.md#what-the-loop-proves)
for a complete example. A failed induction alone leaves the result open.

### Copying words in reverse order

Choose any non-separator character in the spec. Locate its surrounding
boundaries with [ordinary string searches](../reference/text-and-numbers.md#searching-for-a-character)
before calling the solution.

```csharp
Prove.Assume(0 <= p && p < text.Length && text[p] != ' ');
int start = text.LastIndexOf(' ', p) + 1;
int next = text.IndexOf(' ', p);
int end = next < 0 ? text.Length : next;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Inside the word position spec"
Prove.Assume(0 <= p && p < text.Length && text[p] <> ' ')
let start = text.LastIndexOf(' ', p) + 1
let next = text.IndexOf(' ', p)
let stop = if next < 0 then text.Length else next
```

Searching both ways from the same position gives the maximal run
`[start, end)` containing `p`. The assumption requires at least one word.
Cover empty or all-separator inputs separately when the algorithm accepts them.

In [Reverse Words](../leetcode/reverse-words-in-a-string.md#what-the-loop-proves),
a forward C# loop in the proof counts non-space characters plus word
starts from `end` to the end of the text. Every word to the right needs
that much room in the output, including its separator. Starting the count
at zero gives the total size before dropping the final separator.

The [loop analysis](../../src/DotNetProve/WordScans.cs) checks both
directions against the same count. In the forward loop, the accumulator
plus the remaining count must equal the initial count. In the backward
loop, the length written plus the pending word length must match the
count for the current suffix. The prover checks the character copied and
the preceding separator even after later writes.

For inference, use one pair of searches on the same string, separator
and position, with `LastIndexOf` first. Use a forward counting helper
with an integer starting index and a single integer accumulator. The
backward scan uses a pending word end, a write cursor, a forward span
copy and a separator after each word. Other shapes may need explicit
invariants.

## What the prover remembers between iterations

Writing an invariant for every variable would be tedious. The prover keeps some
facts without being told, and forgets others. This section says which.

- **Local variables and arguments that the loop assigns.** The prover forgets their
  values. For numbers, Booleans and similar values up to 64 bits, it then considers
  every value the invariants allow. That is how `total` became -6 in
  `WeakInvariant`.
- **References that the loop leaves alone.** They still refer to the same object.
  See [shared references](#shared-references-in-loops).
- **Object fields.** For a loop with no inner loop, the prover can often work out
  which fields may change, including writes made by helpers such as `applyCredit`
  below. The other fields keep their values. Each helper must be called directly, so
  that it's clear which method runs: not through an interface or a delegate, and not
  through a virtual method that a subclass could override. A helper can call further
  helpers in the same way, as `applyCredit` calls `add`.
- **Memory it can't account for.** If the prover can't tell where every write goes,
  it forgets all writable memory each time the condition is reached. This can happen
  when it doesn't know which object is written, when the method takes an address, or
  when loops are nested.

When memory is forgotten, state what you need about the writable part as an
invariant. For arrays, you can also use
[`Prove.Modifies`](arrays.md#array-frame-conditions) to limit the range that may be
written. Everything outside the range keeps its value.

### Fields that stay the same

In this example, one `let` selects an account before the loop, and each iteration
calls `applyCredit`. The helper adds a credit to the account only if the customer is
active:

```csharp
static bool ApplyCredit(Customer customer, Account ledger)
{
    Contract.Ensures(Contract.Result<bool>());
    if (customer.Active) Add(customer.Credit, ledger);
    return true;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Effects.fs"
let applyCredit (customer: Customer) (ledger: Account) =
    Contract.Ensures(Contract.Result<bool>())
    if customer.Active then add customer.Credit ledger
    true
```

```csharp
[Prove]
static bool RepeatCredit(Customer customer, Account left, Account right, bool pickLeft, int n)
{
    Prove.Assume(n >= 0);
    var selected = pickLeft ? left : right;
    var other = pickLeft ? right : left;
    int tag = selected.Tag, balance = selected.Balance, untouched = other.Balance;
    bool active = customer.Active;
    for (int i = 0; i < n; i++)
    {
        Prove.Invariant(0 <= i && i <= n);
        Prove.Decreases((long)n - i);
        ApplyCredit(customer, selected);
    }
    return selected.Tag == tag && (active || selected.Balance == balance) &&
        (ReferenceEquals(left, right) || other.Balance == untouched);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Effects.fs"
[<Prove>]
let repeatCredit (customer: Customer) (left: Account) (right: Account) pickLeft n =
    Prove.Assume(n >= 0)
    let selected = if pickLeft then left else right
    let other = if pickLeft then right else left
    let tag, balance, active = selected.Tag, selected.Balance, customer.Active
    let untouched = other.Balance
    let mutable i = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        applyCredit customer selected |> ignore
        i <- i + 1
    selected.Tag = tag &&
    (active || selected.Balance = balance) &&
    (obj.ReferenceEquals(left, right) || other.Balance = untouched)
```

The only invariant you see is about the counter `i`. The prover works out the rest
and proves [`repeatCredit`](../../tests/immutability-fsharp/Effects.fs):

- The selected account keeps its tag, because nothing in the loop writes a tag.
- The other account keeps its balance, provided it's a different object.
- If the customer is inactive, the selected balance doesn't change either. This
  works because the loop never changes `customer.Active`.

## Conditional writes

The last point needs care. A condition can rule out a write in every iteration only
if the loop can't change the condition. Here it does:

```csharp
[ProveFails("returns false")]
static bool RepeatActivation()
{
    var customer = new Customer { Active = false, Credit = 1 };
    var account = new Account { Balance = 0, Tag = 1 };
    for (int i = 0; i < 2; i++)
    {
        Prove.Invariant(0 <= i && i <= 2);
        Prove.Decreases(2L - i);
        ApplyCredit(customer, account);
        customer.Active = true;
    }
    return account.Balance == 0;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Effects.fs"
[<ProveFails("returns false")>]
let repeatActivation () =
    let customer = { Active = false; Credit = 1 }
    let account = { Balance = 0; Tag = 1 }
    let mutable i = 0
    while i < 2 do
        Prove.Invariant(0 <= i && i <= 2)
        Prove.Decreases(2L - int64 i)
        applyCredit customer account |> ignore
        customer.Active <- true
        i <- i + 1
    account.Balance = 0
```

In the first iteration the customer is inactive, so the balance stays at 0. Then
the customer becomes active, and the second iteration changes the balance to 1.

The change can be harder to see when two parameters refer to the same object:

```csharp
[ProveFails("returns false")]
static bool LoopGuardAlias(Account check, Account owner)
{
    Prove.Assume(check.Tag == 0);
    int before = check.Balance;
    for (int i = 0; i < 2; i++)
    {
        Prove.Invariant(0 <= i && i <= 2);
        Prove.Decreases(2L - i);
        if (check.Tag != 0) check.Balance = before + 1;
        owner.Tag = 1;
    }
    return check.Balance == before;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses an Account with mutable Tag and Balance fields"
[<ProveFails("returns false")>]
let loopGuardAlias (check: Account) (owner: Account) =
    Prove.Assume(check.Tag = 0)
    let before = check.Balance
    let mutable i = 0
    while i < 2 do
        Prove.Invariant(0 <= i && i <= 2)
        Prove.Decreases(2L - int64 i)
        if check.Tag <> 0 then check.Balance <- before + 1
        owner.Tag <- 1
        i <- i + 1
    check.Balance = before
```

If a caller passes the same account twice, `owner.Tag = 1` also changes
`check.Tag`. The second iteration then writes the balance. The report points this
out with `(when owner is check)`. See
[`LoopGuardAlias`](../../tests/immutability/Effects.cs).

## Shared references in loops

Two variables that refer to the same object are called **aliases**. A write through
one is visible through the other. When a loop updates objects, the prover has to
know which object each variable refers to.

**A reference chosen before the loop** keeps referring to the same object in every
iteration, as long as the method doesn't reassign the variable.

**A reference chosen inside the body** can be a different object in each iteration.
This loop picks a ledger depending on whether `i` is even or odd, then checks that a
write through `selected` is visible through `alias`:

```csharp
[Prove]
static bool PerIteration(Ledger left, Ledger right, int n)
{
    Prove.Assume(n >= 0);
    int i = 0;
    while (i < n)
    {
        Prove.Invariant(0 <= i && i <= n);
        Prove.Decreases((long)n - i);
        var selected = i % 2 == 0 ? left : right;
        var alias = selected;
        selected.Posted = i;
        if (i > 0) Contract.Assert(alias.Posted == i);
        i++;
    }
    return i == n;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Bindings.fs"
[<Prove>]
let perIteration (left: Ledger) (right: Ledger) n =
    Prove.Assume(n >= 0)
    let mutable i = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        let selected = if i % 2 = 0 then left else right
        let alias = selected
        selected.Posted <- i
        if i > 0 then Contract.Assert(alias.Posted = i)
        i <- i + 1
    i = n
```

The full examples are in [F#](../../tests/immutability-fsharp/Bindings.fs) and
[C#](../../tests/immutability/Frames.cs).

For a reference chosen inside the body, the prover looks at the compiled code and
needs all of the following:

- The body stores to the local in exactly one place.
- On every path through the iteration, each read comes after that store.
- Nothing takes the address of the local.
- Nothing reads the local after the loop.

Reassigning a reference and carrying it into the next iteration is unsupported.

## Dictionary lookups in a loop

This section and the next describe C# loops that need no annotations. The prover
recognizes their shape, works out the invariants and the measure, and checks them as
it would check yours.

The first is the Two Sum puzzle: find two positions in an array whose values add up
to a target. The loop in [Two Sum](../../tests/csharp/TwoSum.cs) is ordinary C#:

```csharp
var seen = new Dictionary<int, int>();
for (int j = 0; j < nums.Length; j++)
{
    if (seen.TryGetValue(target - nums[j], out int i))
        return new[] { i, j };
    seen[nums[j]] = j;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Collections.Generic

let twoSum (nums: int[]) (target: int) =
    let seen = Dictionary<int, int>()
    let mutable pair = [||]
    let mutable j = 0
    while j < nums.Length && pair.Length = 0 do
        match seen.TryGetValue(target - nums[j]) with
        | true, i -> pair <- [| i; j |]
        | _ -> seen[nums[j]] <- j
        j <- j + 1
    pair
```

For `[2, 7, 11, 15]` with target 9, the loop stores that value 2 is at position 0.
Then it reaches 7, looks up `9 - 7 = 2`, finds position 0 and returns `[0, 1]`.

The spec, `FindsPair`, says that if a pair exists, the search finds a valid one. The
positions `p` and `q` stand for a pair that exists. The search itself receives only
the array and the target.

```csharp
[Prove, NoThrow, NoOverflow]
static bool FindsPair(int[] nums, int target, int p, int q)
{
    Prove.Assume(nums != null && nums.Length >= 2 && nums.Length <= 10000);
    Prove.Assume(-1_000_000_000 <= target && target <= 1_000_000_000);
    Prove.Assume(Contract.ForAll(0, nums.Length, t => -1_000_000_000 <= nums[t] && nums[t] <= 1_000_000_000));
    Prove.Assume(0 <= p && p < q && q < nums.Length);
    Prove.Assume((long)nums[p] + nums[q] == target);

    // The caller's array is read-only. The local dictionary can change.
    Prove.Modifies(nums, 0, 0);
    int[] pair = new TwoSumSolution().TwoSum(nums, target);
    return pair.Length == 2 && 0 <= pair[0] && pair[0] < pair[1] &&
        pair[1] < nums.Length && (long)nums[pair[0]] + nums[pair[1]] == target;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses twoSum above"
open System.Diagnostics.Contracts

[<Prove; NoThrow; NoOverflow>]
let findsPair (nums: int[]) (target: int) p q =
    Prove.Assume(not (isNull nums) && nums.Length >= 2 && nums.Length <= 10000)
    Prove.Assume(-1_000_000_000 <= target && target <= 1_000_000_000)
    Prove.Assume(Contract.ForAll(0, nums.Length, fun t ->
        -1_000_000_000 <= nums[t] && nums[t] <= 1_000_000_000))
    Prove.Assume(0 <= p && p < q && q < nums.Length)
    Prove.Assume(int64 nums[p] + int64 nums[q] = int64 target)
    Prove.Modifies(nums, 0, 0)
    let pair = twoSum nums target
    pair.Length = 2 && 0 <= pair[0] && pair[0] < pair[1] &&
    pair[1] < nums.Length && int64 nums[pair[0]] + int64 nums[pair[1]] = int64 target
```

`NoThrow` also checks that no exception escapes, and `NoOverflow` that no integer
arithmetic wraps around. `Prove.Modifies(nums, 0, 0)` allows no writes to the input
array. The dictionary is created inside the method, so the method may update it.

### What the prover works out

It finds limits on `j` and `seen.Count`, and checks that `nums.Length - j`
decreases. It also checks three facts about the search:

- Every value already visited is in the dictionary.
- No two different positions already visited form a pair. The word "different"
  matters because a value can be half the target: with target 6, seeing the first 3
  is fine.
- For any position still to come, a successful lookup gives an earlier position with
  the right value.

These facts are checked like any other invariant: on entry, and after one iteration
from an arbitrary state where they hold. The prover then checks the actual `return`
expression against the spec. If you change it to `new[] { j, j }`, the check fails.
For the array above, that code would return `[1, 1]` instead of `[0, 1]`.

### Which dictionary loops are recognized

For position lookups, the prover recognizes optimized C# loops that meet all of these conditions:

- The loop scans an `int[]` parameter from zero to its length, one step at a time.
- It records `seen[nums[j]] = j` in a local `Dictionary<int, int>` that starts empty.
- If it calls `TryGetValue`, the call comes before the store, and a hit returns from
  the method. The call is optional.
- The lookup key is `nums[j]`, `target - nums[j]` or `target ^ nums[j]`, where
  `target` is an `int` parameter.

Other forms can fall back to ordinary execution, where the prover works through the
iterations. If the method has explicit loop annotations, they take precedence.

See [dictionary operations](../reference/collections.md#dictionaries-maps-and-sets)
for the supported reads and the assumptions about comparers.

### Limits on the dictionary's count

Some loops only record positions and never look anything up. For those, the prover
checks that the loop writes only to the dictionary. What it can say about `Count`
depends on the input:

- If all input values are equal, it can prove that `Count` is zero before the first
  store and one after that.
- For other inputs, the limits it works out can allow counts that no real run
  produces.
- For small arrays of known length that fit the execution budget, it keeps the exact
  keys and counts.

When a possible failure depends on a dictionary state the prover worked out itself,
it tries a short execution from the start of the loop. If that doesn't confirm the
failure, the check stays inconclusive.

### Counting disjoint pairs

For a partner rule such as `target - value` or `mask ^ value`, applying
the rule twice gives the original value. Every group therefore contains
either two distinct values or one value that pairs with itself.

In the implementation, try a forward scan with a local, initially empty
`Dictionary<int, int>`. Consume a waiting partner and increment the result
when a match exists. Otherwise increment the number waiting for the current
value. A saved count of zero behaves like an absent key.

In the spec, build a fresh prefix table from the same `int[]` and target.
A static helper can use `values.AsSpan(0, i).Count(key)` in a
`Contract.ForAll` predicate to describe each table update. Check that the
final entry equals the returned count. See
[Max Number of K-Sum Pairs](../leetcode/max-number-of-k-sum-pairs.md#what-makes-the-count-optimal)
for the full example.

The [checker](../../src/DotNetProve/MatchingScan.cs) proposes two
relationships. The running result matches the table at the current
boundary. For any key with frequency `a` and partner frequency `b`,
the waiting count is `Math.Max(a - b, 0)` for distinct partners or
`a % 2` for equal ones. It checks the initial state and the actual stores
for an arbitrary key. A short replay can confirm a failure such as
[reusing a partner](../../tests/csharp/MatchingScan.cs). The proof still
requires induction over the full input range.

## Merging and compacting sorted arrays

The prover also recognizes two loops over sorted arrays. Leave the loop as it is, and
put the preconditions and the required result in a separate spec. A `Contract.ForAll`
in the spec about the first part of an input can suggest an invariant to the prover.

A suggested invariant is only a candidate. The prover checks it on entry and after
one iteration from an arbitrary state where it holds. It also checks where every
store writes and proves that the remaining work decreases. If a candidate can't be
proved, the check stays unresolved.

### Backward merge

The method in [MergeSortedArray.cs](../../tests/csharp/MergeSortedArray.cs) merges
the sorted array `nums2` into `nums1`, which has free space at its end. It fills
`nums1` from the back:

```csharp
static void Merge(int[] nums1, int m, int[] nums2, int n)
{
    int i = m, j = n;
    while (j > 0)
    {
        int dest = i + j - 1;
        if (i > 0 && nums1[i - 1] > nums2[j - 1])
            nums1[dest] = nums1[--i];
        else
            nums1[dest] = nums2[--j];
    }
}
```

<div class="fs-alt"></div>

```fsharp
let merge (nums1: int[]) m (nums2: int[]) n =
    let mutable i = m
    let mutable j = n
    while j > 0 do
        let dest = i + j - 1
        if i > 0 && nums1[i - 1] > nums2[j - 1] then
            i <- i - 1
            nums1[dest] <- nums1[i]
        else
            j <- j - 1
            nums1[dest] <- nums2[j]
```

The two positions `i` and `j` start at the lengths of the sorted inputs. While `j`
is positive, the loop writes the larger remaining element at `i + j - 1` and moves
one position back. The prover checks two facts:

- The part already filled, at the end of the array, is sorted.
- Neither remaining input ends with a value above the first value in that part.

If both arguments refer to the same array, the length requirements imply that the
first input is empty. The prover then checks that the shared array stays unchanged.

A sorted result isn't enough. For inputs `[1]` and `[2]`, the wrong result `[2, 2]` is
sorted too. The spec `MergePreservesRanks` checks that each value appears the right
number of times. It does so by picking an arbitrary cutoff `x`:

- In a sorted input, the values at or below `x` all come first. Call their numbers `a`
  in the first input and `b` in the second.
- The spec requires exactly the first `a + b` output positions to be at or below `x`.

For the inputs `[1]` and `[2]` with cutoff 1, `a` is 1 and `b` is 0, so exactly one
output value must be at or below 1. `[1, 2]` passes, and `[2, 2]` doesn't. Because
this holds for every cutoff, it determines the number of copies of every value. The
prover checks this property on the part already filled as the loop runs.

### Sorted array compaction

The method in [RemoveDuplicates.cs](../../tests/csharp/RemoveDuplicates.cs) moves the
distinct values of a sorted array to the front and returns how many there are:

```csharp
static int RemoveDuplicates(int[] nums)
{
    int k = 1;
    for (int i = 1; i < nums.Length; i++)
    {
        if (nums[i] != nums[k - 1])
            nums[k++] = nums[i];
    }
    return k;
}
```

<div class="fs-alt"></div>

```fsharp
let removeDuplicates (nums: int[]) =
    let mutable k = 1
    for i = 1 to nums.Length - 1 do
        if nums[i] <> nums[k - 1] then
            nums[k] <- nums[i]
            k <- k + 1
    k
```

The read position `i` and the write position `k` both start at one. The loop copies
each new value to the next output position. For `[1, 1, 2]` it returns 2 and leaves
`[1, 2, 2]`. The first two elements are the result. What remains after them is
unrestricted.

The prover checks that the output so far is strictly increasing, relates it to the
input already read, and checks that the elements still to be read stay intact.

The spec `DistinctPrefix` picks an arbitrary integer and compares whether it occurs in
the array before the call and in the result after it. If the result is strictly
increasing and contains the same values as the input, its length can only be the
number of distinct values.

### Which array loops are recognized

These patterns need optimized C# with:

- `int[]` parameters
- positions held in plain numeric variables
- direct array accesses

The prover matches the compiled instructions of the loop and of the predicates (the
true-or-false conditions). Equivalent code that branches in a different way can need
explicit annotations.

## Looping over a collection

A `foreach` in C#, or `for ... in ... do` in F#, needs no written invariant to go
through a list or a collection of any length. Here every car in a set gets started:

```csharp
public sealed class Car
{
    public bool IsRunning { get; private set; }

    public void Start()
    {
        Contract.Requires(!IsRunning);
        Contract.Ensures(IsRunning);
        IsRunning = true;
    }
}

[Prove]
static void StartSet(ISet<Car> cars)
{
    Contract.Requires(Contract.ForAll(cars, c => !c.IsRunning));
    Contract.Ensures(Contract.ForAll(cars, c => c.IsRunning));
    foreach (var car in cars) car.Start();
}
```

<div class="fs-alt"></div>

```fsharp
open System.Collections.Generic
open System.Diagnostics.Contracts

[<Sealed>]
type Car() =
    let mutable running = false
    member _.IsRunning = running
    member this.Start() =
        Contract.Requires(not this.IsRunning)
        Contract.Ensures(this.IsRunning)
        running <- true

[<Prove>]
let startSet (cars: ISet<Car>) =
    Contract.Requires(Contract.ForAll(cars, fun c -> not c.IsRunning))
    Contract.Ensures(Contract.ForAll(cars, fun c -> c.IsRunning))
    for car in cars do car.Start()
```

The proof holds for a set of any size. Its verdict is `conditional`, because an `ISet<Car>`
could be a class that the prover has never seen. See
[what is assumed about a collection](../reference/collections.md#collection-interfaces).

### When the same object can appear twice

Change `ISet<Car>` to `ICollection<Car>`, remove the `Ensures`, and the check fails:

```text
FAIL StartCollection (nint 64): breaks the Requires of Car::Start ... cars = 3 items [Car#1 { IsRunning = false }, Car#1, ...]
```

`Car#1` is in the collection twice, so the second call to `Start` finds it running. A set can't
hold the same car twice, and a list can. There are three ways to fix it:

- Take an `ISet<Car>` or `IReadOnlySet<Car>`.
- Skip a car that is running, with `if (!car.IsRunning) car.Start();`.
- Require different cars. For a list, compare every pair:

```csharp
static void StartDistinct(IList<Car> cars)
{
    Contract.Requires(Contract.ForAll(0, cars.Count, i => !cars[i].IsRunning));
    Contract.Requires(Contract.ForAll(0, cars.Count, i =>
        Contract.ForAll(0, i, j => !ReferenceEquals(cars[i], cars[j]))));
    foreach (var car in cars) car.Start();
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/collection-interfaces-fsharp/Specs.fs"
let startDistinct (cars: IList<Car>) =
    Contract.Requires(Contract.ForAll(0, cars.Count, fun i -> not cars[i].IsRunning))
    Contract.Requires(Contract.ForAll(0, cars.Count, fun i ->
        Contract.ForAll(0, i, fun j -> not (obj.ReferenceEquals(cars[i], cars[j])))))
    for car in cars do car.Start()
```

### What the loop remembers

The prover takes what it knows about the items from the method's own contract. Items still to
come meet the `ForAll` in its `Requires`, and finished items meet the `ForAll` in its
`Ensures`. It checks both on every iteration, and drops one that doesn't hold.

For anything else that must survive an iteration, such as a running count, write
`Prove.Invariant` as the first statement of the body. `Prove.Decreases` isn't needed, because
the loop ends after the last item.

Changing the collection inside its own loop is reported as
`changes a list while a foreach is reading it`. Remember that two parameters can be the
same collection. Adding to `to` while reading `from` fails for that reason.

The [C#](../../tests/collection-interfaces/Loops.cs) and
[F#](../../tests/collection-interfaces-fsharp/Specs.fs) tests have more examples.

### Which collection loops are supported

- `List<T>` and the interfaces listed under
  [collection interfaces](../reference/collections.md#collection-interfaces), including the
  `Keys` of a dictionary interface.
- `ImmutableList<T>` and `ImmutableArray<T>`. See
  [immutable collections](../reference/collections.md#immutable-collections).
- Items that are numbers, strings or sealed classes. A class with a `string`, nullable or object
  field [is skipped](../reference/collections.md#lists-of-objects).
- A list known to have at most eight items is followed item by item, so a sum such as
  `1 + 2 + 3` is exact.

These are skipped or can stay undecided:

- Iterators (`yield return`) and LINQ queries as the source.
- An unannotated `foreach` over an array of objects.
- Key and value pairs of a dictionary, and its `Values`.
- Loops over a `HashSet<T>`, `Dictionary<TKey, TValue>` or F# collection used through its own
  type.

For an array or a set of numbers, move the loop to a method that takes the interface and give
that method a contract. The caller can then pass the array or the set.

## Counting matching elements

How many readings exceed a limit? Keep the loop in the implementation and
write the rule separately with LINQ.

```csharp
#nullable enable
using System.Linq;

static class CountScans
{
    static int CountAbove(int[] a, int limit)
    {
        int count = 0;
        foreach (var x in a)
            if (x > limit) count++;
        return count;
    }

    [Prove, NoThrow, NoOverflow]
    static bool CountsExactly(int[] a, int limit) =>
        CountAbove(a, limit) == a.Count(x => x > limit);
}
```

<div class="fs-alt"></div>

```fsharp
open System.Linq

let countAbove (a: int[]) limit =
    let mutable count = 0
    for x in a do
        if x > limit then count <- count + 1
    count

[<Prove; NoThrow; NoOverflow>]
let countsExactly (a: int[]) limit =
    countAbove a limit = a.Count(fun x -> x > limit)
```

[Run the example](#run-the-examples) with `--only CountsExactly` in Release.
The non-null `int[]` can have any length, including zero. The limit and
every reading can be any `int`. For `[8, 5, 9]` and a limit of 5, the
count goes from 0 to 1, stays at 1, then reaches 2.

The prover checks that the cursor and count start at zero. For an
arbitrary step it checks that the cursor advances by one and the count
increases by one exactly when the element matches. The count stays
between zero and the number of elements already visited, so the next
increment fits in an `int`. At the end, the prover can equate the result
with the LINQ count if both tests agree at every index.

In [F#](../../examples/algorithms/KthLargest/Solution.fs), a `while`
loop with a conditional increment can reach the next cursor update by
either branch. Compare the result with
`nums.Count(fun x -> x > limit)` after opening `System.Linq`.

A second loop can use a read-only count inside its invariant. In
[Kth Largest](../leetcode/kth-largest-element-in-an-array.md),
`Above(nums, low - 1) >= k` says that at least k entries reach the lower
bound. The upper bound has fewer than k. The prover checks the scan each
time it uses the invariant. A static helper in the same assembly can
read an `int[]` and update local counters. A helper that changes the
array is [rejected](../../tests/csharp/CountScans.cs).

Change only the loop comparison to `>=`. A single reading equal to the
limit now gives 1 where the spec expects 0. The
[regression tests](../../tests/csharp/CountScans.cs) include this mistake
in `IncludesTies` and a checked increment in `CountsEven`.

This works for optimized, read-only forward scans of an `int[]` with
one conditional increment, including simple `for` loops. Extra updates
or different control flow can require explicit invariants. See also the
[limits on numeric aggregates](../reference/arrays-and-spans.md#empty-inputs).

## Checking a binary search boundary

Suppose a search moves `lo` to `mid + 1` when `values[mid] <= limit`
and moves `hi` to `mid` otherwise. What can a separate spec say without
assuming the array is sorted?

```csharp
int cut = Cut(values, limit);
return 0 <= cut && cut <= values.Length &&
    (cut == 0 || values[cut - 1] <= limit) &&
    (cut == values.Length || values[cut] > limit);
```

<div class="fs-alt"></div>

```fsharp no-check reason="Inside the spec for findCut"
let cut = findCut values limit
0 <= cut && cut <= values.Length &&
(cut = 0 || values[cut - 1] <= limit) &&
(cut = values.Length || values[cut] > limit)
```

When the lower bound moves, the element just tested becomes its left
neighbor. When the upper bound moves, the tested element becomes the
upper bound itself. The prover tries these two comparisons at the loop
head. It checks them on entry and after each branch, along with the
bounds and the decreasing distance. At exit the bounds coincide. An
empty array needs neither comparison. To extend each comparison to
a whole side of the cut, you still need an ordering argument.

A search over *values* can stop with two adjacent candidates. In
[Kth Largest](../leetcode/kth-largest-element-in-an-array.md)
the tested expression counts how many array entries reach a candidate.
The count at the lower candidate must reach the requested rank, and
the count at the upper candidate must fall short. The prover checks the
helper's loop and the actual endpoint updates against those conditions.

If a loop stores a search result for each input, pass an arbitrary
output index to the spec. The prover can track the boundary or its
distance from the end once the loop has written that index. It checks
the store at that iteration and that later stores preserve the result.
See [the two-array example](../../tests/csharp/Loops.cs) and
[Successful Pairs](../leetcode/successful-pairs-of-spells-and-potions.md).
When the search uses a sorted copy, pick another index in the original
array. Save its [sorted position](../reference/arrays-and-spans.md#tracking-an-occurrence-through-sorting)
before the call. Compare membership on the appropriate side of the cut
with the original item's predicate. This checks the whole partition,
including ties.

## Finding the first later match

Suppose a shop records prices of 8, 8, 6 and 5. The first price drops
after two days. Checking only that the reported price is lower would
also accept three days. The [price example](../../tests/csharp/Loops.cs)
uses two arbitrary indices in the spec. One chooses the starting day.
The other can challenge the result with any earlier day.

For a backward loop filling an array of distances, the verifier can try
the comparison in a forward helper's loop guard at each skipped position.
It checks that a positive distance reaches the first match and that a
zero rules out all later matches. The helper can advance one step or
jump using previous answers, as in
[Daily Temperatures](../leetcode/daily-temperatures.md).
Every advance must preserve the comparison at the challenger's position
if it was skipped. Neither index needs to be passed to the solution.

## Searching with a running total

Suppose two items cost 12 and 16. How much must you discount each item
to spend at most 22? A discount of 2 leaves a total of 24. A discount
of 3 gives 22, so the smallest acceptable discount is 3.

The [discount example](../../tests/csharp/Loops.cs) searches the range
0 through 8. It returns 8 if even the largest discount is insufficient.
A separate spec picks an arbitrary candidate and records the cost of
each prefix at that discount. For 3 the table is `[0, 9, 22]`. The
extra entry records the cost before the first item.

The verifier compares the running total at the search midpoint with
the corresponding entry in the table. A larger discount should cost
no more and a smaller one should cost no less. It checks these claims
at zero and after adding each item. It also checks that the step at the
candidate agrees with the spec's recurrence. The two totals then tell
the outer loop which endpoint can move without losing a feasible
candidate. Both loops must make progress.

[The eating speed example](../leetcode/koko-eating-bananas.md)
uses the same reasoning with rounded division. Its spec proves that the
upper endpoint always meets the deadline, so no fallback case is needed.

## Read-only array searches

For optimized C# code, try a separate Boolean spec before adding loop
annotations. For example, suppose `Minimum` returns the first index of a
minimum value, or `-1` for an empty array. This spec covers ties and every
non-null input length.

```csharp
[Prove, NoThrow, NoOverflow]
static bool EarliestMinimum(int[] a)
{
    int i = Minimum(a);
    if (a.Length == 0) return i == -1;
    return i >= 0 && i < a.Length &&
        Contract.ForAll(0, a.Length, k => k < i ? a[i] < a[k] : a[i] <= a[k]);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses minimum and System.Diagnostics.Contracts"
[<Prove; NoThrow; NoOverflow>]
let earliestMinimum (a: int[]) =
    let i = minimum a
    if a.Length = 0 then i = -1
    else
        i >= 0 && i < a.Length &&
        Contract.ForAll(0, a.Length, fun k ->
            if k < i then a[i] < a[k] else a[i] <= a[k])
```

The [complete example](../../tests/csharp/OrderedScans.cs) enables nullable
reference types. The prover infers which comparison wins a tie from the
branch that updates the selected index. Changing `>` to `>=` in that update
would select the second index for `[1, 1]`.

For a single read-only loop over non-null `int[]` inputs, the prover first
checks whether the current path bounds the array length below the loop
visit limit. If it can establish that bound, for example from
`Prove.UpTo(a.Length, 4)` or `Prove.Assume(a.Length <= 4)`, it executes
the loop directly. This preserves counters and other local state.
For a symbolic length without such a bound, it tries the following
invariants.

| Loop | Candidate facts |
| --- | --- |
| A forward scan stops when an element test fails | Every element in the processed prefix passed that test. |
| A backward scan starts at the last element | Every element after the cursor passed the test. |
| One cursor compares two arrays, counting from either end of each | The cursor fits both lengths and every earlier comparison held. Each reverse index uses its own array length. |
| Two cursors advance from opposite ends | The right index is the last index minus the left index. All earlier pairs passed the comparison. |
| A cursor starts at one and tests adjacent elements until an early return | All preceding pairs passed the test. |
| A cursor checks both neighbors of each interior element | At every earlier interior index, at least one comparison ruled out the early return. |
| A cursor starts at one and compares each element with a selection | The selection belongs to the processed prefix and beats every other element under the tie rule. |
| Two indices shrink an interval using adjacent comparisons | The comparisons just outside the interval hold in opposite directions, except at the array boundaries. |
| Two indices shrink an interval by comparing an element with an integer argument or its own index | The predicate holds before the low index and fails from the high index onward. |

For the last pattern, use a quantified input condition when justified,
such as nondecreasing order in the [lower bound spec](../../examples/algorithms/Validation/Proof.cs).
The prover checks the predicate at each nonempty boundary and proves the
step from one element to its neighbor. A quantified condition alone does
not establish that step.

For example, if the integer elements increase strictly, then
`a[i] > i` implies `a[i + 1] > i + 1` wherever both indices exist.
The [partition example](../../tests/csharp/PredicateReads.cs) uses this
fact to find the first element greater than its index. It returns the
array length if no such element exists.

The [scan examples](../../tests/csharp/ScanPredicates.cs) use an early
return or a comparison in the loop test. A backward search for the last
element below a limit needs no ordering assumption. If the result is
`k`, every position from `k + 1` to the end must be at least the limit.
When `k == -1` this covers the entire array. The same inference handles
a constant bit mask in a `foreach` test and comparisons between two
arrays, including when both references denote the same array.

For adjacent elements, the loop can combine `a[i - 1]` and `a[i]` with
bitwise AND, OR or XOR and compare the result with an integer constant.
For example, `(a[i - 1] ^ a[i]) < 0` says the signs differ. The
[alternating signs spec](../../examples/algorithms/Transfer/Proof.cs)
expresses this independently with `(a[i - 1] < 0) != (a[i] < 0)`.
The inferred invariant covers pairs ending at indices from one through
`i - 1`. Empty and singleton arrays have no pairs. The
[ordered scan tests](../../tests/csharp/OrderedScans.cs) also exercise
reversed operands, nonzero constants and unsigned comparisons.

The compiled loop must have one back edge. Only integer locals may change.
The body can use forward branches, arithmetic, array reads and returns.
Calls, stores to the array and address-taken locals fall outside
this inference. The prover checks the original loop body, including
bounds, progress and preservation of the proposed facts. An inconclusive
induction leaves the check open. For a possible failure under an inferred
invariant, the prover tries a short execution from entry. This can confirm
a counterexample but cannot prove correctness. A failure on a separate
branch that uses none of the inferred loop state needs no such retry.

### Nested searches over pairs

For optimized C# over non-null `int[]` inputs, the prover can also infer
facts for two nested read-only loops with an early return. The inner
loop compares the current element with either every earlier element of
the same array or every element of another array. The latter includes
nested `foreach` loops and allows both inputs to refer to one array.

The [inversion example](../../tests/csharp/PairScans.cs) returns true if
an element is smaller than an earlier one. Its implementation visits
each later index `i` first and scans `0 <= j < i`. Its spec chooses the
earlier index first.

```csharp
Contract.Exists(0, a.Length, j =>
    Contract.Exists(j + 1, a.Length, i => a[j] > a[i]))
```

<div class="fs-alt"></div>

```fsharp no-check reason="Inside the pair spec"
Contract.Exists(0, a.Length, fun j ->
    Contract.Exists(j + 1, a.Length, fun i -> a[j] > a[i]))
```

At the outer loop head, every completed row passed the comparison that
continues the search. At the inner loop head, the same fact holds for
the visited part of the current row. The prover checks both facts and
progress in both loops. Empty and singleton arrays have no inversions.

To compare these facts with the spec, the solver tries index pairs in
both orders. A matching column can depend on its row. This first pass
can prove an obligation, but any proposed counterexample still needs
confirmation with the original predicates. An unresolved obligation
leaves the claim open.

### Ordered subsequences

For a strictly increasing subsequence of length three, look for one
middle position with two neighbors in the right order. They can be
arbitrarily far apart.

```csharp
bool expected = Contract.Exists(0, values.Length, j =>
    Contract.Exists(0, j, i => values[i] < values[j]) &&
    Contract.Exists(j + 1, values.Length, k => values[j] < values[k]));
```

<div class="fs-alt"></div>

```fsharp no-check reason="Inside the triplet spec"
let expected =
    Contract.Exists(0, values.Length, fun j ->
        Contract.Exists(0, j, fun i -> values[i] < values[j]) &&
        Contract.Exists(j + 1, values.Length, fun k -> values[j] < values[k]))
```

A single forward pass can answer the same question. Keep the best
ending value for a single element and the best ending value for a
pair. Each threshold starts at `int.MaxValue`. Update the first one
on `x <= low`, otherwise update the second on `x <= pair`, and return
true if both tests fail. Equal values cannot extend a strictly
increasing subsequence.

DotNetProve checks that each threshold improves on or ties every
eligible endpoint seen so far. It also checks that every threshold
other than the initial extreme has real positions behind it. A pair
ending at `int.MaxValue` can never accept a larger successor, so the
initial value needs no special exclusion from the input.

The two positions of the pair stay together even when a later item
improves the first threshold. The successful return can then supply
both neighbors of the same middle index. If the loop finishes, no
middle position with a smaller predecessor had a larger successor.

See [Increasing Triplet](../leetcode/increasing-triplet-subsequence.md)
for a walkthrough. To search for a decreasing subsequence, reverse
both comparisons in the spec, start the thresholds at `int.MinValue`
and use `>=` for the updates. The [C# tests](../../tests/csharp/PairScans.cs)
cover both directions, with the current element read directly or stored
in a local. When a guessed invariant fails, the prover can retry up to
three iterations from entry to look for a false return.

### Choosing the smallest or largest score

A window score source describes the candidates. Choose `Prove.Min` or `Prove.Max`
separately. Both take a nonempty source and require an attainable score.
The [shared comparison](../../src/DotNetProve/ScoreReductions.cs) uses
signed order directly, so it works even for `int.MinValue`.

| Candidate scores | Example | Minimum | Maximum |
| --- | --- | --- | --- |
| Sum of each width-two window of `[-7, 4, 5, -2]` | `-3, 9, 3` | −3 | 9 |
| Number of `#` characters in each width-two window of `"##!#"` | `2, 1, 1` | 1 | 2 |

Here is the character example as a proof. Both calls use the same counts.

```csharp
[Prove, NoThrow, NoOverflow]
static bool BothWindowBounds()
{
    var windows = Prove.Windows("##!#", 2);
    var scores = Prove.Count(windows, "##");
    return Prove.Min(scores) == 1 && Prove.Max(scores) == 2;
}
```

<div class="fs-alt"></div>

```fsharp
[<Prove; NoThrow; NoOverflow>]
let bothWindowBounds () =
    let windows = Prove.Windows("##!#", 2)
    let scores = Prove.Count(windows, "##")
    Prove.Min(scores) = 1 && Prove.Max(scores) = 2
```

These expressions belong in proof code. The prover evaluates both
extremes directly for inputs with a known length of at most eight
and a known width. For larger or symbolic inputs, use one
window reduction before the implementation call. The prover
checks the scan by induction. A branch can choose different literal
character sets for the same windows. Merging unrelated sources is
unsupported. Reduce window sums before modifying the array.

The older `MaxWindowCount` call remains available as shorthand for
the maximum character count.

### Maximum score over pairs

For a read-only scan that moves two endpoints inward, use ordinary
nested loops to define the expected result. For example, the second
largest entry including ties is the largest lower endpoint of any pair.

```csharp
static int Lower(int[] values, int i, int j) => Math.Min(values[i], values[j]);

static int MaxLower(int[] values)
{
    int best = int.MinValue;
    for (int i = 0; i < values.Length; i++)
        for (int j = i + 1; j < values.Length; j++)
            best = Math.Max(best, Lower(values, i, j));
    return best;
}
```

<div class="fs-alt"></div>

```fsharp
let lower (values: int[]) i j = min values[i] values[j]

let maxLower (values: int[]) =
    let mutable best = System.Int32.MinValue
    for i = 0 to values.Length - 1 do
        for j = i + 1 to values.Length - 1 do
            best <- max best (lower values i j)
    best
```

For `[4, 9, 7]` the three scores are 4, 4 and 7. For `[9, 9, 7]`,
the two distinct positions holding 9 give a score of 9. Starting at
`int.MinValue` also works when all the entries are negative.
See the [complete example and negative tests](../../tests/csharp/PairMaximum.cs).

```csharp
Prove.Assume(values.Length >= 2);
int expected = MaxLower(values);
return Scan(values) == expected;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Inside the scan comparison spec"
Prove.Assume(values.Length >= 2)
let expected = maxLower values
scan values = expected
```

The [loop rule](../../src/DotNetProve/PairExtremum.cs) checks the
reference calculation by induction. Before row `i`, the best score
covers every earlier row. Inside the row it also covers pairs already
visited with this left index. Once the loops pass an optimal pair,
the best score must equal its score. With fewer than two entries,
the loops keep the initial value.

Use an optimized C# helper taking one `int[]`. Call a static, straight-line
integer expression on the array and two indices. The expression can
use array reads, integer constants, addition, subtraction, multiplication
and `Math.Min` or `Math.Max`. Add `[NoOverflow]` to check the arithmetic.
Compute the reference result before the two-pointer scan and keep the
array unchanged between calls.

In the `while (left < right)` scan, the best must never exceed the
maximum. If either endpoint of a maximizing pair leaves the search
interval, the best must already equal that maximum.
[Container With Most Water](../leetcode/container-with-most-water.md#why-the-shorter-wall-can-go)
uses both the width and the limiting height to justify this step.

For the second smallest entry, score each pair by its higher endpoint.
Use `Math.Min` to update a best value initialized to `int.MaxValue`.
In the two-pointer scan discard the higher endpoint. The same rule
checks that the running result never goes below the true minimum.

A scan that can discard a maximizing pair before reaching the maximum
may need a different invariant, even if another winning pair remains.
A failure of induction alone leaves the result open. A retry can check
all pairs on two or three entries and report a concrete false return.

### Minimum and maximum window sums

The prover can infer facts for a read-only C# scan that computes the
minimum or maximum sum of consecutive elements of a non-null `int[]`.
Use a constant width from one through eight, a `long` accumulator and
a `long` result. This limit applies to the inner loop. The array length
can remain symbolic.

The [minimum example](../../tests/csharp/WindowScans.cs) sums pairs
at positions `i` and `i + 1`. For an array shorter than two elements,
the result is the initial value `long.MaxValue`. Otherwise, two checks
describe the result `r` using the last index of each pair.

```csharp
Contract.ForAll(1, a.Length, k => (long)a[k - 1] + a[k] >= r) &&
Contract.Exists(1, a.Length, k => (long)a[k - 1] + a[k] == r)
```

<div class="fs-alt"></div>

```fsharp no-check reason="Inside the two-element window spec"
Contract.ForAll(1, a.Length, fun k -> int64 a[k - 1] + int64 a[k] >= r) &&
Contract.Exists(1, a.Length, fun k -> int64 a[k - 1] + int64 a[k] = r)
```

The first predicate excludes any smaller sum. The second requires
an actual pair with that sum. The cast widens the addition before it
can overflow an `int`.

In optimized code, the outer loop advances over window starts. The
inner loop starts at zero, increments by one and stops at the fixed
width. The prover executes the inner loop directly and checks the
extremum over completed windows by induction. It checks the last
window separately from the earlier ones. Either the previous winning
window or the new one can supply the required equality, including ties.

### Counting characters in a window

For a non-null string and a width chosen by the caller, put the expected
maximum in the proof before calling the implementation.

```csharp
Prove.Assume(1 <= k && k <= s.Length);
var windows = Prove.Windows(s, k);
var counts = Prove.Count(windows, "aeiou");
int expected = Prove.Max(counts);
return new Solution().MaxVowels(s, k) == expected;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Inside the vowel count spec"
Prove.Assume(1 <= k && k <= s.Length)
let windows = Prove.Windows(s, k)
let counts = Prove.Count(windows, "aeiou")
let expected = Prove.Max(counts)
Solution().MaxVowels(s, k) = expected
```

Each length-`k` substring scores one point per position whose UTF-16
code unit belongs to the literal set. `Max` returns the greatest
score. Repetition in the set has no effect. For example, `"##"` and
`"#"` select the same character. Repetition in the input does matter.

For the fewest matches use `Prove.Min(counts)`. Initialize the best
count to the width, the largest possible count, and update on a smaller
score. See [both directions and a deliberate mismatch](../../tests/csharp/WindowScans.cs).

The prover checks that the width is positive and fits the string. In optimized C#, try a
zero-based scan of the string argument with two integer locals. Update
the current count on arrival and departure, then conditionally assign
it to the best count. The prover checks the empty prefix, the effect of
one iteration and the loop's progress. The width can remain symbolic.

[Max Vowels](../leetcode/maximum-number-of-vowels-in-a-substring-of-given-length.md#check-the-update-and-the-maximum-separately)
shows why this checks both the upper bound and attainment. A failed
induction can trigger a search on strings of up to two characters.
Only a concrete failure carries over from that search.

### Summing integer windows

A caller can choose the width of a rolling sum. Put the range assumptions
and the expected score in the proof before the implementation call.

```csharp
Prove.Assume(1 <= k && k <= nums.Length && nums.Length <= 100000);
Prove.Assume(Contract.ForAll(0, nums.Length, i => -10000 <= nums[i] && nums[i] <= 10000));
var windows = Prove.Windows(nums, k);
var sums = Prove.Sum(windows);
int best = Prove.Max(sums);
```

<div class="fs-alt"></div>

```fsharp no-check reason="Inside the window sum spec"
Prove.Assume(1 <= k && k <= nums.Length && nums.Length <= 100000)
Prove.Assume(Contract.ForAll(0, nums.Length, fun i -> -10000 <= nums[i] && nums[i] <= 10000))
let windows = Prove.Windows(nums, k)
let sums = Prove.Sum(windows)
let best = Prove.Max(sums)
```

Every block of exactly `k` consecutive entries contributes one score.
Use `int.MinValue` to start a maximum, or `int.MaxValue` for a minimum
with `Prove.Min(sums)`. Update the best score only after a full window
is available. With an all-negative input, a shorter prefix can beat every
eligible sum.

For optimized C# the [rolling scan](../../src/DotNetProve/RollingWindows.cs)
recognizes a zero-based unit-step loop over an array argument. Keep the
running sum and best score in integer locals. A temporary can hold the
outgoing entry. The prover checks the recurrence, the best score so far
and progress through the original instructions. See [Maximum Average
Subarray I](../leetcode/maximum-average-subarray-i.md) for the full proof.

`Prove.Sum` checks that every entry multiplied by the width fits in
`int`. This sufficient bound also covers every shorter suffix. It can
reject arrays whose extreme entries cancel. Use `[NoOverflow]` to check
the implementation's intermediate operations separately. Even with
width one, subtracting `int.MinValue` from zero can overflow before
the running sum is updated. The [window tests](../../tests/csharp/WindowScans.cs)
exercise both bounds and a wrong initial score.

### Variable-width windows

Suppose an interval can contain at most `budget` occurrences of a
particular integer. Choose an arbitrary interval `[a, b)` in the spec.
Count the occurrences before calling the solution, then ask for an
interval that attains the reported width.

```csharp
int cost = values.AsSpan(a, b - a).Count(key);
int width = Longest(values, key, budget);
return 0 <= width && width <= values.Length &&
    (cost > budget || width >= b - a) &&
    Contract.Exists(0, values.Length - width + 1, j =>
        values.AsSpan(j, width).Count(key) <= budget);
```

<div class="fs-alt"></div>

```fsharp no-check reason="Inside the variable-width window spec with System open"
let cost = values.AsSpan(a, b - a).Count(key)
let width = longest values key budget
0 <= width && width <= values.Length &&
(cost > budget || width >= b - a) &&
Contract.Exists(0, values.Length - width + 1, fun j ->
    values.AsSpan(j, width).Count(key) <= budget)
```

Require `0 <= a && a <= b && b <= values.Length` and the actual bounds
on the budget and input length. Include empty intervals if a width of
zero is possible. The [complete examples](../../tests/csharp/WindowScans.cs)
use arbitrary integers, including a negative key.

DotNetProve can infer the proof for two read-only, zero-based C# scans.

- In [Max Consecutive Ones III](../leetcode/max-consecutive-ones-iii.md),
  a counter tracks matching entries. When the budget is exceeded the
  left edge advances once. The width stays the same. An earlier start
  can still witness that width even if the current interval costs too much.
- In [Longest Subarray After Deletion](../leetcode/longest-subarray-of-1s-after-deleting-one-element.md),
  a saved index tracks the previous match. The next match moves the left
  edge past it. The record can store the full width or the distance
  between the two inclusive endpoints. Add one to the latter to recover
  the original width before checking the slice.

The prover represents a slice count as the difference between two
prefix counts over the same array contents. It checks that passing
the competitor's start rules out that competitor, and that every new
record has an affordable interval. If induction fails, a retry can
evaluate the counts exactly on inputs of up to two elements to find
a counterexample. Only the full induction can prove the result.

For other rolling totals, explicit invariants can describe the sum.
Record the sum at each exclusive end in a proof-only array. Check
the empty sum and the effect of adding one entry and removing the
entry that just left.

### Short array counterexamples

When unrolling a C# loop reaches its first pruning checkpoint and the
path is still feasible, the prover can try the same Boolean spec from
entry with arrays of at most three elements. It can also try this before
checking a window sum or retrying a possible false return from an
inferred scan with the full quantified predicates.
This search applies to
static specs taking `int[]` and optional `int` parameters. It preserves
the current alias assignment, native integer width and input conditions.
Explicitly bounded `Prove.UpTo` scans keep their ordinary execution.

The search can report a false return or a reachable repeating state.
If an inferred measure fails to decrease, the prover can start this
search to check whether the suspected stall is reachable. For example,
a loop starting at `i = 0` with `while (i < a.Length && a[i] == 7) i += 0;`
enters its body twice in exactly the same state on `[7]`. Every later
iteration makes the same decision. The report says
`repeats a loop state without progress`. The `--replay` option skips
this finding to avoid executing an infinite loop.

This check applies to deterministic, read-only scans with one back edge.
It requires an empty evaluation stack, unchanged memory and equal values
for every local written by the loop on two consecutive visits to the
same body entry. Only writes to `int` locals are supported. A stationary
cursor can coexist with a [changing exit counter](../../tests/csharp/ScanCycles.cs).
A failed inferred measure, a visit limit or a timeout alone cannot
establish nontermination.

Passing the short cases cannot establish the original property.
If the search finds no witness or uses
its one-second allowance, execution continues from the original state
with the remaining run budget. The [regression cases](../../tests/csharp/ScanPredicates.cs)
include a failure that occurs only at length 16 and a spec whose input
conditions exclude all short arrays.

## Compiler settings and limits

Prefer Release builds. The prover also recognizes a C# Debug loop when the compiler
stores the loop condition in a Boolean local and uses it only for the branch that
follows immediately, back to the body.

Keep conditions and annotations read-only. A condition such as `i++ < n` changes
program state, so the loop is skipped. The arguments you pass to `Prove.Invariant`
and the other `Prove` markers can still be evaluated at run time.

In explicit loop annotations and conditions, you can use `checked` integer
addition, subtraction and multiplication. For example,
[`checked(i - 1)`](../leetcode/prover-gaps.md#the-left-edge-of-a-row)
expresses a signed subtraction even at index zero. DotNetProve checks
for overflow when it evaluates these expressions, including the initial
invariant and the condition that exits the loop.

For .NET loops, `Math.Abs(int)` and `Math.Abs(long)` are also available in
these expressions. Each overload throws on the minimum value of its input
type. For an `int` accumulator, widen the argument first. For example,
`Math.Abs((long)altitude) <= 100 * i` bounds gains and losses with one
explicit invariant. Casting the result of `Math.Abs(altitude)` would be too late.

These checks apply to loops in sequence and to nested loops.

A `while (true)` loop can exit with a return. Put an explicit
`Prove.Decreases` after the invariants. The prover checks the entry and
each step back to the header. A return checks the method's postconditions.
A switch in the body can dispatch forward, including a default fall-through.

The prover skips

- a backward switch, a switch in the annotations or condition, or a switch
  that enters the loop or jumps past part of the condition
- a loop that assigns directly to closure fields, meaning variables captured by a
  lambda
