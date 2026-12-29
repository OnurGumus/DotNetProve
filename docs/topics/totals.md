# Check totals and running sums

Can an invoice total overflow or come out negative? Can a series of payments take a balance below
zero? This page shows how to prove such rules about arrays and lists, in C# and F#.

| Your calculation | Where to start |
| --- | --- |
| Adds up one number per element | [Invoice totals](#invoice-totals) |
| Updates one running value, such as a balance | [Folds over arrays](#folds-over-arrays) |
| Updates several values together, such as a balance and two counts | [Record accumulators](#record-accumulators) |

## Invoice totals

An `int` holds values up to about 2.1 billion. Two lines of 1,500,000,000 cents each fit on their own,
but their total doesn't. If you store cents as `int`, convert each line to 64 bits before you add it:

```csharp
[Prove]
static bool TotalCents(int[] cents)
{
    Prove.Assume(cents.All(x => x >= 0));
    return cents.Sum(x => (long)x) >= 0;
}
```

<div class="fs-alt"></div>

```fsharp
[<Prove>]
let totalCents (cents: int[]) =
    Prove.Assume(Array.forall (fun x -> x >= 0) cents)
    (cents |> Array.sumBy int64) >= 0L
```

The spec assumes that every line is zero or more. It proves that the total is too, and that the addition
can't overflow, for **any array length**.

The conversion is what makes this work. A line is at most `int.MaxValue`, and an array has at most
`int.MaxValue` elements. The product of the two fits in a `long`, so no total can go past the limit.

You can use:

- `Sum()` or `Sum(selector)` from LINQ in C#
- `Array.sum` or `Array.sumBy` in F#

The **selector** is the function that picks the number to add, such as `x => (long)x`. For records, it
can pick a numeric field or compute an expression, as in `lines.Sum(x => x.Quantity * x.UnitPrice)`. Keep
it simple and read-only. The total can be an `int`, a `long` or a `decimal`.

### Run the examples

You need a clone of the repository, the .NET 10 SDK and the Z3 solver. See
[Run from source](../cli.md#run-from-source). From the repository root:

```sh
dotnet build tests/csharp -c Release
dotnet run -c Release --project src/DotNetProve -- \
  tests/csharp/bin/Release/net10.0/Specs.dll --only TotalCents
```

`--only TotalCents` checks the method with that name and leaves out the rest. Look for `ok` and `proved`. You
can run the other C# examples on this page the same way. Those marked `ProveFails` print `ok` followed by
`fails, as it must` or `skipped, as it must`, because that is the expected result.

### Short arrays and long arrays

The prover treats totals in two ways, depending on how much it knows about the length.

**Up to eight elements.** It checks the additions one by one, in order. That includes decimal rounding and
overflow partway through. An empty array totals zero without running the selector.

The order matters. In this test, a refund arrives too late to prevent the overflow:

```csharp
[ProveFails("overflows (checked arithmetic)")]
static int OverflowBeforeRefund()
{
    var lines = new int[3];
    lines[0] = int.MaxValue;
    lines[1] = 1;
    lines[2] = -1;
    return lines.Sum();
}
```

<div class="fs-alt"></div>

```fsharp
open System.Linq

[<ProveFails("overflows (checked arithmetic)")>]
let overflowBeforeRefund () =
    let lines = Array.zeroCreate<int> 3
    lines[0] <- System.Int32.MaxValue
    lines[1] <- 1
    lines[2] <- -1
    lines.Sum()
```

The final total would fit, but `int.MaxValue + 1` already overflows at the second line.

**Longer arrays, or arrays of any length.** For integers, the prover uses limits instead of single additions.
It checks that each selected value times the length fits the result type. This covers every partial sum, even
when LINQ adds several elements at once in groups (vector lanes). The total then lies between the smallest and
the largest such product.

For example, 20 amounts that are each 1 or 2 have a total between 20 and 40. That proves a claim such as "the
total is at most 40".

These limits can miss how charges and refunds cancel each other out. When they're too rough to decide a claim,
the check is skipped, which leaves the claim open. The report says `integer sum bounds inconclusive`.

**Decimal totals** always need a proven length of eight or less, for example from
`Prove.Assume(amounts.Length == 2)`. Otherwise the check is skipped.

In F#, the compiler can turn these calls into loops. The prover recognizes the standard optimized loops. For other
loops it works through the iterations, up to its usual limit.

The [C#](../../tests/csharp/ArraySums.cs) and [F#](../../tests/fsharp/ArraySums.fs) tests include decimal fees,
discounts and the late refund.

## Folds over arrays

A payment should reduce a balance only if it's positive and no larger than what remains. Can any series of
payments still overdraw the account?

The calculation starts with a balance and updates it once per payment. This is called a **fold**. In C# it's
LINQ's `Aggregate`, and in F# it's `Array.fold`. The starting value is the **seed**, and the value that is updated
along the way is the **accumulator**.

```csharp
[Prove]
static bool PaymentsNeverOverdraw(int balance, int[] payments)
{
    Prove.Assume(balance >= 0);
    return payments.Aggregate(balance, (remaining, payment) =>
        payment > 0 && payment <= remaining ? remaining - payment : remaining) >= 0;
}
```

<div class="fs-alt"></div>

```fsharp
[<Prove>]
let paymentsNeverOverdraw (balance: int) (payments: int[]) =
    Prove.Assume(balance >= 0)
    payments
    |> Array.fold (fun remaining payment ->
        if payment > 0 && payment <= remaining then
            remaining - payment
        else
            remaining
    ) balance
    |> fun finalBalance -> finalBalance >= 0
```

Take an opening balance of 10 and payments `[4, 7]`. The balance goes from 10 to 6. The next payment is larger than
6, so it's rejected and the balance stays at 6. An empty array returns the seed unchanged.

The specs prove that **no sequence of payments can overdraw the account**. They take any opening balance that
isn't negative and place no limit on the length of the array.

### How this covers any number of payments

The prover works out a fact that stays true along the way. Here it finds that the remaining balance is always
between zero and the seed. It then checks one arbitrary step, starting from any balance within those limits:

- If the payment is accepted, it's positive and at most the balance, so subtracting it keeps the balance between zero
  and the seed.
- If the payment is rejected, the balance doesn't change.

The fact holds at the start, and no step can break it. So it holds after the first payment, the second, and any
number after that. This reasoning is called **induction**.

### Bounds and supported accumulators

What the prover does depends on the length of the array:

- **At most eight elements, proved.** It works through each step for all allowed inputs. This can give a
  concrete counterexample. For example, code that always subtracts payments of 4 and 7 from a balance of 10
  leaves −1.
- **Longer, or any length.** It tries several candidate limits built from the seed, zero and the number of items
  processed. Each candidate holds at the start. If a candidate fails its step check or times out, the prover drops it
  and rechecks the others without its help.

It also checks operations that can fail, such as division and checked addition, at each possible step. It does this
even when the caller discards the final value.

What you can use:

| Part | Supported |
| --- | --- |
| Array elements | Numbers, enums or records |
| Accumulator | `int`, `long`, `decimal`, `bool`, a [.NET (CLR) enum](state-machines.md) or a [record](#record-accumulators) |
| Function | Read-only |
| LINQ overload | The one that takes a seed and a two-argument function |
| Assumptions | Before the fold, not inside its function |

F# can compile a fold to a call or to an optimized loop. For other loop shapes, the prover works through the iterations,
up to its usual limit.

If the limits it found allow a failure that might never happen, the prover reports a skip with
`fold invariant inconclusive`. In that case you can state the fact yourself: write the calculation as a
[loop with an explicit invariant](loops.md).

See the [C#](../../tests/csharp/ArrayFolds.cs) and [F#](../../tests/fsharp/ArrayFolds.fs) specs for decimal payments,
counting accepted lines and accumulating 32-bit credits in a 64-bit total.

## Record accumulators

A payment processor can reject an invalid payment and keep going. To check the whole batch, track the balance and
both counts in one fold. The accumulator is then a record with three fields:

```csharp
public readonly record struct Summary(int Balance, int Accepted, int Rejected);

[Prove]
static bool SettleList(int initial, List<int> payments)
{
    Prove.Assume(initial >= 0 && payments.GetType() == typeof(List<int>));
    var result = payments.Aggregate(new Summary(initial, 0, 0), (s, p) =>
        p > 0 && p <= s.Balance
            ? new Summary(s.Balance - p, checked(s.Accepted + 1), s.Rejected)
            : new Summary(s.Balance, s.Accepted, checked(s.Rejected + 1)));
    return result.Balance >= 0 && result.Balance <= initial &&
        result.Accepted >= 0 && result.Rejected >= 0 &&
        checked(result.Accepted + result.Rejected) == payments.Count;
}
```

<div class="fs-alt"></div>

```fsharp
type Summary = { Balance: int; Accepted: int; Rejected: int }

[<Prove>]
let settleList (initial: int) (payments: int list) =
    Prove.Assume(initial >= 0)
    let start = { Balance = initial; Accepted = 0; Rejected = 0 }
    let result =
        payments |> List.fold (fun s p ->
            if p > 0 && p <= s.Balance then
                { s with Balance = s.Balance - p; Accepted = Checked.(+) s.Accepted 1 }
            else
                { s with Rejected = Checked.(+) s.Rejected 1 }
        ) start
    result.Balance >= 0 && result.Balance <= initial &&
    result.Accepted >= 0 && result.Rejected >= 0 &&
    Checked.(+) result.Accepted result.Rejected = payments.Length
```

Take an opening balance of 10 and payments `[4, 7, 0]`:

| After | Balance | Accepted | Rejected |
| --- | --- | --- | --- |
| The start | 10 | 0 | 0 |
| Payment of 4 | 6 | 1 | 0 |
| Payment of 7, larger than 6 | 6 | 1 | 1 |
| Payment of 0, not positive | 6 | 1 | 2 |

Each step adds one to exactly one count. So after `k` payments, accepted plus rejected is `k`. The prover checks that
equation together with limits on each field. These facts also show that the checked addition on the last line can't
overflow.

Two mistakes would break the equation:

- **A payment that isn't counted.** If the code ignores payments of zero, a step can leave both counts unchanged. The
  equation fails the step check.
- **A wrong start.** If a counter starts at one, the equation is already false before the first payment.

Neither case establishes the claim.

### What a record accumulator can contain

The same rules apply to arrays and lists.

- **Type.** Use flat structs or sealed records. Flat means that the fields hold plain values, with no nested records.
- **Fields.** Use `int`, `long`, `bool`, `decimal` or a CLR enum.
- **Updates.** Build a new value from the old fields, or use a record update in F# (`{ s with ... }`) or a C# record
  struct (`s with { ... }`).
- **Seed.** If the accumulator is a reference type, such as a sealed record, the seed should be a fresh, non-null object.
- **Constructors.** A constructor called in the step may copy its arguments into fields.

These are outside what the prover models:

- object identity, meaning whether two references are the same object
- changes to an object made through another reference to it
- nested records
- types with object invariants

See the [C#](../../tests/csharp/RecordFolds.cs) and [F#](../../tests/fsharp/RecordFolds.fs) tests for decimal receipts, a
running total with a count, and incorrect classifications.
