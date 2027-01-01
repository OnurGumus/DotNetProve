# 901. Online Stock Span

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/online-stock-span/)

Two consecutive prices of 10 have spans 1 and 2. Equal prices belong to the current span.

<!-- paired source -->

[C# solution](../../examples/algorithms/StockSpan/Solution.cs) · [C# proof](../../examples/algorithms/StockSpan/Proof.cs) · [F# solution](../../examples/algorithms/StockSpan/Solution.fs) · [F# proof](../../examples/algorithms/StockSpan/Proof.fs) · [Runtime tests](../../examples/algorithms/StockSpan/Program.cs)

## What the proof covers

- **Claim** (`EmptySpans` and `LongestSuffix`): The constructor initializes separate histories. Each call appends the price and the longest suffix length with prices at most today’s.
- **Inputs**: Up to 10,000 sequential calls from a fresh instance. Prices can be any signed integers.
- **How it checks**: Earlier spans must describe valid blocks. A strictly higher price before the block stops the search.
- **Keep in mind**: The two history arrays must remain distinct and have an unused slot before each call.

## How the proof works

After prices [100, 80, 60, 70, 60, 75], the span for 75 is four. The search jumps over the block ending at 70 because every price in it is at most 70. The constructor creates distinct storage for 10,000 calls. Each update preserves an arbitrary earlier entry and records the exact new span. This establishes the same block property for the next call.

**Checked by `EmptySpans` and `LongestSuffix`** — The initial history is empty. The update preserves old entries and returns the longest qualifying suffix, including ties.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example StockSpan
```

## Try a mistake

Stop at an equal price. The second span falls to 1.

The runtime exercise checks both languages. The original must return `2` and the edited copy must return `1`.

```sh
dotnet prove example StockSpan --mistake
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
