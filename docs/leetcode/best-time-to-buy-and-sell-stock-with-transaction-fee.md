# 714. Best Time to Buy and Sell Stock with Transaction Fee

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · [Problem](https://leetcode.com/problems/best-time-to-buy-and-sell-stock-with-transaction-fee/)

Buy at 1 and sell at 5 with a fee of 2. The net gain is 2.

<!-- paired source -->

[C# solution](../../examples/algorithms/StockFee/Solution.cs) · [C# proof](../../examples/algorithms/StockFee/Proof.cs) · [F# solution](../../examples/algorithms/StockFee/Solution.fs) · [F# proof](../../examples/algorithms/StockFee/Proof.fs) · [Runtime tests](../../examples/algorithms/StockFee/Program.cs)

## What the proof covers

- **Claim** (`TradingHistory`): The answer equals the best final profit without a share after paying one fee per completed trade.
- **Inputs**: 1–50,000 daily prices in 1–49,999 and a fixed fee in 0–49,999.
- **How it checks**: Two reference histories track the best balance holding zero or one share. The initial purchase costs the first price.
- **Keep in mind**: Multiple simultaneous holdings, short selling and variable fees change the recurrence.

## How the proof works

After day zero, holding no share is worth zero and holding one is worth the negative purchase price. Each later state either persists or comes from the other state via one trade. A sale pays the fee once. At most 25,000 completed sales at 50,000 per sale bound both balances from above. Each balance must equal a legal choice and dominate both choices.

Runtime tests enumerate even-sized subsets of eight trading days over three prices. Pairing consecutive selected days gives complete purchases and sales. The empty plan earns zero.

**Checked by `CashChoice` and `TradingHistory`** — Each balance matches the optimum over legal choices for its holding state. The final result uses the cash state.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example StockFee
```

## Try a mistake

Omit the selling fee. The same trade incorrectly earns 4.

The edit must refute `CashChoice` in both languages at 32 and 64 bits.

```sh
dotnet prove example StockFee --mistake
```

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
