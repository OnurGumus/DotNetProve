# 714. Best Time to Buy and Sell Stock with Transaction Fee

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · [Problem](https://leetcode.com/problems/best-time-to-buy-and-sell-stock-with-transaction-fee/)

Buy at 1 and sell at 5 with a fee of 2. The net gain is 2.

[C# solution](../../examples/algorithms/StockFee/Solution.cs) · [C# proof](../../examples/algorithms/StockFee/Proof.cs) · [F# solution](../../examples/algorithms/StockFee/Solution.fs) · [F# proof](../../examples/algorithms/StockFee/Proof.fs) · [Runtime tests](../../examples/algorithms/StockFee/Program.cs)

- **Inputs** — 1–50,000 daily prices in 1–49,999 and a fixed fee in 0–49,999.
- **Checked by** `TradingHistory` — The answer equals the best final profit without a share after paying one fee per completed trade.
- **Model** — Two reference histories track the best balance holding zero or one share. The initial purchase costs the first price.
- **Limit** — Multiple simultaneous holdings, short selling and variable fees change the recurrence.
- **Mutation** — Omit the selling fee. The same trade incorrectly earns 4.

<!-- paired source -->

## How the proof works

After day zero, holding no share is worth zero and holding one is worth the negative purchase price. Each later state either persists or comes from the other state via one trade. A sale pays the fee once. At most 25,000 completed sales at 50,000 per sale bound both balances from above. Tests enumerate all buy, sell and skip choices on eight-day histories over three prices.

**Checked by `CashChoice` and `TradingHistory`** — Each balance matches the optimum over legal choices for its holding state. The final result uses the cash state.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `CashChoice` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py StockFee
python3 examples/algorithms/check.py --fsharp StockFee
python3 -B examples/algorithms/check-steps.py --only StockFee
```

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
