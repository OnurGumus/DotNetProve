module LeetCode.StockFee.Proof

open System
open System.Diagnostics.Contracts

/// The cash result bounds both legal choices and attains one of them.
[<Prove; NoThrow; NoOverflow>]
let CashChoice (cash: int) (held: int) (price: int) (fee: int) =
    Prove.Assume(0 <= cash && cash <= 1250000000)
    Prove.Assume(-50000 <= held && held <= 1250000000)
    Prove.Assume(1 <= price && price <= 50000)
    Prove.Assume(0 <= fee && fee <= 50000)
    let next = Solution.Sell(cash, held, price, fee)
    let sale = held + price - fee
    cash <= next && sale <= next && (next = cash || next = sale)

/// Compare every day with the best possible outcomes for both legal holdings.
[<Prove; NoThrow; NoOverflow>]
let TradingHistory (prices: int[]) (fee: int) (flat: int[]) (owned: int[]) =
    let n = prices.Length
    Prove.Assume(1 <= n && n <= 50000 && 0 <= fee && fee < 50000)
    Prove.Assume(Contract.ForAll(0, n, fun i -> 1 <= prices[i] && prices[i] < 50000))
    Prove.Assume(flat.Length = n && owned.Length = n && flat[0] = 0 && owned[0] = -prices[0])
    Prove.Assume(Contract.ForAll(0, n, fun i ->
        0 <= flat[i] && flat[i] <= 1250000000 && -50000 <= owned[i] && owned[i] <= 1250000000))
    Prove.Assume(Contract.ForAll(1, n, fun i ->
        flat[i] = Math.Max(flat[i - 1], owned[i - 1] + prices[i] - fee) &&
        owned[i] = Math.Max(owned[i - 1], flat[i - 1] - prices[i])))
    Solution().MaxProfit(prices, fee) = flat[n - 1]

[<LoopProof("MaxProfit")>]
let MaxProfitLoop (prices: int[]) (i: int) (cash: int) (held: int) (flat: int[]) (owned: int[]) =
    Prove.Invariant(1 <= i && i <= prices.Length)
    Prove.Invariant(cash = flat[i - 1] && held = owned[i - 1])
    int64 (prices.Length - i)
