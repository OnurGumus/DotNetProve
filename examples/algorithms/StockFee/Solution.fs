namespace LeetCode.StockFee

/// LeetCode 714. Keep the best profit with and without a share.
type Solution() =
    /// A sale releases the share and pays the fee exactly once.
    static member internal Sell(cash: int, held: int, price: int, fee: int) = max cash (held + price - fee)

    /// The two balances describe distinct choices at the close of each day.
#if PROOF
    // The proof follows two complete histories. Only the invariant reads them.
    member _.MaxProfit(prices: int[], fee: int, flat: int[], owned: int[]) =
#else
    member _.MaxProfit(prices: int[], fee: int) =
#endif
        let mutable cash = 0
        let mutable held = -prices[0]
        let mutable i = 1
        while i < prices.Length do
#if PROOF
            Prove.Invariant(1 <= i && i <= prices.Length)
            Prove.Invariant(cash = flat[i - 1] && held = owned[i - 1])
            Prove.Decreases(int64 (prices.Length - i))
#endif
            let next = Solution.Sell(cash, held, prices[i], fee)
            held <- max held (cash - prices[i])
            cash <- next
            i <- i + 1
        cash
