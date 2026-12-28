namespace LeetCode.StockFee

/// LeetCode 714. Keep the best profit with and without a share.
type Solution() =
    /// A sale releases the share and pays the fee exactly once.
    static member internal Sell(cash: int, held: int, price: int, fee: int) = max cash (held + price - fee)

    /// The two balances describe distinct choices at the close of each day.
    member _.MaxProfit(prices: int[], fee: int) =
        let mutable cash = 0
        let mutable held = -prices[0]
        let mutable i = 1
        while i < prices.Length do
            let next = Solution.Sell(cash, held, prices[i], fee)
            held <- max held (cash - prices[i])
            cash <- next
            i <- i + 1
        cash
