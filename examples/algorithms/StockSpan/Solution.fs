namespace LeetCode.StockSpan

open System

/// LeetCode 901. Summarize a run of cheaper prices by its length.
type StockSpanner() =
    let prices = Array.zeroCreate<int> 10000
    let spans = Array.zeroCreate<int> 10000
    let mutable count = 0

#if PROOF
    member internal _.Prices = prices
    member internal _.Spans = spans
    member internal _.Used = count
#endif

    /// Each skipped block is bounded by its last price. Equal prices stay inside the span.
#if PROOF
    // The extra index observes a single position and never affects a jump.
    static member internal Span(history: int[], widths: int[], n: int, price: int, k: int) =
#else
    static member internal Span(history: int[], widths: int[], n: int, price: int) =
#endif
        let mutable start = n
        while start > 0 && history[start - 1] <= price do
#if PROOF
            Prove.Invariant(0 <= start && start <= n)
            Prove.Invariant(k < start || k >= n || history[k] <= price)
            Prove.Decreases(int64 start)
#endif
            start <- start - widths[start - 1]
        n - start + 1

    /// Append the new price and its shortcut, then advance the history boundary.
#if PROOF
    // The extra index observes a single position and never affects a jump.
    member _.Next(price: int, k: int) =
#else
    member _.Next(price: int) =
#endif
#if PROOF
        let span = StockSpanner.Span(prices, spans, count, price, k)
#else
        let span = StockSpanner.Span(prices, spans, count, price)
#endif
        prices[count] <- price
        spans[count] <- span
        count <- count + 1
        span
