namespace LeetCode.StockSpan

open System

/// LeetCode 901. Summarize a run of cheaper prices by its length.
type StockSpanner() =
    let prices = Array.zeroCreate<int> 10000
    let spans = Array.zeroCreate<int> 10000
    let mutable count = 0

    member internal _.Prices = prices
    member internal _.Spans = spans
    member internal _.Used = count

    /// Each skipped block is bounded by its last price. Equal prices stay inside the span.
    static member internal Span(history: int[], widths: int[], n: int, price: int) =
        let mutable start = n
        while start > 0 && history[start - 1] <= price do
            start <- start - widths[start - 1]
        n - start + 1

    /// Append the new price and its shortcut, then advance the history boundary.
    member _.Next(price: int) =
        let span = StockSpanner.Span(prices, spans, count, price)
        prices[count] <- price
        spans[count] <- span
        count <- count + 1
        span
