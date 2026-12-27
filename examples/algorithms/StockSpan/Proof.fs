module LeetCode.StockSpan.Proof

open System
open System.Diagnostics.Contracts

/// A newly constructed history can accept the entire call budget.
[<Prove; NoThrow; NoOverflow>]
let EmptySpans () =
    let stock = StockSpanner()
    stock.Used = 0 && stock.Prices.Length = 10000 && stock.Spans.Length = 10000 &&
        not (obj.ReferenceEquals(stock.Prices, stock.Spans))

/// Given valid historical blocks, the computed suffix includes all ties and stops at the previous strictly larger price.
[<Prove; NoThrow; NoOverflow>]
let LongestSuffix (stock: StockSpanner) (price: int) (k: int) =
    let a = stock.Prices
    let spans = stock.Spans
    let n = stock.Used
    Prove.Assume(not (obj.ReferenceEquals(a, spans)))
    Prove.Assume(0 <= k && k <= n)
    Prove.Assume(0 <= n && n < 10000 && a.Length = 10000 && spans.Length = 10000)
    Prove.Assume(Contract.ForAll(0, n, fun i ->
        1 <= spans[i] && spans[i] <= i + 1 &&
        (k < i + 1 - spans[i] || k >= i || a[k] <= a[i])))
    let oldPrice = a[k]
    let oldSpan = spans[k]
    let width = stock.Next(price)
    let first = n + 1 - width
    stock.Used = n + 1 && stock.Prices[n] = price && stock.Spans[n] = width &&
    (k = n || (stock.Prices[k] = oldPrice && stock.Spans[k] = oldSpan)) &&
    0 <= first && first <= n && (first = 0 || a[first - 1] > price) &&
        (k < first || k >= n || oldPrice <= price)

[<LoopProof("Span")>]
let SpanLoop (history: int[]) (start: int) (n: int) (price: int) (k: int) =
    Prove.Invariant(0 <= start && start <= n)
    Prove.Invariant(k < start || k >= n || history[k] <= price)
    int64 start
