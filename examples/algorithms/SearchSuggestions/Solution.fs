namespace LeetCode.SearchSuggestions

open System
open System.Linq
open System.Collections.Generic

/// LeetCode 1268. Keep a sorted range of products that still match the typed prefix.
type Solution() =
    /// Use an exclusive end even when the matching interval is empty.
    static member internal Limit(left: int, right: int) =
        min (left + 3) right

    /// A product that ended on the previous character no longer matches.
    static member internal Matches(product: string, word: string, i: int) =
        i < product.Length && product[i] = word[i]

    static member private SkipLeft(sorted: string[], word: string, i: int, left: int, right: int) =
        let mutable start = left
        while start < right && not (Solution.Matches(sorted[start], word, i)) do
            start <- start + 1
        start

    static member private TrimRight(sorted: string[], word: string, i: int, left: int, right: int) =
        let mutable finish = right
        while left < finish && not (Solution.Matches(sorted[finish - 1], word, i)) do
            finish <- finish - 1
        finish

    /// The remaining products form one contiguous range because they share the same prefix.
    member _.SuggestedProducts(products: string[], searchWord: string) : IList<IList<string>> =
        let sorted = products.Order(StringComparer.Ordinal).ToArray()
        let result = ResizeArray<IList<string>>()
        let mutable left = 0
        let mutable right = sorted.Length
        let mutable i = 0
        while i < searchWord.Length do
            left <- Solution.SkipLeft(sorted, searchWord, i, left, right)
            right <- Solution.TrimRight(sorted, searchWord, i, left, right)
            result.Add(Array.sub sorted left (Solution.Limit(left, right) - left))
            i <- i + 1
        result
