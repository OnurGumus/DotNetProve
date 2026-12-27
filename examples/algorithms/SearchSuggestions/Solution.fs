namespace LeetCode.SearchSuggestions

open System
open System.Collections.Generic

/// LeetCode 1268. Keep a sorted range of products that still match the typed prefix.
type Solution() =
    /// Use an exclusive end even when the matching interval is empty.
    static member internal Limit(left: int, right: int) =
        min (left + 3) right

    /// A product that ended on the previous character no longer matches.
    static member internal Matches(product: string, word: string, i: int) =
        i < product.Length && product[i] = word[i]

    /// The remaining products form one contiguous range because they share the same prefix.
    member _.SuggestedProducts(products: string[], searchWord: string) : IList<IList<string>> =
        Array.sortInPlaceWith (fun a b -> StringComparer.Ordinal.Compare(a, b)) products
        let result = ResizeArray<IList<string>>()
        let mutable left = 0
        let mutable right = products.Length
        for i = 0 to searchWord.Length - 1 do
            while left < right && not (Solution.Matches(products[left], searchWord, i)) do
                left <- left + 1
            while left < right && not (Solution.Matches(products[right - 1], searchWord, i)) do
                right <- right - 1
            result.Add(Array.sub products left (Solution.Limit(left, right) - left))
        result
