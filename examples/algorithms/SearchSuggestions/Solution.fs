namespace LeetCode.SearchSuggestions

open System
open System.Collections.Generic

/// LeetCode 1268. Keep a sorted range of products that still match the typed prefix.
type Solution() =
    /// Use an exclusive end even when the matching interval is empty.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Limit(left: int, right: int) =
        min (left + 3) right

    /// A product that ended on the previous character no longer matches.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Matches(product: string, word: string, i: int) =
        i < product.Length && product[i] = word[i]

    /// The remaining products form one contiguous range because they share the same prefix.
    member _.SuggestedProducts(products: string[], searchWord: string) : IList<IList<string>> =
        Array.Sort<string>(products, StringComparer.Ordinal)
        let result = ResizeArray<IList<string>>()
        let mutable left = 0
        let mutable right = products.Length
        let mutable i = 0
        while i < searchWord.Length do
            while left < right && not (Solution.Matches(products[left], searchWord, i)) do
                left <- left + 1
            while left < right && not (Solution.Matches(products[right - 1], searchWord, i)) do
                right <- right - 1
            let row = ResizeArray<string>()
            let stop = Solution.Limit(left, right)
            let mutable j = left
            while j < stop do
                row.Add(products[j])
                j <- j + 1
            result.Add(row)
            i <- i + 1
        result
