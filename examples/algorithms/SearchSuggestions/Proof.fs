module LeetCode.SearchSuggestions.Proof

open System
open System.Diagnostics.Contracts

/// Return the first three ordinal matches, or all if fewer, for every nonempty prefix of the word.
[<Prove; NoThrow; NoOverflow>]
let EveryPrefix (products: string[]) (word: string) =
    Prove.Assume(Prove.ProductSearch(products, word, 1000, 1000))
    Prove.PrefixSuggestions(products, word, Solution().SuggestedProducts(products, word))

/// When the earlier prefix agrees, testing one more character decides the entire extended prefix.
[<Prove; NoThrow; NoOverflow>]
let ExtendPrefix (product: string) (word: string) (next: int) =
    Prove.Assume(0 <= next && next < word.Length && next <= product.Length)
    Prove.Assume(Contract.ForAll(0, next, fun i -> product[i] = word[i]))
    Solution.Matches(product, word, next) = (next < product.Length &&
        Contract.ForAll(0, next + 1, fun i -> product[i] = word[i]))

/// Trimming a mismatching endpoint preserves every match and decreases the remaining width.
[<Prove; NoThrow; NoOverflow>]
let TrimRange (left: int) (right: int) (index: int) (trimLeft: bool) (matches: bool) =
    Prove.Assume(0 <= left && left < right && right <= 1000)
    Prove.Assume(left <= index && index < right)
    Prove.Assume(not matches || index <> (if trimLeft then left else right - 1))
    let start = left + (if trimLeft then 1 else 0)
    let limit = right - (if trimLeft then 0 else 1)
    limit - start = right - left - 1 &&
        (not matches || (start <= index && index < limit))

/// An ordinal interval with matching endpoints contains only matches. Emit precisely ranks zero through two.
[<Prove; NoThrow; NoOverflow>]
let FirstThree (left: int) (right: int) (index: int) (lower: int) (middle: int) (upper: int) (target: int) =
    Prove.Assume(0 <= left && left <= right && right <= 1000 && 0 <= index && index < 1000)
    Prove.Assume(lower <= middle && middle <= upper)
    let limit = Solution.Limit(left, right)
    (lower <> target || upper <> target || middle = target) &&
        left <= limit && limit <= right &&
        ((left <= index && index < limit) = (left <= index && index < right && index - left < 3))
