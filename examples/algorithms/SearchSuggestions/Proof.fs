module LeetCode.SearchSuggestions.Proof

open System
open System.Diagnostics.Contracts

/// When the earlier prefix agrees, testing one more character decides the entire extended prefix.
[<Prove; NoThrow; NoOverflow>]
let ExtendPrefix (product: string) (word: string) (next: int) =
    Prove.Assume(0 <= next && next < word.Length && next <= product.Length)
    Prove.Assume(Contract.ForAll(0, next, fun i -> product[i] = word[i]))
    Solution.Matches(product, word, next) = (next < product.Length &&
        Contract.ForAll(0, next + 1, fun i -> product[i] = word[i]))
