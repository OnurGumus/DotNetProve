module LeetCode.Trie.Proof

/// Compare operations on lowercase strings of lengths 1 through 2,000 with a set of words.
[<Prove; NoThrow; NoOverflow>]
let PrefixTree () =
    Prove.PrefixSet<Trie>(nameof Unchecked.defaultof<Trie>.Insert, nameof Unchecked.defaultof<Trie>.Search,
                          nameof Unchecked.defaultof<Trie>.StartsWith, 'a', 'z', 2000)
