#if PROOF
static class Proof
{
    /// <summary>Compares the trie with a set of words over every finite sequence of calls.</summary>
    /// <remarks>The last argument limits each word or prefix to 2,000 letters.
    /// The number of operations is unrestricted. Only the prover runs this marker.</remarks>
    [Prove, NoThrow, NoOverflow]
    static void PrefixTree() => Prove.PrefixSet<Trie>(
        nameof(Trie.Insert), nameof(Trie.Search), nameof(Trie.StartsWith), 'a', 'z', 2000);
}
#endif
