#if PROOF
static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static void PrefixTree() => Prove.PrefixSet<Trie>(
        nameof(Trie.Insert), nameof(Trie.Search), nameof(Trie.StartsWith), 'a', 'z', 2000);
}
#endif
