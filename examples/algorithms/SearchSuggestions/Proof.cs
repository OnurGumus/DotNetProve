#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>When the earlier prefix agrees, testing one more character decides the entire extended prefix.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool ExtendPrefix(string product, string word, int next)
    {
        Prove.Assume(0 <= next && next < word.Length && next <= product.Length);
        Prove.Assume(Contract.ForAll(0, next, i => product[i] == word[i]));
        return Solution.Matches(product, word, next) == (next < product.Length &&
            Contract.ForAll(0, next + 1, i => product[i] == word[i]));
    }
}
#endif
