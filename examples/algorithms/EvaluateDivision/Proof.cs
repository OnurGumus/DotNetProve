#if PROOF
static class Proof
{
    /// <summary>Only known, distinct variables require path search. A missing self-query still fails.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool MissingBeforeIdentity(bool known, bool same)
    {

        return (Solution.Initial(known, same) == -1) == (known == false) &&
            (Solution.Initial(known, same) == 1) == (known && same) &&
            (Solution.Initial(known, same) == 0) == (known && same == false);
    }
}
#endif
