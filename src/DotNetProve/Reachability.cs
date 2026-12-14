using System.Diagnostics.Contracts;

enum Reachability { Impossible, Unknown, Possible }

static class InputCases
{
    // Existential reachability across different input alias arrangements.
    // Unknown must prevent an impossibility diagnostic unless a witness
    // in a different arrangement settles the question.
#if SELF_PROOF
    [Pure, NoOverflow]
#endif
    public static Reachability Union(Reachability left, Reachability right)
    {
        Contract.Requires((uint)left <= (uint)Reachability.Possible);
        Contract.Requires((uint)right <= (uint)Reachability.Possible);
        Contract.Ensures((Contract.Result<Reachability>() == Reachability.Possible) ==
            (left == Reachability.Possible || right == Reachability.Possible));
        Contract.Ensures((Contract.Result<Reachability>() == Reachability.Impossible) ==
            (left == Reachability.Impossible && right == Reachability.Impossible));
        Contract.Ensures(Contract.Result<Reachability>() == left || Contract.Result<Reachability>() == right);

        return left > right ? left : right;
    }
}
