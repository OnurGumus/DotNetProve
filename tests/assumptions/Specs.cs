using System.Diagnostics.Contracts;

// An Assume runs no check. In a spec's entry it states the inputs. Elsewhere
// it can hide an input, so the report has to name it.
static class Scores
{
    static int Trusted(int score)
    {
        Contract.Assume(score >= 0, "scores are validated on import");
        return score;
    }

    static int TrustedByProve(int score)
    {
        Prove.Assume(score >= 0);
        return score;
    }

    [Prove]
    static bool StatedInput(int score)
    {
        Prove.Assume(score >= 0);
        return score >= 0;
    }

    // Both conditions are part of the claim this spec states.
    [Prove]
    static bool StatedInBody(int score)
    {
        int next = unchecked(score + 1);
        Prove.Assume(next > score);
        if (score > 10) Prove.Assume(score < 20);
        return next > score && (score <= 10 || score < 20);
    }

    // False for -1 without the helper's assumption.
    [Prove]
    static bool HiddenInput(int score) => Trusted(score) >= 0;

    [Prove]
    static bool HiddenByProve(int score) => TrustedByProve(score) >= 0;

    [Prove]
    static bool Established(int score) => score < 0 || Trusted(score) >= 0;

    [Prove]
    static bool EstablishedInLoop(int count)
    {
        Prove.Assume(count >= 0 && count < 4);
        int total = 0;
        for (int i = 0; i < count; i++) total += Trusted(i);
        return total >= 0;
    }

    [Prove]
    static bool EstablishedByForAll(int[] scores)
    {
        Contract.Requires(scores != null && scores.Length == 3);
        Contract.Requires(Contract.ForAll(0, scores.Length, i => scores[i] > 0));
        return Trusted(scores[1]) > 0;
    }

    static int Contradictory(int score)
    {
        Contract.Assume(score > 0 && score < 0);
        return score;
    }

    [Prove]
    static bool Contradiction(int score) => Contradictory(score) == 12345;

    // A failing input satisfies the assumption, so nothing depends on it.
    [Prove, ProveFails("returns false")]
    static bool TooHigh(int score) => Trusted(score) >= 10;

    [NoThrow]
    static int Share(int score) => 100 / (Trusted(score) + 1);
}

static class Contracts
{
    // Ensures depends on the assumption after the contract block.
    static int Clean(int score)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Assume(score >= 0);
        return score;
    }

    static int Weighted(int score)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return Clean(score);
    }

    [Prove]
    static bool ThroughTwoContracts(int score) => Weighted(score) >= 0;

    static int Implied(int score)
    {
        Contract.Requires(score > 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Assume(score >= 0);
        return score;
    }

    [Prove]
    static bool ThroughRequires(int score) => score <= 0 || Implied(score) >= 0;

    // Inside the contract block a caller must establish the assumption.
    static int Owed(int score)
    {
        Contract.Assume(score >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return score;
    }

    [Prove, ProveFails("breaks the Assume of Contracts::Owed")]
    static bool OwedByCaller(int score) => Owed(score) >= 0;

    [Prove]
    static bool PaidByCaller(int score) => score < 0 || Owed(score) >= 0;

    // The spec's own claim covers positive scores. A proof relying on its
    // contract cannot see that limit.
    [Prove]
    static bool Positive(int score)
    {
        Contract.Requires(score < 100);
        Contract.Ensures(Contract.Result<bool>());
        Prove.Assume(score > 0);
        return score > 0;
    }

    [Prove]
    static bool ReliesOnSpec(int score) => score >= 100 || Positive(score);
}
