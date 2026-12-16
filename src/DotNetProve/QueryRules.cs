using System.Diagnostics.Contracts;

// Budgets for solver queries and the evidence needed to replace a witness.
[Pure]
static class QueryRules
{
    public static int Timeout(bool parsed, int seconds)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Ensures((parsed && seconds >= 0) ? Contract.Result<int>() == seconds : Contract.Result<int>() == 300);
        return parsed && seconds >= 0 ? seconds : 300;
    }

    // Zero denotes unlimited time, so never return it for a finite retry.
    public static int Remaining(int budget, int spent)
    {
        Contract.Requires(spent >= 0 && spent < budget);
        Contract.Ensures(Contract.Result<int>() > 0 && Contract.Result<int>() + (long)spent == budget);
        return budget - spent;
    }

    public static int TrialBudget(int budget, bool quantified, int loads)
    {
        Contract.Requires(budget >= 0);
        Contract.Ensures(Contract.Result<int>() == (quantified || loads <= 0 || budget > 0 && budget <= 250 ? 0 : 150));
        Contract.Ensures(budget == 0 || Contract.Result<int>() < budget);
        return SolverProtocol.TryDecimalWitness(quantified, loads, budget) ? SolverProtocol.TrialMilliseconds : 0;
    }

    // A failed sample says nothing about the full input domain.
    public static bool TrialWitness(string answer)
    {
        Contract.Requires(answer != null);
        Contract.Ensures(Contract.Result<bool>() == (answer == "sat"));
        return SolverProtocol.Coverage(answer!) == Reachability.Possible;
    }

    // Keep the unsigned magnitude of Int64.MinValue representable.
    public static ulong Magnitude(ulong word, int bits)
    {
        Contract.Requires(bits >= 1 && bits <= 64);
        Contract.Ensures(Contract.Result<ulong>() <= (1UL << (bits - 1)));
        Contract.Ensures(Contract.Result<ulong>() == ((word & (1UL << (bits - 1))) == 0 ? word & ConstantBits.Mask(bits) :
            (unchecked(~word + 1) & ConstantBits.Mask(bits))));
        long value = ConstantBits.SignExtend(word, bits);
        return value >= 0 ? (ulong)value : unchecked(0UL - (ulong)value);
    }

    public static ulong NegativeBound(int bound, int bits)
    {
        Contract.Requires(bound >= 0);
        Contract.Requires(bits >= 1 && bits <= 64);
        Contract.Ensures((unchecked(Contract.Result<ulong>() + (ulong)bound) & ConstantBits.Mask(bits)) == 0);
        Contract.Ensures(Contract.Result<ulong>() <= ConstantBits.Mask(bits));
        return ConstantEvaluator.Normalize(unchecked((ulong)-bound), bits);
    }

    public static bool CanRefine(string answer, bool smaller)
    {
        Contract.Ensures(!Contract.Result<bool>() == (answer != "sat" || !smaller));
        return smaller && answer == "sat";
    }
}
