using System.Diagnostics.Contracts;

static class SolverTimeout
{
    // Keep zero (unlimited) and cap very long requests before multiplying.
#if SELF_PROOF
    [Pure, NoOverflow, Deterministic]
#endif
    public static int Milliseconds(int seconds)
    {
        Contract.Requires(seconds >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Ensures(Contract.Result<int>() == ((long)seconds * 1000 > int.MaxValue
            ? int.MaxValue : (long)seconds * 1000));
        return seconds > int.MaxValue / 1000 ? int.MaxValue : seconds * 1000;
    }

    // Use the same unit for budget and cap. Never turn a finite timeout
    // into zero, which Z3 would interpret as unlimited.
    [Pure]
    public static int FirstPass(int budget, int cap, bool reserve)
    {
        Contract.Requires(budget >= 0 && cap > 0);
        Contract.Ensures((Contract.Result<int>() == 0) == (budget == 0));
        Contract.Ensures(Contract.Result<int>() == (reserve && cap < budget ? cap : budget));
        return reserve ? System.Math.Min(budget, cap) : budget;
    }
}
