public static class Invoice
{
    // The first trial only considers amounts up to 655.35. Reachability
    // requires a retry over the full decimal domain with the remaining budget.
    [Prove]
    static bool LargeInvoice(decimal[] amounts)
    {
        Prove.Assume(amounts != null && amounts.Length == 1);
        Prove.Assume(amounts[0] > 1000m);
        return amounts[0] > 0m;
    }
}
