using System.Diagnostics.Contracts;
using System.Linq;

public static class ArrayPredicates
{
    [Prove]
    static bool ValidAmounts(int[] amounts)
    {
        Prove.Assume(amounts != null);
        return amounts.All(x => x >= 0) == !amounts.Any(x => x < 0);
    }

    [Prove]
    static bool WithinLimit(int[] amounts, int limit, int i)
    {
        Prove.Assume(amounts != null && i >= 0 && i < amounts.Length);
        return !amounts.All(x => x <= limit) || amounts[i] <= limit;
    }

    [Prove]
    static bool OverLimit(long[] amounts, long limit, int i)
    {
        Prove.Assume(amounts != null && i >= 0 && i < amounts.Length && amounts[i] > limit);
        return amounts.Any(x => x > limit);
    }

    [Prove]
    static bool EmptyOrder(int[] amounts)
    {
        Prove.Assume(amounts != null && amounts.Length == 0);
        return amounts.All(x => false) && !amounts.Any(x => true) && !amounts.Any();
    }

    [Prove]
    static bool HasLines(int[] amounts)
    {
        Prove.Assume(amounts != null);
        return amounts.Any() == (amounts.Length > 0);
    }

    // A later zero must not cause a division once the answer is known.
    [Prove]
    static bool StopEarly(int[] a)
    {
        Prove.Assume(a != null && a.Length > 0 && a[0] == 1);
        return a.Any(x => 1 / x == 1) && !a.All(x => 1 / x != 1);
    }

    [ProveFails("divides by zero")]
    static bool ReachZero()
    {
        int[] a = new int[2];
        a[0] = 2;
        return a.Any(x => 1 / x == 1) || a[1] == 0;
    }

    [ProveFails("returns false")]
    static bool OneValidLineIsEnough()
    {
        int[] a = new int[2];
        a[1] = -1;
        return !a.Any(x => x >= 0) || a.All(x => x >= 0);
    }

    [ProveFails("calls System.Linq.Enumerable::Any on null")]
    static bool NullArray() => Enumerable.Any((int[])null, x => x > 0);

    [ProveFails("calls System.Linq.Enumerable::All with a null predicate")]
    static bool MissingPredicate() => new int[0].All(null);

    [ProveFails("skipped: an array predicate that writes memory")]
    static bool Impure(int[] amounts)
    {
        Prove.Assume(amounts != null);
        return amounts.All(x => ++amounts[0] > 0);
    }

    static int FirstAmount(int[] amounts)
    {
        Contract.Requires(amounts != null && amounts.Length > 0);
        Contract.Requires(amounts.All(x => x >= 0));
        Contract.Ensures(Contract.Result<int>() >= 0);
        return amounts[0];
    }

    static void ResetLine(int[] amounts, int i)
    {
        Contract.Requires(amounts != null && 0 <= i && i < amounts.Length);
        Contract.Ensures(amounts.Any(x => x == 0));
        amounts[i] = 0;
    }

    [Prove]
    static bool CreditLimit(decimal[] amounts, decimal limit)
    {
        Prove.Assume(amounts != null && amounts.Length > 0 && amounts[0] > limit);
        return amounts.Any(x => x > limit);
    }

    [ProveFails("skipped: an assumption inside a quantified predicate")]
    static bool CannotAssumeAwayLines(int[] amounts)
    {
        Prove.Assume(amounts != null);
        return !amounts.Any(x => { Prove.Assume(x < 0); return x >= 0; });
    }
}

// Another reference can still mutate a readonly field's elements.
// LINQ must respect the same invariant restriction as a direct read.
sealed class InvoiceAmounts
{
    private InvoiceAmounts() { }
    public readonly int[] Lines = new int[1];

    [ContractInvariantMethod]
    void Invariant() => Contract.Invariant(Lines.All(x => x >= 0));

    [ProveFails("skipped: reading array contents in an object invariant")]
    static int ReadLine(InvoiceAmounts invoice)
    {
        Contract.Requires(invoice != null && invoice.Lines.Length > 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return invoice.Lines[0];
    }
}

sealed class PaymentRule
{
    bool Accepts(int amount) => amount > 0;

    // Creating the delegate throws before the empty array can short-circuit.
    [ProveFails("creates a delegate for an instance method of null")]
    static bool MissingRule()
    {
        PaymentRule rule = null;
        return new int[0].All(rule.Accepts);
    }

    [Prove]
    static bool PresentRule() => new int[0].All(new PaymentRule().Accepts);
}

static class PredicateBounds
{
    // A bound on the element must not hide the only match.
    [ProveFails("skipped: Prove.UpTo inside a quantified predicate")]
    static bool CannotBoundAwayLines()
    {
        int[] amounts = new int[1];
        amounts[0] = 11;
        return !amounts.Any(x => { Prove.UpTo(x, 10); return true; });
    }
}
